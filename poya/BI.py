# -*- coding: utf-8 -*-

import os

import re

import csv

import json

import struct

import datetime

import tkinter as tk

from tkinter import filedialog, messagebox

from html.parser import HTMLParser




BASE_DIR = os.path.dirname(os.path.abspath(__file__))

CONFIG_FILE = os.path.join(BASE_DIR, "config.json")

OUTPUT_JS = os.path.join(BASE_DIR, "data.js")

HTML_FILE = os.path.join(BASE_DIR, "0159_BI_Hierarchical_v3.html")




COL_ALIASES = {

    "部門": ["部門", "大分類", "部門名稱"],

    "小分類": ["小分類", "中分類", "小分類名稱"],

    "店內碼": ["店內碼", "貨號", "商品代號"],

    "國際碼": ["國際碼", "條碼", "國碼"],

    "品名": ["品名", "商品名稱", "品項名稱"],

    "CODE": ["CODE", "商品等級", "等級"],

    "銷售量": ["銷售量", "銷量", "數量", "銷售數量"],

    "銷售額": ["銷售額", "銷售金額", "銷額", "金額", "實績"],

    "庫存量": ["庫存量", "庫存", "現有庫存"],

    "檔期商品": ["檔期商品", "檔期", "促銷"],

    "週銷1": ["週銷1", "週1", "W1"],

    "週銷2": ["週銷2", "週2", "W2"],

    "週銷3": ["週銷3", "週3", "W3"],

    "週銷4": ["週銷4", "週4", "W4"],

    "在途量": ["在途量", "在途", "未到貨"]

}

NUM_COLS = {"銷售量", "銷售額", "庫存量", "週銷1", "週銷2", "週銷3", "週銷4", "在途量"}




def decode_rk(rk_val):

    is_div100 = bool(rk_val & 0x01)

    is_int = bool(rk_val & 0x02)

    if is_int:

        val = struct.unpack("<i", struct.pack("<I", rk_val & 0xFFFFFFFC))[0] >> 2

    else:

        raw = struct.pack("<II", 0, rk_val & 0xFFFFFFFC)

        val = struct.unpack("<d", raw)[0]

    return val / 100.0 if is_div100 else val




class SSTReader:

    def __init__(self, chunks):

        self.chunks = chunks

        self.c_idx = 0

        self.pos = 8




    def read_bytes(self, n):

        out = bytearray()

        while n > 0 and self.c_idx < len(self.chunks):

            chunk = self.chunks[self.c_idx]

            avail = len(chunk) - self.pos

            if avail <= 0:

                self.c_idx += 1

                self.pos = 0

                continue

            take = min(n, avail)

            out.extend(chunk[self.pos:self.pos + take])

            self.pos += take

            n -= take

        return bytes(out)




    def read_chars(self, char_len, is_utf16):

        chars = []

        rem = char_len

        while rem > 0 and self.c_idx < len(self.chunks):

            chunk = self.chunks[self.c_idx]

            if self.pos >= len(chunk):

                self.c_idx += 1

                if self.c_idx >= len(self.chunks):

                    break

                flag = self.chunks[self.c_idx][0]

                is_utf16 = bool(flag & 0x01)

                self.pos = 1

                chunk = self.chunks[self.c_idx]




            bpc = 2 if is_utf16 else 1

            avail_chars = (len(chunk) - self.pos) // bpc

            if avail_chars <= 0:

                self.c_idx += 1

                self.pos = 0

                continue

            take_chars = min(rem, avail_chars)

            raw = chunk[self.pos:self.pos + take_chars * bpc]

            self.pos += take_chars * bpc

            rem -= take_chars

            chars.append(raw.decode("utf-16le" if is_utf16 else "cp950", errors="replace"))

        return "".join(chars)




    def next_string(self):

        hdr = self.read_bytes(3)

        if len(hdr) < 3:

            return ""

        char_len, flags = struct.unpack("<HB", hdr)

        is_utf16 = bool(flags & 0x01)

        has_asian = bool(flags & 0x04)

        has_rich = bool(flags & 0x08)

        rt_runs = struct.unpack("<H", self.read_bytes(2))[0] if has_rich else 0

        asian_sz = struct.unpack("<I", self.read_bytes(4))[0] if has_asian else 0

        text = self.read_chars(char_len, is_utf16)

        extra = rt_runs * 4 + asian_sz

        if extra > 0:

            self.read_bytes(extra)

        return text




def extract_ole_workbook_stream(filepath):

    with open(filepath, "rb") as f:

        data = f.read()

    if not data.startswith(b"\xd0\xcf\x11\xe0"):

        return None

    sector_size = 1 << struct.unpack_from("<H", data, 0x1E)[0]

    first_dir_sector = struct.unpack_from("<I", data, 0x30)[0]

    difat = list(struct.unpack_from("<109I", data, 0x4C))

    fat = []

    for fs in [s for s in difat if s < 0xFFFFFFFC]:

        off = (fs + 1) * sector_size

        fat.extend(struct.unpack_from(f"<{sector_size // 4}I", data, off))




    def read_chain(start_sec):

        chunks, sec, visited = [], start_sec, set()

        while sec < 0xFFFFFFFC and sec not in visited:

            visited.add(sec)

            off = (sec + 1) * sector_size

            chunks.append(data[off:off + sector_size])

            sec = fat[sec] if sec < len(fat) else 0xFFFFFFFE

        return b"".join(chunks)




    dir_bytes = read_chain(first_dir_sector)

    for i in range(0, len(dir_bytes), 128):

        entry = dir_bytes[i:i + 128]

        if len(entry) < 128:

            break

        name_len = struct.unpack_from("<H", entry, 0x40)[0]

        if name_len >= 2:

            name = entry[:name_len - 2].decode("utf-16le", errors="ignore")

            if name.lower() in ("workbook", "book"):

                return read_chain(struct.unpack_from("<I", entry, 0x74)[0])[:struct.unpack_from("<I", entry, 0x78)[0]]

    return None




def parse_biff8_xls(filepath):

    stream = extract_ole_workbook_stream(filepath)

    if not stream:

        return []

    pos, records = 0, []

    while pos + 4 <= len(stream):

        rec_id, rec_len = struct.unpack_from("<HH", stream, pos)

        payload = stream[pos + 4:pos + 4 + rec_len]

        pos += 4 + rec_len

        if rec_id == 0x003C and records:

            records[-1][1].append(payload)

        else:

            records.append((rec_id, [payload]))




    sst = []

    for rec_id, chunks in records:

        if rec_id == 0x00FC:

            total_unique = struct.unpack_from("<I", chunks[0], 4)[0]

            reader = SSTReader(chunks)

            for _ in range(total_unique):

                sst.append(reader.next_string())

            break




    cells, bof_count = {}, 0

    for rec_id, chunks in records:

        buf = b"".join(chunks)

        if rec_id == 0x0809:

            bof_count += 1

            if bof_count > 2:

                break

        elif bof_count == 2:

            if rec_id == 0x00FD and len(buf) >= 10:

                r, c, _, idx = struct.unpack_from("<HHHI", buf, 0)

                cells[(r, c)] = sst[idx] if idx < len(sst) else ""

            elif rec_id == 0x0204 and len(buf) >= 9:

                r, c, _, slen, flags = struct.unpack_from("<HHHB", buf[:7] + b"\x00", 0)

                slen = struct.unpack_from("<H", buf, 6)[0]

                flags = buf[8]

                is_u16 = bool(flags & 0x01)

                raw = buf[9:9 + slen * (2 if is_u16 else 1)]

                cells[(r, c)] = raw.decode("utf-16le" if is_u16 else "cp950", errors="replace")

            elif rec_id == 0x0203 and len(buf) >= 14:

                r, c, _, val = struct.unpack_from("<HHHd", buf, 0)

                cells[(r, c)] = str(int(val)) if float(val).is_integer() else str(val)

            elif rec_id == 0x027E and len(buf) >= 10:

                r, c, _, rk = struct.unpack_from("<HHHI", buf, 0)

                val = decode_rk(rk)

                cells[(r, c)] = str(int(val)) if float(val).is_integer() else str(val)

            elif rec_id == 0x00BD and len(buf) >= 6:

                r, c_first = struct.unpack_from("<HH", buf, 0)

                c_last = struct.unpack_from("<H", buf, len(buf) - 2)[0]

                off = 4

                for c in range(c_first, c_last + 1):

                    if off + 6 <= len(buf) - 2:

                        _, rk = struct.unpack_from("<HI", buf, off)

                        val = decode_rk(rk)

                        cells[(r, c)] = str(int(val)) if float(val).is_integer() else str(val)

                        off += 6

            elif rec_id == 0x000A:

                break




    if not cells:

        return []

    max_r, max_c = max(k[0] for k in cells), max(k[1] for k in cells)

    return [[cells.get((r, c), "") for c in range(max_c + 1)] for r in range(max_r + 1)]




class TableParser(HTMLParser):

    def __init__(self):

        super().__init__()

        self.in_td, self.rows, self.cur_row, self.cur_cell = False, [], [], []

    def handle_starttag(self, tag, attrs):

        if tag == "tr": self.cur_row = []

        elif tag in ("td", "th"): self.in_td, self.cur_cell = True, []

    def handle_endtag(self, tag):

        if tag in ("td", "th"): self.in_td = False; self.cur_row.append("".join(self.cur_cell).strip())

        elif tag == "tr" and self.cur_row: self.rows.append(self.cur_row)

    def handle_data(self, data):

        if self.in_td: self.cur_cell.append(data)




def get_folder_path():

    if os.path.exists(CONFIG_FILE):

        try:

            with open(CONFIG_FILE, "r", encoding="utf-8") as f:

                p = json.load(f).get("folder_path", "")

                if p and os.path.isdir(p): return p

        except Exception: pass

    root = tk.Tk(); root.withdraw(); root.attributes("-topmost", True)

    selected = filedialog.askdirectory(title="選擇『前一日銷售』資料夾")

    root.destroy()

    if selected:

        with open(CONFIG_FILE, "w", encoding="utf-8") as f:

            json.dump({"folder_path": selected}, f, ensure_ascii=False, indent=2)

    return selected




def parse_xls_file(filepath):

    with open(filepath, "rb") as f: head = f.read(8)

    if head.startswith(b"\xd0\xcf\x11\xe0"):

        rows = parse_biff8_xls(filepath)

    else:

        content = None

        for enc in ("cp950", "utf-8-sig", "utf-8", "gbk"):

            try:

                with open(filepath, "r", encoding=enc) as f: content = f.read(); break

            except UnicodeDecodeError: continue

        if not content: return []

        if "<table" in content.lower():

            p = TableParser(); p.feed(content); rows = p.rows

        else:

            lines = content.splitlines()

            rows = [r for r in csv.reader(lines, delimiter="\t" if "\t" in lines[0] else ",") if r]




    header_row_idx = -1

    for i, r in enumerate(rows[:10]):

        cleaned = [str(c).strip().replace(" ", "") for c in r]

        if any("部門" in c for c in cleaned) and any("品名" in c or "店內碼" in c for c in cleaned):

            header_row_idx = i

            break

    if header_row_idx == -1: return []




    headers = [str(h).strip().replace(" ", "") for h in rows[header_row_idx]]

    col_idx = {}

    for std_col, aliases in COL_ALIASES.items():

        for idx, h in enumerate(headers):

            if h in aliases:

                col_idx[std_col] = idx

                break

        if std_col not in col_idx:

            for idx, h in enumerate(headers):

                if any(a in h for a in aliases):

                    col_idx[std_col] = idx

                    break




    records = []

    for r in rows[header_row_idx + 1:]:

        if not any(r): continue

        dept_val = str(r[col_idx["部門"]]).strip() if "部門" in col_idx and col_idx["部門"] < len(r) else ""

        if not dept_val or "合計" in dept_val or "總計" in dept_val: continue

        item = {}

        for col, idx in col_idx.items():

            raw_val = str(r[idx]).strip().strip('"').strip("'") if idx < len(r) else ""

            if col in NUM_COLS:

                try:

                    num = float(raw_val.replace(",", "")) if raw_val else 0.0

                    item[col] = int(num) if float(num).is_integer() else num

                except ValueError:

                    item[col] = 0

            else:

                item[col] = raw_val

        records.append(item)

    return records




def main():

    folder_path = get_folder_path()

    if not folder_path: return

    pattern = re.compile(r"^(\d+)_(\d{8})_前一日銷售\.xls$", re.IGNORECASE)

    daily_data, store_id, count = {}, "0159", 0

    for fname in sorted(os.listdir(folder_path)):

        m = pattern.match(fname)

        if not m: continue

        store_id, ymd = m.group(1), m.group(2)

        # 關鍵修正：檔名 YYYYMMDD 為匯出日，實際銷售日為前一天 (減 1 天)

        file_dt = datetime.date(int(ymd[:4]), int(ymd[4:6]), int(ymd[6:8]))

        sales_dt = file_dt - datetime.timedelta(days=1)

        date_str = sales_dt.strftime("%Y-%m-%d")




        recs = parse_xls_file(os.path.join(folder_path, fname))

        if recs:

            daily_data[date_str] = recs

            count += 1

        print(f"✔ {fname} -> 實際銷售日:{date_str} ({len(recs)} 筆)")




    with open(OUTPUT_JS, "w", encoding="utf-8") as f:

        f.write("window.BI_PRELOADED_DATA = ")

        json.dump({"storeId": store_id, "dailyData": daily_data}, f, ensure_ascii=False, separators=(",", ":"))

        f.write(";")

    print(f"\n完成！共 {count} 天實際銷售數據已更新至 data.js")

    if os.path.exists(HTML_FILE): os.startfile(HTML_FILE)




if __name__ == "__main__":

    main()




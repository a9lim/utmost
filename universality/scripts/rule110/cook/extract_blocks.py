"""Read Cook 2009's blocks A-L (Figs. 1-2 of arXiv:0906.3248) out of the PDF.

The figures are greyscale bitmaps at one pixel per cell: 0 = cell 1,
255 = cell 0, 128 = outside the block, 179 = the marker of block C's t = 0 row
(drawn outside the block, on the marked row). Time runs UPWARD (image row
y - 1 is Rule 110 of row y). Output: blocks.txt.gz, one line per image row,
"<block> <y> <left> <bits>" (left = column of the first cell), plus a line
"<block> t0 <y>" for C's marked row.

Usage: python3 -I extract_blocks.py <cook2009.pdf> [out.txt.gz]
(curl -sL -o cook2009.pdf https://arxiv.org/pdf/0906.3248)
"""
import gzip, sys
import pymupdf

pdf = sys.argv[1]
out = sys.argv[2] if len(sys.argv) > 2 else 'blocks.txt.gz'
d = pymupdf.open(pdf)
# (page index, image order by y then x) -> block name; Fig. 1 on page 35
# (index 4): A B / C D / E / F / G; Fig. 2 on page 37 (index 5): H I J K L.
lines = []
for page, names in ((4, 'ABCDEFG'), (5, 'HIJKL')):
    p = d[page]
    ims = []
    for im in p.get_images(full=True):
        r = p.get_image_rects(im[0])[0]
        ims.append((round(r.y0), r.x0, im[0]))
    ims.sort()
    assert len(ims) == len(names), (page, len(ims))
    for name, (_, _, xref) in zip(names, ims):
        pix = pymupdf.Pixmap(d, xref)
        w, h, s = pix.width, pix.height, pix.samples
        t0 = None
        for y in range(h):
            row = s[y * w:(y + 1) * w]
            if 179 in row:
                t0 = y
            idx = [x for x in range(w) if row[x] in (0, 255)]
            a, b = idx[0], idx[-1] + 1
            assert all(row[x] in (0, 255) for x in range(a, b)), (name, y)
            bits = ''.join('1' if row[x] == 0 else '0' for x in range(a, b))
            lines.append(f'{name} {y} {a} {bits}')
        if t0 is not None:
            lines.append(f'{name} t0 {t0}')
with gzip.open(out, 'wt') as f:
    f.write('\n'.join(lines) + '\n')
print('wrote', out, len(lines), 'lines')

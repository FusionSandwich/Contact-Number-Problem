"""Check the extracted Online Resource 1 before running the numerical tests."""
from pathlib import Path
from hashlib import sha256
root=Path(__file__).resolve().parent
index=root/'SHA256SUMS'
entries={}
for row in index.read_text('ascii').splitlines():
    digest,name=row.split('  ',1)
    if name in entries: raise ValueError('duplicate path')
    entries[name]=digest
actual={f.relative_to(root).as_posix():sha256(f.read_bytes()).hexdigest()
        for f in root.rglob('*') if f.is_file() and f!=index}
if entries!=actual: raise SystemExit('Unexpected file set or hash mismatch')
print('Verified',len(entries),'files in Online Resource 1.')

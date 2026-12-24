"""Audit explicit group replay and ledger references, not natural-language equivalence."""
import csv, hashlib, pathlib, re, sys
source, delta, log = map(pathlib.Path, sys.argv[1:])
group = re.fullmatch(r'Batch8Group(\d\d)\.lean',source.name).group(1)
s=source.read_text()
sha=hashlib.sha256(source.read_bytes()).hexdigest()
expected=set(re.findall(r'^#print axioms (\S+)',s,re.M))
assert expected
assert not re.search(r'^\s*(?:axiom|sorry|admit)\b',s,re.M)
text=log.read_text()
assert not re.search(r'error:|sorryAx|Lean\.ofReduceBool|declaration uses .sorry.',text)
reports={}
for name, axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text,re.S):
    assert name not in reports,name
    reports[name]=set(re.findall(r'[\w.]+',axs))
for name in re.findall(r"'([^']+)' does not depend on any axioms",text):
    assert name not in reports,name
    reports[name]=set()
assert set(reports)==expected,(expected-set(reports),set(reports)-expected)
for name, ax in reports.items():
    assert ax <= {'propext','Classical.choice','Quot.sound'},(name,ax)
allrows=list(csv.DictReader(delta.open(encoding='utf-8-sig')))
assert len(allrows)==74 and len({r['label'] for r in allrows})==len(allrows)
assert {r['batch8_group'] for r in allrows}=={f'{i:02}' for i in range(1,41)}
rows=[r for r in allrows if r['batch8_group']==group]
assert rows
for r in rows:
    assert r['batch8_source_sha256']==sha,r['label']
    ids=set(r['batch8_declarations'].split('; '))
    assert ids and ids <= expected,(r['label'],ids-expected)
    assert re.fullmatch(r'[0-9a-f]{64}',r['source_SHA256'])
    assert r['batch8_verified_scope'] and r['batch8_remaining_gap'],r['label']
print(f'Group {group}: {len(reports)} valid kernel axiom reports; {len(rows)} ledger targets resolve to checked names; exact source SHA256 {sha}')

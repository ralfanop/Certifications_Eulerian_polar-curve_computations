"""Verify the exact Lean replay and semantic ledger references.
This validates identifiers, hashes and kernel axiom reports, not natural-language equivalence.
"""
import csv, hashlib, pathlib, re, sys
source, delta, log = map(pathlib.Path, sys.argv[1:])
s=source.read_text()
sha=hashlib.sha256(source.read_bytes()).hexdigest()
expected=set(re.findall(r'^#print axioms (\S+)', s, re.M))
assert len(expected)==121, len(expected)
text=log.read_text()
assert not re.search(r'error:|sorryAx|Lean\.ofReduceBool|declaration uses .sorry.', text)
reports={}
for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text,re.S):
    assert name not in reports,name
    reports[name]=set(re.findall(r'[\w.]+',axioms))
for name in re.findall(r"'([^']+)' does not depend on any axioms",text):
    assert name not in reports,name
    reports[name]=set()
assert set(reports)==expected,(expected-set(reports),set(reports)-expected)
for name, ax in reports.items():
    assert ax <= {'propext','Classical.choice','Quot.sound'},(name,ax)
rows=list(csv.DictReader(delta.open(encoding='utf-8-sig')))
assert len(rows)==49 and len({r['label'] for r in rows})==len(rows)
for r in rows:
    assert r['batch4_source_sha256']==sha,r['label']
    ids=set(r['batch4_declarations'].split('; '))
    assert ids and ids <= expected,(r['label'],ids-expected)
    assert r['source_SHA256'] and r['batch4_verified_scope'] and r['batch4_remaining_gap'],r['label']
print(f'{len(reports)} valid kernel axiom reports; {len(rows)} ledger targets resolve to checked names; exact source SHA256 {sha}')

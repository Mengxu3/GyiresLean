"""Cross-check the named source declarations and the output of Lean's #print axioms."""
import re
import sys
from pathlib import Path
from collections import Counter

base = Path(__file__).resolve().parent
standard = {'propext', 'Classical.choice', 'Quot.sound'}
compiler = {'Lean.ofReduceBool', 'Lean.trustCompiler'}
allowed = {'Gyires.Cert.' + name for name in [
    'arithmetic350', 'C_bounds', 'counterexample350',
    'fails_21_31', 'all_orders', 'appendix_B']}
def check(cond, detail):
    if not cond:
        raise SystemExit(f'FAILED: {detail}')

def inventory():
    """Check this project's single-namespace, named theorem/lemma source layout."""
    names = []
    calls = []
    for src in sorted((base / 'Gyires').glob('*.lean')):
        plain = re.sub(r'/-.*?-/', '', src.read_text(encoding='utf-8'), flags=re.S)
        ns = ''
        for line in plain.splitlines():
            line = line.partition('--')[0].strip()
            if line.startswith('namespace '):
                ns = line.split()[1]
            title = re.match(r'^(?:@\[.*?\]\s*)?(?:theorem|lemma)\s+(\S+)', line)
            if title:
                names.append(ns + '.' + title[1])
            check(not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by)\b', line), (src, line))
            calls.extend([src.name] * len(re.findall(r'\bnative_decide\b', line)))
    check(calls == ['Native.lean'], calls)
    check(len(names) == len(set(names)), 'duplicate declaration')
    return names

names = inventory()
listing = base / 'AuditAll.lean'
if sys.argv[1:] == ['--regenerate']:
    listing.write_text('import Gyires\n\n/-! All named source theorems and lemmas. -/\n'
                       + ''.join(f'#print axioms {name}\n' for name in names), encoding='utf-8')
    print(f'Wrote {len(names)} checks.')
    sys.exit(0)
targets = re.findall(r'^#print axioms (\S+)', listing.read_text(), flags=re.M)
check(targets == names, 'source inventory changed, run python3 check_audit.py --regenerate and repeat')
path = Path(sys.argv[1]) if len(sys.argv) == 2 else base / 'verification' / 'all.txt'
report = path.read_text(encoding='utf-8')
pattern = r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
actual = re.findall(pattern, report)
check(not re.sub(pattern, '', report).strip(), 'unexpected Lean messages in the report')
check(Counter(k for k, _ in actual) == Counter(names), 'declaration list differs from the report')
extra = set()
for name, raw in actual:
    dependencies = {x.strip() for x in raw.split(',') if x.strip()}
    additional = dependencies - standard
    if additional:
        check(additional == compiler, (name, additional))
        extra.add(name)
check(extra == allowed, ('unexpected compiler dependencies', extra ^ allowed))
print(f'Named theorem/lemma declarations checked against Lean: {len(names)}')
print(f'Using at most propext, Classical.choice and Quot.sound: {len(names)-len(extra)}')
print(f'Also using Lean.ofReduceBool and Lean.trustCompiler: {len(extra)}')
print(*sorted(extra), sep='\n')
print('Source check: no sorry, admit, axiom or unsafe declarations. One native_decide site.')
print('All named declarations accounted for. No unexpected axiom dependencies.')

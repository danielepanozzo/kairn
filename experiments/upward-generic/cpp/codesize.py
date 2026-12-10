"""Reads the disassembly of an object file of codesize.cpp (objdump -d --no-show-raw-insn: GNU objdump
or llvm-objdump) on stdin and prints, for each function: its size in bytes, its number of
instructions, its loops (the cycles of its control-flow graph, from the direct branches within the
function: a loop the compiler did not unroll; a fix-up block placed after the body that branches back
is not a cycle), its calls (the cold functions; in an object file before linking a call to memcpy
has no name, its target unresolved), and its accesses to the stack (loads and stores through rsp, rbp, sp or x29: spilled values).

Usage: objdump -d --no-show-raw-insn codesize.o | python3 codesize.py
"""
import re
import sys

FUNC = re.compile(r'^([0-9a-f]+) <([^>]+)>:\s*$')
INSN = re.compile(r'^\s*([0-9a-f]+):\s+(.*)$')
TARGET = re.compile(r'<([^>+]+)(?:\+0x([0-9a-f]+))?>')
CBRANCH = re.compile(r'^(j(?!mp)[a-z]+|b\.[a-z]+|cbn?z|tbn?z)$')
UBRANCH = re.compile(r'^(jmp[a-z]*|b)$')
RET = re.compile(r'^(ret[a-z]*|retq)$')
CALL = re.compile(r'^(call[a-z]*|bl)$')
STACK = re.compile(r'\((%rsp|%rbp)\)|\(%rsp,|\[sp\b|\[x29\b')


def loops(insns, start, name):
    """The number of cycles (nontrivial strongly connected components) of the function's graph."""
    addrs = [a for a, _ in insns]
    index = {a: i for i, a in enumerate(addrs)}
    succ = [[] for _ in insns]
    for i, (a, insn) in enumerate(insns):
        w = insn.split()
        mnem = w[0]
        target = None
        if CBRANCH.match(mnem) or UBRANCH.match(mnem):
            t = TARGET.search(insn)
            if t and t.group(1) == name:
                target = start + int(t.group(2) or '0', 16)
        if target is not None and target in index:
            succ[i].append(index[target])
        if not (UBRANCH.match(mnem) or RET.match(mnem)) and i + 1 < len(insns):
            succ[i].append(i + 1)
    # Tarjan, iterative.
    n = len(insns)
    idx = [-1] * n
    low = [0] * n
    on = [False] * n
    stack = []
    counter = 0
    cycles = 0
    for root in range(n):
        if idx[root] != -1:
            continue
        work = [(root, 0)]
        while work:
            v, pi = work[-1]
            if pi == 0:
                idx[v] = low[v] = counter
                counter += 1
                stack.append(v)
                on[v] = True
            if pi < len(succ[v]):
                work[-1] = (v, pi + 1)
                w = succ[v][pi]
                if idx[w] == -1:
                    work.append((w, 0))
                elif on[w]:
                    low[v] = min(low[v], idx[w])
                continue
            work.pop()
            if work:
                u = work[-1][0]
                low[u] = min(low[u], low[v])
            if low[v] == idx[v]:
                comp = []
                while True:
                    w = stack.pop()
                    on[w] = False
                    comp.append(w)
                    if w == v:
                        break
                if len(comp) > 1 or v in succ[v]:
                    cycles += 1
    return cycles


def main():
    funcs = []
    cur = None
    for line in sys.stdin:
        m = FUNC.match(line)
        if m:
            cur = {'name': m.group(2), 'start': int(m.group(1), 16), 'insns': []}
            funcs.append(cur)
            continue
        m = INSN.match(line)
        if not m or cur is None:
            continue
        insn = m.group(2).replace('\t', ' ').strip()
        if not insn or insn.startswith('...'):
            continue
        cur['insns'].append((int(m.group(1), 16), insn))
    for i, f in enumerate(funcs):
        if not f['insns']:
            continue
        name = f['name']
        if name.startswith('ltmp'):
            name = 'ug_add'   # llvm-objdump's local label for the first function: codesize.cpp's
        n = len(f['insns'])
        size = f['insns'][-1][0] - f['start'] + (4 if n else 0)
        cyc = loops(f['insns'], f['start'], f['name'])
        calls = sum(1 for _, s in f['insns'] if CALL.match(s.split()[0]))
        stack = sum(1 for _, s in f['insns'] if STACK.search(s))
        short = name.lstrip('_')
        if len(short) > 40:
            short = short[:37] + '...'
        print(f'{short:40s} {size:7d} bytes {n:6d} instructions {cyc:3d} loops {calls:3d} calls {stack:5d} stack accesses')


if __name__ == '__main__':
    main()

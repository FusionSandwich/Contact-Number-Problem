"""Exact graph cases used in the above-four proof."""

from itertools import combinations, permutations, product
from pathlib import Path
import sys


if not __debug__:
    raise RuntimeError('Graph enumeration requires enabled assertions')

repo = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(repo / 'paper_b_scope_compile_audit_20261123/baseline'))
import physical_shell_cert_20261029 as hexagons
import verify_nine_short_graphs_exact as quads


def edge_set(triangles):
    return {tuple(sorted(e)) for triangle in triangles for e in combinations(triangle,2)}


def normalize_dihedral(triangles):
    return min(tuple(sorted(tuple(sorted((s*i+k)%6 for i in t)) for t in triangles))
               for s in (-1,1) for k in range(6))


def face_cycles(rotations):
    walks = {(v,u):(u,rot[(i+1)%len(rot)]) for u,rot in enumerate(rotations) for i,v in enumerate(rot)}
    faces = []
    while walks:
        start = next(iter(walks))
        step = start
        f = []
        while step in walks:
            f.append(step[0])
            step = walks.pop(step)
        assert step == start
        faces.append(tuple(f))
    return faces


def canonical_cycle(cycle):
    return min(cycle[i:]+cycle[:i] for i in range(len(cycle)))


def canonical_faces(faces):
    return tuple(sorted((canonical_cycle(f) for f in faces),key=lambda f:(len(f),f)))


def main():
    quads.main()
    all_tri = list(combinations(range(6),3))
    for index in (0,1):
        assert sum(set(combinations(t,2))<=set(quads.REPS[index]) for t in all_tri)==4
    assert set(combinations((0,1,2,5),2))<=set(quads.REPS[2])
    for index,pair,base in ((4,(0,2),(1,5)),(5,(1,4),(0,2))):
        adj=quads.adj(quads.REPS[index])
        assert len(adj[pair[0]] & adj[pair[1]])==3
        assert set(base)<=adj[pair[0]]&adj[pair[1]] and base in quads.REPS[index]

    edges=set(quads.REPS[3])
    adj=quads.adj(edges)
    target = ((0,4,5),(2,5,3),(3,5,4),(0,5,2,1),(0,1,2,3,4))
    automorphisms=[p for p in permutations(range(6))
                   if {tuple(sorted((p[i],p[j]))) for i,j in edges}==edges]
    orbit={canonical_faces([tuple(p[i] for i in f[::s]) for f in target])
           for p in automorphisms for s in (-1,1)}
    rotations=[[(min(adj[i]),)+r for r in permutations(adj[i]-{min(adj[i])})] for i in range(6)]
    actual=set()
    for rotation in product(*rotations):
        faces=face_cycles(rotation)
        if sorted(map(len,faces))==[3,3,3,4,5]:
            actual.add(canonical_faces(faces))
    assert actual==orbit

    representatives=set()
    for triangles in hexagons.triangulations(tuple(range(6))):
        edges=edge_set(triangles)
        if max(sum(v in e for e in edges) for v in range(6))<=4:
            representatives.add(normalize_dihedral(triangles))
    chain=((0,1,5),(1,2,5),(2,4,5),(2,3,4))
    triple=((0,1,5),(1,3,5),(1,2,3),(3,4,5))
    assert representatives=={normalize_dihedral(chain),normalize_dihedral(triple)}
    for triangles, expected in ((chain,{(0,3),(0,4),(1,3)}),(triple,{(0,2),(0,4),(2,4)})):
        flips={tuple(sorted(set(a)^set(b))) for a,b in combinations(triangles,2) if len(set(a)&set(b))==2}
        assert set(combinations(range(6),2))-edge_set(triangles)-flips==expected
    print('PASS: surviving [4,5] rotations and both hexagon triangulations')


if __name__ == '__main__':
    main()

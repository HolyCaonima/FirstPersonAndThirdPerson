"""Find blind spots of a proposed readout on small labeled directed graphs."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import combinations, permutations


@dataclass(frozen=True)
class Graph:
    n: int
    edges: frozenset[tuple[int, int]]

    @property
    def nodes(self):
        return range(self.n)

    def reach(self):
        """Positive-length transitive closure. Start with no reflexivity assumption."""
        paths = set(self.edges)
        for k in self.nodes:
            sources = [i for i in self.nodes if (i, k) in paths]
            targets = [j for j in self.nodes if (k, j) in paths]
            paths.update((i, j) for i in sources for j in targets)
        return paths

    def automorphisms(self):
        # On a finite set a permutation preserving every edge also reflects edges.
        return [f for f in permutations(self.nodes)
                if all((f[i], f[j]) in self.edges for i, j in self.edges)]

    def profile(self, p, x, paths, extended=False):
        """SameProfile, optionally refined by the proven separator exitsAway."""
        base = (x == p, (p, x) in self.edges, (x, p) in self.edges,
                (x, x) in self.edges, (x, x) in paths)
        if extended:
            return base + (any((x, z) in self.edges and z != p for z in self.nodes),)
        return base

    def blind_spot(self, paths, autos, extended=False):
        """Equal profiles in distinct stabilizer orbits, or None."""
        for p in self.nodes:
            stabilizer = [f for f in autos if f[p] == p]
            profiles = [self.profile(p, x, paths, extended) for x in self.nodes]
            for x, y in combinations(self.nodes, 2):
                if profiles[x] == profiles[y] and all(f[x] != y for f in stabilizer):
                    return p, x, y
        return None


def graphs(n):
    """All loop-free directed graphs, ordered by edge count and then edge list."""
    possible = list(permutations(range(n), 2))
    for size in range(len(possible) + 1):
        for edges in combinations(possible, size):
            yield Graph(n, frozenset(edges))


def survey(n, extended=False):
    total = connected = failures = 0
    first = None
    for graph in graphs(n):
        total += 1
        paths = graph.reach()
        if not all((i, j) in paths for i, j in permutations(graph.nodes, 2)):
            continue
        connected += 1
        witness = graph.blind_spot(paths, graph.automorphisms(), extended)
        if witness is not None:
            failures += 1
            if first is None:
                first = (graph, witness)
    return total, connected, failures, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, choices=range(1, 5), default=4)
    parser.add_argument("--extended", action="store_true", help="also ask exitsAway")
    args = parser.parse_args()
    print("n | loop-free digraphs | strongly connected | with blind spot")
    smallest = None
    for n in range(1, args.max_n + 1):
        total, connected, failures, first = survey(n, args.extended)
        print(f"{n} | {total:18} | {connected:18} | {failures:15}")
        smallest = smallest or first
    if smallest is not None:
        graph, (p, x, y) = smallest
        print(f"First witness: {p=}, {x=}, {y=}, edges={sorted(graph.edges)}")
        print(f"Common profile: {graph.profile(p, x, graph.reach(), args.extended)}")

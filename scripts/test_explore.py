"""Finite regression checks, separate from the Lean proofs."""

import unittest

from explore import Graph, survey


class GraphTests(unittest.TestCase):
    def test_reach_requires_at_least_one_edge(self):
        chain = Graph(3, frozenset({(0, 1), (1, 2)}))
        self.assertEqual(chain.reach(), {(0, 1), (0, 2), (1, 2)})
        loop = Graph(1, frozenset({(0, 0)}))
        self.assertEqual(loop.reach(), {(0, 0)})

    def test_stabilizer_is_smaller_than_full_group(self):
        cycle = Graph(4, frozenset((i, (i + 1) % 4) for i in range(4)))
        autos = cycle.automorphisms()
        self.assertEqual(len(autos), 4)
        self.assertEqual([f for f in autos if f[0] == 0], [(0, 1, 2, 3)])

    def test_smallest_witness_matches_lean_example(self):
        self.assertEqual(survey(1), (1, 1, 0, None))
        self.assertEqual(survey(2), (4, 1, 0, None))
        total, connected, failures, first = survey(3)
        self.assertEqual((total, connected, failures), (64, 18, 6))
        graph, (p, x, y) = first
        self.assertEqual((p, x, y), (0, 1, 2))
        self.assertEqual(graph.edges, {(p, x), (p, y), (x, p), (x, y), (y, p)})
        for target in (x, y):
            self.assertEqual(graph.profile(p, target, graph.reach()),
                             (False, True, True, False, True))
        self.assertEqual(graph.automorphisms(), [(0, 1, 2)])

    def test_four_node_counts(self):
        self.assertEqual(survey(4)[:3], (4096, 1606, 1434))

    def test_extra_question_repairs_only_the_smaller_case(self):
        self.assertEqual(survey(3, extended=True), (64, 18, 0, None))
        total, connected, failures, first = survey(4, extended=True)
        self.assertEqual((total, connected, failures), (4096, 1606, 1302))
        graph, indices = first
        self.assertEqual(indices, (1, 2, 3))
        self.assertEqual(graph.edges, {(0, 1), (0, 2), (1, 0), (2, 3), (3, 0)})


if __name__ == "__main__":
    unittest.main()

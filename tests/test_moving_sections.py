"""Exact finite checks for moving spacetime sections and plaque transport."""

from fractions import Fraction as Q
import unittest


def clip(value):
    return max(Q(0), min(Q(1), value))


def clock(x):
    """One interface on the slab [0,1] with two collapsed outer bands."""
    return clip((x + 1) / 2)


def advance(point, dt, velocity):
    return tuple(x + dt * v for x, v in zip(point, velocity))


def interface(point, time, velocity):
    # For x(t) = point[0] + (t-time)*v, the unclipped root is explicit.
    speed = velocity[0]
    hit = clip((point[0] - time * speed + 1) / (2 - speed))
    return hit, advance(point, hit - time, velocity)


class MovingSections(unittest.TestCase):
    def test_opposite_chart_transport(self):
        # The two vector fields disagree everywhere. Forward and backward
        # recovery must coincide at the moving interface and at both cusps.
        first = (Q(3, 4), Q(2, 3))
        second = (Q(-2, 3), Q(-1, 4))
        observed = set()
        for k in range(-80, 81):
            start = (Q(k, 16), Q(k * k, 127))
            time, middle = interface(start, Q(0), first)
            self.assertEqual(clock(middle[0]), time)
            observed.add("bottom" if time == 0 else "top" if time == 1 else "inner")
            end = advance(middle, 1 - time, second)
            self.assertEqual(interface(end, Q(1), second), (time, middle))
            self.assertEqual(advance(middle, -time, first), start)
            for j in range(17):
                t = Q(j, 16)
                if t < time:
                    state = advance(start, t, first)
                    self.assertLess(t, clock(state[0]))
                elif t > time:
                    state = advance(end, t - 1, second)
                    self.assertGreater(t, clock(state[0]))
        self.assertEqual(observed, {"bottom", "inner", "top"})

    def test_opposite_translation_obstruction(self):
        # On the section f(x)=x the two label functions cannot both
        # increase. The translation amplitude still tends to zero.
        for n in (2, 3, 5, 13, 32):
            mesh = [Q(k, n * n) for k in range(n * n + 1)]
            shifts = [Q(k % 2, n) for k in range(len(mesh))]
            self.assertEqual(max(shifts), Q(1, n))
            variation = sum(abs(a - b) for a, b in zip(shifts, shifts[1:]))
            self.assertEqual(variation, n)
            for sign in (-1, 1):
                labels = [x + sign * y for x, y in zip(mesh, shifts)]
                self.assertTrue(any(a > b for a, b in zip(labels, labels[1:])))
                self.assertGreater(labels[-1], labels[0])

    def test_plaque_displacement_sharp_bound(self):
        # T0 and T1 have slopes 5/4 and 3/4 at the extreme values.
        # The displacement of T1^{-1} T0 has slope exactly 2/3 there.
        maximum = Q(0)
        for i in range(-8, 9):
            for j in range(-8, 9):
                a, b = Q(i, 32), Q(j, 32)
                slope = (1 + a) / (1 + b)
                maximum = max(maximum, abs(slope - 1))
                for t in (Q(0), Q(1, 3), Q(1)):
                    self.assertGreaterEqual(1 + t * (slope - 1), Q(1, 3))
                self.assertEqual((1 + b) * slope, 1 + a)
        self.assertEqual(maximum, Q(2, 3))


if __name__ == "__main__":
    unittest.main()

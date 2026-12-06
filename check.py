"""Find the maximum loneliness and one maximizing time using integer arithmetic."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd


def maximum_loneliness(speeds):
    if not speeds or min(speeds) < 1 or len(set(speeds)) != len(speeds):
        raise ValueError("expected distinct positive integer speeds")
    scale = gcd(*speeds)
    speeds = sorted(v // scale for v in speeds)
    # At a positive maximum, one active wave peaks, or an increasing and
    # a decreasing active wave meet. Both give (u + v)t integral, allowing u=v.
    denominators = {u + v for u, v in combinations_with_replacement(speeds, 2)}
    best_num, best_den, best_time = 0, 1, 0
    for q in sorted(denominators):
        for a in range(1, q // 2 + 1):
            distance = min(min(a * v % q, -a * v % q) for v in speeds)
            if distance * best_den > best_num * q:
                best_num, best_den, best_time = distance, q, a
    return Fraction(best_num, best_den), Fraction(best_time, best_den * scale)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("speeds", type=int, nargs="+")
    distance, time = maximum_loneliness(parser.parse_args().speeds)
    print(f"Maximum {distance} at time {time}")

"""Independent integer checks for the obstruction and the sharp spacing witness."""
from itertools import combinations


def check():
    # y[i] = z[i] - i*n. A path violating the span bound would have
    # 0 = y[0] <= ... <= y[17] <= 16. Keep all admissible prefixes.
    counts = [0] * 18

    def visit(prefix):
        j = len(prefix) - 1
        counts[j] += 1
        if j == 17:
            raise ValueError(f"Counterexample to the span bound: {prefix}")
        forbidden = {2 * prefix[-d] - prefix[-2*d] for d in range(1, len(prefix)//2 + 1)}
        for y in range(prefix[-1], 17):
            if y not in forbidden:
                visit(prefix + [y])

    visit([0])
    if sum(counts) != 397212 or counts[-1]:
        raise ValueError(counts)
    y = [0,0,1,1,3,3,4,4,7,8,8,9,13,14,14,16,16,17]
    if sorted(y) != y or y[0] != 0 or y[-1] != 17:
        raise ValueError("Invalid residual gaps")
    triples = 0
    for i, j, k in combinations(range(18), 3):
        # A crossing would require a*n=b. Exclude every integer n>=18.
        a, b = i+k-2*j, 2*y[j]-y[i]-y[k]
        if (a == 0 and b == 0) or (a and b % a == 0 and b//a >= 18):
            raise ValueError((i,j,k,a,b))
        triples += 1
    if triples != 816:
        raise ValueError("Triple coverage changed")
    print("Span obstruction:", sum(counts), "prefixes, zero complete paths")
    print("Sharp witness:", triples, "triples checked for every n >= 18")


if __name__ == "__main__":
    check()

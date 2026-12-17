# Densities of integers avoiding congruences under a bound on earlier compatible gcds

Consider a list of congruences $a_i \pmod{q_i}$ indexed by a subset $I$ of the natural numbers. All moduli are positive. Row $i$ removes a positive integer $n$ when $n\ge q_i$ and $n\equiv a_i\pmod{q_i}$. Let $A$ consist of the survivors. Residues may be unreduced and rows may repeat.

For two rows to be compatible, $\gcd(q_i,q_j)$ must divide $a_i-a_j$. For each $i\in I$, look at compatible $j\in I$ with $j<i$ and collect the distinct values of $\gcd(q_i,q_j)$ greater than one. **One fixed bound $K$ on the size of every such set** is the extra hypothesis. Many earlier rows can contribute the same value.

For a finite $S\subseteq I$, take one period of length $\prod_{i\in S} q_i$. Let $\rho(S)$ be the proportion covered by its residue classes without activation cutoffs. Put $\beta=\sup_S\rho(S)$. The empty family covers nothing.

The two theorems in the namespace `EarlierGCD` establish the following limits as $X$ tends to infinity through the natural numbers.

* `survivor_natural_density` gives $|A\cap[1,X]|/X \to 1-\beta$.
* `survivor_log_density` gives $\bigl(\sum_{n\in A\cap[1,X]}1/n\bigr)/\log X \to 1-\beta$.

This gives a sufficient condition for [Erdős Problem 25](https://www.erdosproblems.com/25). The Lean proof develops the finite arguments directly. It charges overlaps to the later row, controls rows with no small prime factors via a finite Chinese remainder computation, and reduces $K$ in anchored quotient subfamilies before deducing natural density and (by partial summation) logarithmic density.

## Prior work, comparisons and limitations

This result is aimed at combinatorial and analytic number theorists studying sets of multiples, covering systems and truncated congruence sieves. It is partial progress on Erdős Problem 25, which remains open. The comparison selects the two density limits above. The containments, separating families and literature comparisons below are contextual and are not formalized.

Paul Erdős posed the activated congruence question in *Some of my favourite problems in number theory, combinatorics, and geometry* ([*Resenhas IME-USP* 2 (1995), no. 2, 165–186](https://doi.org/10.11606/resimeusp.v2i2.74798), indexed as `[Er95]` in Bloom's catalogue as the singleton-residue case of Problem 486). When every $a_i = 0$, the deleted set is a set of multiples. [Davenport and Erdős (1936)](https://doi.org/10.4064/aa-2-1-147-151) (*Acta Arith.* 2, 147–151) proved that every set of multiples has a logarithmic density, whereas [Besicovitch (1935)](https://doi.org/10.1007/BF01448032) (*Math. Ann.* 110, 336–341) proved that its natural density need not exist. Because the theorem here establishes natural density, no bounded-$K$ hypothesis can cover all instances of Problem 25, even at $a_i = 0$.

The cited partial results below come from online working documents (an online note, an AI working report and wiki research and claim pages), distinct from published journal articles. Proposition 2 of the source paper shows that the bounded-$K$ condition contains three of those regimes in any row order. Pairwise coprime moduli give $K = 0$, covering Theorem 3.2 (p. 4) of P. Chojecki's online note [*Truncated Congruence Sieves and Erdős Problem 25*](https://www.ulam.ai/research/erdos25.pdf) (19 March 2026). Bounded pairwise gcds $\sup_{i\ne j}\gcd(q_i,q_j)\le G$ give $K\le G-1$, covering existence in the Corollary of the AI working report [*Erdős Problem a Day, wave 7a*](https://erdosproblemaday.com/report/25) (27 July 2026), which also obtains an explicit finite-sum-of-infinite-products formula for the density not reproduced here. Bounded prime factors with multiplicity $\sup_i\Omega(q_i)\le r$ give $K\le 2^r-1$ because every nontrivial earlier gcd divides $q_i$, covering the Theorem on the Erdős Problems wiki research page [*Bounded prime rank*](https://erdosproblems.ai/wiki/research/erdos_25/bounded_prime_rank) (Plasma AI, updated 24 September 2026), which supplies the proof template (first-hit assignment, CRT second moment, rough tail and affine contraction).

In Example 3 of the source paper, take pairwise coprime squarefree integers $c_i$ with $i$ prime factors ($\sum_i i/c_i < 1$) and, for each $i$ and $0\le b<i$, a set $P_{i,b}$ of primes with divergent reciprocal sum, with all sets $P_{i,b}$ pairwise disjoint and disjoint from the prime factors of every $c_j$. Take the rows $(c_i p, b)$ for $p \in P_{i,b}$. Rows from different $i$ have coprime moduli, and two rows $(c_i p, b)$ and $(c_i p', b')$ have gcd $c_i$ and are compatible only when $b = b'$ (since $0\le b,b'<i<2^i\le c_i$), so every row meets at most the single earlier compatible gcd $c_i$ and $K = 1$ in every order. Meanwhile the family violates pairwise coprimality, bounded pairwise gcds, bounded $\Omega$, bounded exponent-one prime count $\lambda$ and reciprocal summability.

Conversely, Remark 4 of the source paper shows that the bounded-$K$ hypothesis omits both the summable case $\sum_i 1/q_i<\infty$ (Chojecki, Theorem 3.1, p. 3) and the bounded exponent-one prime count condition $\sup_i\lambda(q_i)\le r$ (including bounded distinct prime factors $\omega(q_i)\le r$) on the Plasma AI wiki [claim page](https://erdosproblems.ai/wiki/problems/integer_sequences/E0025/claims/2026_10_19_plasma_ai) (19 October 2026, updated 5 December 2026). Moduli products $(2^e p, 0)$ with fresh odd primes $p$ satisfy $\lambda\le 2$ (and summability when keeping one prime $p_e$ per $e$), yet in any ordering one can choose $K+2$ rows with strictly increasing exponents of $2$ so that the last chosen row meets at least $K+1$ distinct earlier powers of $2$ as compatible gcds. Those hypotheses are therefore logically independent of ours.

Whether this ordered compatible-gcd formulation is new has not been established. No novelty or priority claim is made.

## Correspondence with the source

The [source paper](https://github.com/mfflanag1/bitsandpieces/blob/661e2e8d7907523e34cc82d6293f2f97163f1ffd/erdos-25-earlier-compatible-gcds/paper/erdos-25-earlier-gcds.pdf) by Maxwell Flanagan gives the argument in Theorem 1. The paper describes the union using profinite Haar measure. Lean uses the supremum over finite periods and leaves the identification with Haar measure outside the proof. The unrestricted question and the paper’s examples are outside the comparison.

The ten modules port the Lean 4.32.2 proof. The two results in Solution.lean apply the original complement theorems from Limit.lean and Logarithmic.lean. The [earlier Lean sources](https://github.com/mfflanag1/bitsandpieces/tree/661e2e8d7907523e34cc82d6293f2f97163f1ffd/erdos-25-earlier-compatible-gcds/lean-density) and [production notes](https://github.com/mfflanag1/bitsandpieces/tree/661e2e8d7907523e34cc82d6293f2f97163f1ffd/erdos-25-earlier-compatible-gcds#readme) are pinned to the same source revision. This repository contains the proof development needed to check the selected statements.

## Checking the result

With [Elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
lake build
lake env lean Solution.lean
```

[Challenge.lean](Challenge.lean) gives the statements independently of the proofs. Only its theorem placeholders use `sorry`. [Solution.lean](Solution.lean) proves the statements and prints their axiom dependencies. [Comparator](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. The [workflow](.github/workflows/preflight.yml) runs Palomar’s mechanical checks. A workflow pass does not imply editorial acceptance or registration.

## Authorship and review

Maxwell Flanagan directed the work and maintains this release. The collection credits Anthropic Claude, OpenAI Codex and Google Gemini across projects. The precise division of the original proof work is unrecorded. Claude Code typeset the source paper, compared the statements and replayed the checks. Codex clarified the counting condition and added a summable example. OpenAI Codex prepared this Lean 4.37 port, the statement files and the packaging. Google Gemini 4 Neon verified the cited publications and working reports and expanded the prior-work comparison and metadata. The source includes a second check of the argument and finite test cases. These checks are separate from the proof. No human specialist peer review or priority claim is implied.

The [MIT license](LICENSE) covers this repository. The linked source paper is available under CC BY 4.0. See [formalization.yaml](formalization.yaml) for references and production details.

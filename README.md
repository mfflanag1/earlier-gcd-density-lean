# Densities of integers avoiding congruences under a bound on earlier compatible gcds

Consider a list of congruences $a_i \pmod{q_i}$ indexed by a subset $I$ of the natural numbers. All moduli are positive. Row $i$ removes a positive integer $n$ when $n\ge q_i$ and $n\equiv a_i\pmod{q_i}$. Let $A$ consist of the survivors. Residues may be unreduced and rows may repeat.

For two rows to be compatible, $\gcd(q_i,q_j)$ must divide $a_i-a_j$. For each $i\in I$, look at compatible $j\in I$ with $j<i$ and collect the distinct values of $\gcd(q_i,q_j)$ greater than one. **One fixed bound $K$ on the size of every such set** is the extra hypothesis. Many earlier rows can contribute the same value.

For a finite $S\subseteq I$, take one period of length $\prod_{i\in S} q_i$. Let $\rho(S)$ be the proportion covered by its residue classes without activation cutoffs. Put $\beta=\sup_S\rho(S)$. The empty family covers nothing.

The two theorems in the namespace `EarlierGCD` establish the following limits as $X$ tends to infinity through the natural numbers.

* `survivor_natural_density` gives $|A\cap[1,X]|/X \to 1-\beta$.
* `survivor_log_density` gives $\bigl(\sum_{n\in A\cap[1,X]}1/n\bigr)/\log X \to 1-\beta$.

This gives a sufficient condition for [Erdős Problem 25](https://www.erdosproblems.com/25). The argument draws on the [bounded prime rank approach](https://erdosproblems.ai/wiki/research/erdos_25/bounded_prime_rank). The proof charges overlaps to the later row, controls the contribution of rows with no small prime factors and reduces the bound on earlier gcds in anchored subfamilies. Finite approximation then gives natural density. Summation with reciprocal weights gives the second limit.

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

Maxwell Flanagan directed the work and maintains this release. The collection credits Anthropic Claude, OpenAI Codex and Google Gemini across projects. The precise division of the original proof work is unrecorded. Claude Code typeset the source paper, compared the statements and replayed the checks. Codex clarified the counting condition and added a summable example. OpenAI Codex prepared this Lean 4.37 port, the statement files and the packaging. The source includes a second check of the argument and finite test cases. These checks are separate from the proof. No human specialist peer review or priority claim is implied.

The [MIT license](LICENSE) covers this repository. The linked source paper is available under CC BY 4.0. See [formalization.yaml](formalization.yaml) for references and production details.

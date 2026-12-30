# Extended resolution beavers

**B(n, m)** is the largest minimum extended resolution (ER) refutation cost among **minimally unsatisfiable CNFs with exactly n variables and exactly m clauses**. Every variable must occur. Removing any one clause must make the formula satisfiable.

## Small beavers

Every entry is verified in Lean for **both ER with signed literal inputs and ordinary resolution**. A single number is exact for both. A range gives inclusive bounds on both maxima, which could differ within the range. Values are nondecreasing down each column through its last feasible row. They can decrease across a row. For example, $B(5,7)=9$ and $B(6,7)=6$.

**m** = clauses (rows), **n** = variables (columns). A cell is blank exactly when no such formula exists, meaning $m \le n$ or $m>2^n$.

| m/n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1 |  |  |  |  |  |  |  |  |  |  |  |
| 3 |  | 2 |  |  |  |  |  |  |  |  |  |  |
| 4 |  | 3 | 3 |  |  |  |  |  |  |  |  |  |
| 5 |  |  | 5 | 4 |  |  |  |  |  |  |  |  |
| 6 |  |  | 5 | 7 | 5 |  |  |  |  |  |  |  |
| 7 |  |  | 6 | 8 | 9 | 6 |  |  |  |  |  |  |
| 8 |  |  | 7 | 11 | 10 | 11 | 7 |  |  |  |  |  |
| 9 |  |  |  | 11 | 13 | 13 | 13 | 8 |  |  |  |  |
| 10 |  |  |  | 11 | 15 | 16 | 15 | 15 | 9 |  |  |  |
| 11 |  |  |  | 11 | 15–20 | 16–23 | 17–25 | 16–20 | 17 | 10 |  |  |
| 12 |  |  |  | 12 | 15–23 | 17–27 | 18–28 | 21–29 | 17–29 | 19 | 11 |  |
| 13 |  |  |  | 13 | 16–23 | 18–32 | 19–37 | 21–41 | 23–36 | 19–33 | 21 | 12 |
| 14 |  |  |  | 13 | 17–23 | 19–37 | 20–47 | 21–51 | 23–50 | 27–47 | 21–37 | 23 |
| 15 |  |  |  | 14 | 18–25 | 20–41 | 21–51 | 21–63 | 24–71 | 27–66 | 29–53 | 23–41 |
| 16 |  |  |  | 15 | 19–25 | 21–47 | 22–61 | 22–76 | 25–83 | 27–87 | 29–81 | 33–67 |

The command `lake exe bounds --table` prints this table. [feasible_iff](Beavers/Number.lean) proves the blank-cell rule. The certificate checks run in the Lean kernel.

### Comparing the two proof systems

Every ordinary resolution refutation is an ER refutation with zero introductions. Thus ER lower bounds also apply to ordinary resolution. All the upper bounds here use only resolution. For every $n,m$, including sizes outside the table, [common_bounds](Beavers/Bounds.lean) proves

$$
\mathrm{lower}(n,m) \le B(n,m) \le B_{\mathrm{Res}}(n,m) \le \mathrm{upper}(n,m).
$$

[Resolution.B](Beavers/Resolution.lean) uses the same eligible formulas and counts only resolutions. [Resolution.eq_small](Beavers/Bounds.lean) proves that the maxima agree for **at most ten clauses or at most four variables**. In general, [Resolution.gap](Beavers/Resolution.lean) shows that a strict gap requires at least $m+4$ steps for the ER maximum and $m+5$ for the ordinary maximum.

[Resolution.small_iff](Beavers/Bounds.lean) proves equality of the minimum costs for **each individual formula** with at most nine clauses or at most four variables. At cost at most $m+3$, an indispensable introduction leaves just $m+2$ resolutions to combine $m$ inputs and three gate clauses. This leaves no room for reuse. [TreeGate.lean](Beavers/TreeGate.lean) eliminates the gate by expanding $z$ to its defining disjunction of two literals and passing the resulting clause to the branch that uses $\neg z$. For nine clauses the ordinary upper bound is 13, so every possible improvement would cost at most 12 and admit this transformation.

For ten clauses, [Resolution.short_ten_iff](Beavers/Resolution.lean) covers all proofs costing at most **14** steps. Together with the upper bounds, [Resolution.ten_iff](Beavers/Bounds.lean) proves equality for every ten-clause formula except possibly those on **six variables**. The only possible saving there is from **16** ordinary steps to **15** ER steps. The six-variable witness below needs 16 in both systems.

The extra step permits a single shared line. If it contains no $\neg z$, derive its expansion once and reuse it. Otherwise [SharedGate.lean](Beavers/SharedGate.lean) shows how to derive the line twice, while [GateSplit.lean](Beavers/GateSplit.lean) shows how to run the rest of the proof twice. The latter first sets $z$ to false to derive the defining disjunction, expands the shared line once, and sets $z$ to true to finish. For $m\le10$ the cheaper construction fits in $m+4$ steps.

For arbitrary sizes, [Eliminate.all](Beavers/GateElimination.lean) converts a proof with $r$ resolutions and $e$ signed introductions into an ordinary refutation with at most $r(3/2)^e$ resolutions. It removes the last gate $z = x \lor y$ in whichever of two ways costs less.

* Substituting for $z$ splits a clause $C \lor \neg z$ into $C \lor \neg x$ and $C \lor \neg y$. A resolution using a parent with $\neg z$ can cost two steps. Every other resolution costs at most one.
* Set $z$ to false and carry $x \lor y$ through the proof. This derives the disjunction, which can then be used in a second pass with $z$ true. A resolution with a parent containing $\neg z$ is skipped on the first pass.

Each original resolution therefore costs at most three steps across the two constructions together. Taking the cheaper one costs at most $3/2$ times the original number of resolutions.

### Related work

Tomáš Peitl and Stefan Szeider study ordinary resolution in [Finding the Hardest Formulas for Resolution](https://ac.tuwien.ac.at/files/tr/ac-tr-20-008.pdf) (CP 2020, TU Wien AC-TR-20-008). Their Table 2 uses exact dimensions and counts the input clauses. For a minimally unsatisfiable formula, subtract $m$ from their proof length to count the resolution steps. Here inputs are free and ER proofs can introduce variables. Their results guide the search for examples. All numerical bounds above come from proofs in this repository.

## Run

The project uses Lean 4.34.0 and its standard library.

```sh
lake build
lake exe bounds 4 9
lake exe bounds 5 7
lake exe bounds --table
```

To use the results in Lean, import the library.

```lean
import Beavers
open Beavers

example {v : Assignment} {x y z : Nat} :
    Models v (gates (x,false) (y,false) z) ↔ v z = !(v x && v y) := models_nand
example {n m F} (e : Eligible n m F) :
    ∃ t G, t ≤ 2 * literalCount n F ∧ Eligible (n+t) (m+t) G ∧
      WidthDegree3 (n+t) G ∧ literalCount (n+t) G ≤ 5 * literalCount n F ∧
      ∀ r, Refutes G r → Refutes F (r + 6 * literalCount n F) := e.sparsify

example (d : Nat) :
    ∃ n m F, d < n ∧ Eligible n m F ∧
      (∀ G r e, Derive F G r e → empty ∈ G → d * literalCount n F < (d+1)*r) ∧
      ∃ s, Resolution.Refutes F s ∧ s < literalCount n F :=
  Projection.near_linear d

example (t : Nat) (p : 0 < t) :
    ∃ n m F, t < n ∧ Eligible n m F ∧ WidthDegree3 n F ∧
      literalCount n F ≤ 2*Tseitin.factor*t ∧
      ∀ G r e, Derive F G r e → empty ∈ G → e ≤ t → 2^t ≤ r :=
  Tseitin.few_introductions p

example (k : Nat) : Minimum (Simplex.formula k) (Simplex.cost k) := Simplex.minimum k
example (k : Nat) : Simplex.cost k ≤ B (Simplex.width k) (Simplex.count k) := B_simplex k
example : B 4 9 = 11 := exact_of_bounds (by decide)
example : B 5 7 = 9 := B_two (by decide)
example : B 6 7 = 6 := B_one 6
example : B 5 8 = 10 := B_five_eight
example : B 5 9 = 13 := B_five_nine
example : B 6 9 = 13 := B_six_nine
example : B 5 10 = 15 := B_five_ten
example : B 6 10 = 16 := B_six_ten
example : Resolution.B 6 10 = 16 := Resolution.B_six_ten
example : B 7 10 = 15 := B_seven_ten
example : Resolution.B 7 10 = 15 := Resolution.exact_of_bounds (by decide)
example : Resolution.B 5 10 = 15 := Resolution.exact_of_bounds (by decide)
example (n m : Nat) : B n m ≤ Resolution.B n m := Resolution.er_le n m
example {n m : Nat} (h : m ≤ 10) : B n m = Resolution.B n m := Resolution.eq_small (Or.inr h)
example {n F k} (e : Eligible n 9 F) : Refutes F k ↔ Resolution.Refutes F k :=
  Resolution.small_iff e (Or.inr (by decide))
example {n F} (e : Eligible n 10 F) : Refutes F 14 ↔ Resolution.Refutes F 14 :=
  Resolution.short_ten_iff e (by decide) (by decide)
example {n F k} (e : Eligible n 10 F) (h : n ≠ 6) : Refutes F k ↔ Resolution.Refutes F k :=
  Resolution.ten_iff e h
example : B 5 10 ≤ B 5 11 := B_mono_clauses (by decide) (by decide)
example (n : Nat) : B n 9 ≤ 13 := B_nine_upper n
example : 33 ≤ B 12 16 := B_twin_cycle (n := 12) (by decide)
example : Minimum (TwinCycle.formula 12 6) 33 := TwinCycle.minimum (by decide) (by decide)
example : B 20 23 ≤ 73 := B_deficiency_three (by decide)
example : ¬ ∃ F, Eligible 4 17 F := by rw [← feasible_iff]; decide
example (n : Nat) (h : 3 ≤ n) : B n (2^n - 3) = 2^n - 3 :=
  B_minus_three h
```

## Proof system

[Core.lean](Beavers/Core.lean) represents clauses as sets of signed variables and CNFs as lists of clauses. Input variable names are normalized to indices below n. Input clauses cost zero and all derived lines remain available for reuse. The goal is the empty clause.

* **One resolution** derives $A \lor B$ from $A \lor x$ and $\neg x \lor B$, removing the indicated pivot literals and taking the union.
* **One introduction** chooses two **signed literals** $\ell_1,\ell_2$ and a fresh variable $z$. It adds all three clauses $\neg z \lor \ell_1 \lor \ell_2$, $z \lor \neg\ell_1$, and $z \lor \neg\ell_2$ in a single step.

The [extension rule](https://cdn.aaai.org/ojs/7553/7553-13-11083-1-2-20201228.pdf#page=3) defines $z \leftrightarrow (\ell_1 \lor \ell_2)$. Either input can be a negated variable, including the output of an earlier introduction. Repeated and complementary inputs are allowed. The output must be distinct from both input variables and absent from every previous clause. [Signed.lean](Beavers/Signed.lean) proves the equivalence and checks the example $z \leftrightarrow (\neg x \lor \neg y)$, which implements NAND in one step.

`Derive F G r e` counts resolutions and introductions separately. `Refutes F k` asks for a derivation containing the empty clause with $r+e \le k$. An input empty clause therefore costs zero. For the empty family the Lean function returns zero, and the CLI reports that no such formula exists.

[Number.lean](Beavers/Number.lean) defines `Eligible n m F` and B. The theorem `max_min` proves that every feasible pair has an eligible formula attaining B and every eligible formula has a minimum cost at most B. The earlier maximum over all UNSAT inputs with **at most** n variables and m clauses is available separately as [Budget.B](Beavers/Budget.lean). Its [upper bounds](Beavers/BudgetBounds.lean) apply to the exact problem by `B_le_budget`.

## General results

For all feasible sizes,

$$
m-1 \le B(n,m) \le \min(2^n-1,T(m)).
$$

The clause bound has initial values $T(0),\ldots,T(4)=0,0,1,2,3$ and recurrence $T(m)=2T(m-2)+1$ for $m\ge5$.

For fixed deficiency $m-n$ there is a linear upper bound. Set $k=\min(m-n-1,n)$. The theorem [B_deficiency](Beavers/Number.lean) gives

$$
B(n,m)\le 2^k(n+1-k)-1.
$$

For $n\ge4$, [B_deficiency_three](Beavers/Three.lean) saves two more steps when $m=n+3$. The [two-cycle construction](Beavers/TwinCycle.lean) gives a lower bound for $m=n+4$.

$$
2n-1 \le B(n,n+3) \le 4n-7,
$$

$$
2n+2\lfloor n/2\rfloor-3 \le B(n,n+4) \le 8n-17.
$$

The CLI also uses these bounds beyond the table.

| Hypotheses | Exact value | Lean theorem |
| --- | --- | --- |
| $m=n+1$ | $n$ | `B_one` |
| $n\ge2$, $m=n+2$ | $2n-1$ | `B_two` |
| $m\le4$ | $m-1$ | `B_small` |
| $n=3$ | $5$ if $m=5$, otherwise $m-1$ | `B_three` |
| $n=4$ | `fourValue m` (see column 4) | `B_four` |
| $n=4$, $8\le m\le11$ | $11$ | `B_four_plateau` |
| $n=5$, $m=8$ | $10$ | `B_five_eight` |
| $5\le n\le7$, $m=9$ | $13$ | `B_nine_plateau` |
| $n=5$ or $7$, $m=10$ | $15$ | `B_five_ten`, `B_seven_ten` |
| $n=6$, $m=10$ | $16$ | `B_six_ten` |
| $m+2\ge2^n$ | $m-1$ | `B_near` |
| $n\ge3$, $m=2^n-3$ | $2^n-3$ | `B_minus_three` |
| $n\ge4$, $m=2^n-4$ | $2^n-4$ | `B_minus_four` |
| $n\ge4$, $m=2^n-5$ | $2^n-5$ | `B_minus_five` |

### A quadratic family in both variables and clauses

For each $k\ge 1$, the [binary simplex code](Beavers/Simplex.lean) gives a minimally unsatisfiable [formula](Beavers/SimplexCNF.lean) with

$$
n=2^k-1, \qquad m=2^k+4(n-k)\le 5n, \qquad
\text{minimum cost}=\frac{n(2n+1)}{3}.
$$

[Simplex.minimum](Beavers/SimplexProof.lean) proves this exact cost for the individual formula in both systems. Even if introductions are free, at least this many **resolutions** are necessary. For example, 63 variables and 292 clauses require 2,667 resolutions. Consequently $B(63,292)\ge 2667$. [B_quadratic](Beavers/Quadratic.lean) also gives $6B(n,m)\ge n^2$ whenever $n>0$ and $5n\le m\le 2^n$.

Give every nonempty subset of the $k$ message bits a variable for its parity. Each new bit adds a variable and an XOR with every previous coordinate. Encode each XOR by four ternary input clauses. The $2^k$ possible messages give exactly $2^k$ valid rows. For each row add a clause of width $n$ excluding just that row. Every exclusion has its own private row. For any one of the XOR clauses, choose the input bits it checks, flip just the checked output and compute the rest correctly. This satisfies every other clause.

For the lower bound, track the original coordinates common to all available clauses falsified by a given row. Initially there are $n$, at the end there are zero, and one resolution can remove at most one. A new gate preserves them by extending the row to satisfy the gate clauses.

When a row drops from $s$ coordinates to $s-1$, charge the least power of two at least $s$. All rows falsifying the resolvent agree on those $s-1$ remaining coordinates. Include the constant zero column. The [rectangle bound](Beavers/SimplexRectangle.lean) says that the number of such rows times the number of constant columns, rounded **up** to a power of two, is at most $2^k$. Thus each resolution costs at most $2^k$ across the $2^k$ rows. [CoordinateCost.lean](Beavers/CoordinateCost.lean) formalizes this argument. Summing the charges for one row gives $n(2n+1)/3$.

The matching ordinary proof removes the newest layer of XORs from each exclusion using one resolution per output. Resolve each pair of resulting clauses on the newest message bit and recurse. With $k+1$ bits the extra cost is $2^k(2^{k+1}-1)$, exactly the increase in the lower bound.

There are [exactly](Beavers/Quadratic.lean) $2^k n+12(n-k)$ literal occurrences in the input. This family therefore gives linear cost in the number of literal occurrences.

### Almost one resolution per input literal

[Projection.near_linear](Beavers/ProjectionBound.lean) gives, for every natural number $d$, a minimally unsatisfiable formula with $L$ input literal occurrences that needs **more than $dL/(d+1)$ resolutions**, even with free signed introductions. For example, taking $d=99$ forces more than $0.99L$ resolutions. The theorem also gives an ordinary proof in fewer than $L$ steps for these same formulas.

The [construction](Beavers/ProjectionCNF.lean) uses words $w$ of length $k\ge2$ over an alphabet of $q$ symbols. Let $w_{-i}$ be the word with position $i$ deleted. There are three kinds of clauses.

* For each position $i$, require at least one selected symbol with $\bigvee_a x_{i,a}$.
* For every position $i$ and partial word $u$ missing that position, require $y_{i,u}$ if all the symbols of $u$ are selected. This is the clause $y_{i,u}\lor\bigvee_{j\ne i}\neg x_{j,u_j}$.
* For each full word $w$, exclude its $k$ indicators being simultaneously true with $\bigvee_i\neg y_{i,w_{-i}}$.

Choosing one selected symbol per position gives a word whose indicators must all be true. [ProjectionMinimal.lean](Beavers/ProjectionMinimal.lean) proves that each clause is essential. The dimensions and literal count are

$$
n=kq+kq^{k-1},\qquad m=k+kq^{k-1}+q^k,\qquad L=kq+k^2q^{k-1}+kq^k.
$$

For each word, set exactly its selected symbols and indicators to true. This falsifies only its exclusion. Track the indicators common to the clauses it falsifies. If a resolution removes an indicator for two words, the two words agree on that projection. If either word retains a second indicator, the other word must also make that indicator true to falsify the resolvent. Agreement on two different projections forces the words to be identical.

Thus the [first $k-1$ removals](Beavers/LastPivot.lean) per word require separate resolutions. At most $q$ words share a last indicator. This gives [at least](Beavers/ProjectionCost.lean) $(k-1)q^k+q^{k-1}$ resolutions. An [ordinary proof](Beavers/ProjectionUpper.lean) resolves each exclusion against its $k$ implications, then combines the results in a $q$-way tree. Taking $k=4d+4$ and $q=k^2/2$ gives the claimed bounds.

### Exponential cost with a bounded number of introductions

[Tseitin.few_introductions](Beavers/TseitinBound.lean) gives, for every $t>0$, a minimally unsatisfiable CNF with $O(t)$ input literal occurrences, clause width at most three and at most three occurrences of each variable. **Every signed ER refutation using at most $t$ introductions needs at least $2^t$ resolutions.** An output can be reused arbitrarily often.

The explicit constant is large. With $A=3{,}600{,}000{,}000{,}000{,}000$, [Tseitin.tradeoff](Beavers/TseitinBound.lean) gives inputs with $t<n$ and $L \le A t$ such that every refutation with $r$ resolutions and $e$ introductions satisfies

$$
2^{t+e} \le 3^e r.
$$

Applying this with parameter $2t$ gives the first statement. [Tseitin.superlinear_bounded](Beavers/TseitinBound.lean) makes the restriction relative to $L$. For any $c$, there are inputs requiring more than $cL$ resolutions whenever $2Ae \le L$. In particular [Resolution.superlinear_literals](Beavers/TseitinBound.lean) settles the literal-count question for ordinary resolution. For unrestricted ER the tradeoff allows a linear number of steps when the proof uses enough introductions.

The proof uses the size-width method of [Ben-Sasson and Wigderson, *Short Proofs Are Narrow*, §§3–4](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf#page=6).

1. [TseitinExpander.lean](Beavers/TseitinExpander.lean) constructs a multigraph on $3s$ vertices with a spanning path, maximum degree 1312 and at most $163s$ edges. Each set of $s$ to $2s$ vertices has at least $s$ outgoing edges. A greedy choice decreases the total weight of deficient cuts by at least $1/32$ each time.
2. [TseitinParity.lean](Beavers/TseitinParity.lean) requires odd parity at one vertex and even parity elsewhere. Every edge contributes twice, so these requirements are inconsistent. A local assignment keeps each subsystem of at most $s$ equations separately solvable. If fewer than $s$ edges are fixed, a free boundary edge lets us solve any subsystem of up to $2s$ equations. If both answers to a query failed, the union of the two witnessing subsystems would contradict this.
3. [TseitinCNF.lean](Beavers/TseitinCNF.lean) encodes the parities by chains of XOR constraints. All auxiliary variables and clauses count toward the input. [StrategyCore.lean](Beavers/StrategyCore.lean) extracts a minimal core, and [StrategySparse.lean](Beavers/StrategySparse.lean) splits high-degree variables while preserving the number of simultaneous queries the strategy can answer.
4. [StrategyWidth.lean](Beavers/StrategyWidth.lean) forces a wide clause in any ordinary proof. [StrategySize.lean](Beavers/StrategySize.lean) repeatedly fixes a sign that satisfies many of these clauses. The number of surviving wide lines halves every fixed number of choices. At least one must survive, forcing exponentially many original lines. [GateElimination.lean](Beavers/GateElimination.lean) then accounts for signed introductions.

### What the counting arguments can prove about literal occurrences

Write $L$ for the [total number of input literal occurrences](Beavers/Literals.lean). A literal present in two clauses contributes twice. The signed ER question is whether, for every constant $c$, some minimally unsatisfiable input requires more than $cL$ steps.

[ChargeLimit.lean](Beavers/ChargeLimit.lean) proves that both lower-bound methods based on common coordinates can certify **at most $L-m+1$** steps. This limits the certificates themselves. The shortest proof of the formula could be longer.

* For ordered assignments, each positive charge needs an input clause falsified by this assignment and satisfied by every earlier one. The first charge is at most the width of that clause. Each subsequent charge is at most its width minus one.
* For the rectangle argument with $k$ tracked coordinates, all rows falsifying one input agree on those coordinates. Only clauses of width at least $k$ can be falsified. If there are $b$ such clauses, applying the rectangle inequality to each group of rows bounds every price by $b$. The last price is at most one because no agreement is needed on the empty set of coordinates. The total is at most $1+(k-1)b$ for $k>0$.

### Reducing the literal-count question to sparse inputs

[SuperlinearLiterals](Beavers/Sparsify.lean) asks for arbitrarily large ratios of minimum ER cost to $L$. Lean proves that this is equivalent to superlinear cost in $n$ or in $m$ on the class where **every clause has width at most three and each variable occurs at most three times in total**. The formula remains minimally unsatisfiable and the deficiency $m-n$ is unchanged. This reduction leaves the existence question open.

Two replacements use a fresh variable $z$ and signed literals $x,y$.

| When | Before | After |
| --- | --- | --- |
| [A clause is too wide](Beavers/SplitWidth.lean) | $x \lor y \lor C$ | $\neg z \lor x \lor y$ and $z \lor C$ |
| [A variable occurs too often](Beavers/SplitDegree.lean) | $x \lor C$ and $x \lor D$ | $\neg z \lor x$, $z \lor C$ and $z \lor D$ |

In the second row, at least two of the occurrences have the same sign. Use that signed literal for $x$. The [factoring argument](Beavers/Factor.lean) proves minimality and transfers a refutation back to the original input. For the first row introduce $z \leftrightarrow (x \lor y)$. For the second introduce $z \leftrightarrow (x \lor x)$. In each case two resolutions then supply the rest of the new clauses.

For a clause of width $w$ count $\max(w-3,0)$ and for a variable of degree $d$ count $\max(d-3,0)$. Their [sum](Beavers/Excess.lean) is initially at most $2L$ and drops by exactly one per replacement. After $t$ replacements the formula has $n+t$ variables, $m+t$ clauses and $L+2t\le 5L$ literal occurrences. Any proof of cost $r$ for it gives a proof of cost at most $r+3t\le r+6L$ for the original. Thus a witness exceeding a factor $5c+6$ gives a sparse witness exceeding $c$.

### Why the table has blank cells

[Deficiency.lean](Beavers/Deficiency.lean) proves Tarsi’s lemma, $n+1\le m$, by [saturating](Beavers/Saturation.lean) the formula and splitting a variable of minimum degree. Each essential clause needs a private falsifying assignment, giving $m\le2^n$. Conversely, [Number.lean](Beavers/Number.lean) constructs an example for every size between those limits by joining two smaller minimally unsatisfiable formulas with a fresh selector. One branch uses all the previous variables.

### Why adding clauses preserves a lower bound

[Monotone.lean](Beavers/Monotone.lean) proves `B_mono_clauses`, or $B(n,j) \le B(n,m)$ whenever $j \le m \le 2^n$. Saturate the original formula. If it has fewer than $2^n$ clauses, some clause $C$ omits a variable $x$. Replace it by $C\lor x$ and $C\lor\neg x$. Saturation gives a private assignment on each side, so both new clauses are essential. An ER refutation of the resulting formula transfers back to the original at no extra cost. This keeps all $n$ variables and adds exactly one clause.

### Why fixed deficiency gives a linear bound

In the saturated formula, splitting a variable of minimum degree leaves every other variable active on both sides. Both restrictions are minimally unsatisfiable, so Tarsi’s lemma bounds the frequency of either sign by $m-n$. If a sign occurs only once, [Singular.lean](Beavers/Singular.lean) eliminates the variable for at most $m-n$ resolutions, reducing both dimensions by one. Otherwise each branch loses at least two clauses, reducing the deficiency by at least one. Induction gives the linear bound above. At $k=n$ a full decision tree suffices.

This gives $n$ steps for $m=n+1$ and $2n-1$ for $m=n+2$. [Core.lean](Beavers/Core.lean) shows that a refutation using r resolutions has an unsatisfiable input core of size at most r+1. Minimality therefore gives the lower bound $m-1$. The cycle below gives the stronger lower bound for $m=n+2$.

### Saving two steps when $m=n+3$

[HardTwo.lean](Beavers/HardTwo.lean) shows that a formula on $d$ variables with $d+2$ clauses needs fewer than $2d-1$ steps if any literal occurs a number of times other than two. To see the consequence, consider a saturated formula with $n+3$ clauses where each sign occurs twice. Splitting any variable leaves $n+1$ clauses on $n-1$ variables on each side. Each deleted clause contains another literal, which now occurs at most once. Each side therefore costs at most $2n-4$. One final resolution gives $4n-7$.

[Three.lean](Beavers/Three.lean) handles the remaining cases. A variable of degree at most three costs at most two steps to eliminate. When all degrees are at least four and some literal occurs at least three times, [MaxSplit.lean](Beavers/MaxSplit.lean) gives at most $3n-3$ steps by splitting on a most frequent literal. The key [counting lemma](Beavers/Expansion.lean) says that any nonempty set of $t$ variables touches at least $t+2$ clauses. At equality the projection onto those variables is minimally unsatisfiable. This controls how many variables a split can lose.

### Why five clauses can take five steps

Take the three implications $x\to y$, $y\to z$, $z\to x$ and the clauses $x\lor y\lor z$ and $\neg x\lor\neg y\lor\neg z$. The implications force equality, and the two wide clauses exclude both constant assignments.

On a directed cycle of $d\ge2$ variables, this construction has $d+2$ clauses and minimum ER cost **exactly $2d-1$**. Resolving around the cycle reduces each wide clause to a unit in $d-1$ steps. One final resolution closes the proof. For the lower bound, extend the all-zero and all-one input assignments through each gate. For each assignment, track the original literals common to all clauses it falsifies. A resolution can remove at most one such literal. While two or more original literals remain for the all-one assignment, any new clause removing one of them still contains a literal true on the all-zero assignment. This gives $d$ steps for the all-zero assignment and at least $d-1$ additional steps for the all-one assignment. See [Polarity.lean](Beavers/Polarity.lean), [Cycle.lean](Beavers/Cycle.lean) and [ExactCycle.lean](Beavers/ExactCycle.lean).

### Two cycles and four extra clauses

Split the variables into two groups of sizes $a=\lfloor n/2\rfloor$ and $n-a$. Put a directed implication cycle on each group. Each cycle must be constant, so four assignments remain. Add four clauses of width $n$ excluding them individually. Every implication is essential too. If one edge is missing, a nonconstant assignment on that cycle can violate only the missing edge.

[Distance.lean](Beavers/Distance.lean) charges each resolution to the first assignment in a list that falsifies its conclusion. For a fixed assignment, track the literals common to all clauses it falsifies. A resolution can remove at most one. A new OR gate preserves them because the assignment extends to satisfy all three gate clauses.

Start with the all-zero assignment. It needs $n$ charges to reach the empty clause. A later assignment at Hamming distance at least $d$ from each earlier one needs at least $d-1$ charges of its own. Until then, each newly falsified clause still has a literal distinguishing it from each earlier assignment. This works even if the distinguishing literals differ for each pair.

Order the four assignments as $00,11,01,10$, with one bit per cycle. The charges total at least $n+(n-1)+2(a-1)$. For two six-variable cycles this gives $B(12,16)\ge33$. See [B_twin_cycle](Beavers/TwinCycle.lean).

The [matching construction](Beavers/TwinProof.lean) proves that the minimum for this particular formula is exactly $2n+2a-3$. In each of the four wide clauses, use $a-1$ resolutions around the shorter cycle to leave just its first variable from that cycle. Resolve the four results in pairs on this variable. The two remaining clauses involve only the larger cycle and take $2(n-a)-1$ more steps. For two groups of six the total is $4\cdot5+2+11=33$.

### Seven clauses

[SevenUpper.lean](Beavers/SevenUpper.lean) proves a uniform upper bound of nine steps. The five-variable cycle attains it. One useful case is when each variable occurs twice in each sign. Splitting on one variable deletes two input clauses per branch. Another variable then has at most one occurrence of one sign, and [Degree.lean](Beavers/Degree.lean) shows that the remaining five clauses cost at most four steps on each side.

With four variables the answer drops to **eight**. [FourSeven.lean](Beavers/FourSeven.lean) counts each occurrence in a binary clause with weight three, and other occurrences with weight two. After ruling out units, seven clauses contribute at least 42. A variable contributing more than ten would give an eight-step refutation by splitting or [eliminating it](Beavers/Eliminate.lean). Four variables can contribute only 40 without such a shortcut. [Seven.lean](Beavers/Seven.lean) certifies a matching lower bound with the method below.

### Why eight clauses can take eleven steps

The eight clauses in [Eight.lean](Beavers/Eight.lean) each exclude one of the following pairs of assignments. The bits are listed in variable order $x_3,x_2,x_1,x_0$, and a star means either value.

```text
*000   0*01   01*0   001*
*111   1*10   10*1   110*
```

These eight edges partition the four-dimensional cube. Pick one assignment from each edge. Each input clause excludes at most one of the eight selected assignments. [Overhead.lean](Beavers/Overhead.lean) shows that any ER proof costing less than $8+3$ would yield an ordinary resolution proof at least as short. The key is that the last indispensable introduction must contribute all three of its defining clauses.

For ordinary resolution, [Prefix.lean](Beavers/Prefix.lean) checks every possible prefix of three resolutions. After each prefix, there is still a choice of eight assignments with the same property for all available clauses. This forces at least seven more steps. [Tight.lean](Beavers/Tight.lean) rules out equality using clause weights checked by [Rank.lean](Beavers/Rank.lean). Seven steps would leave no room for reuse, and the empty clause has weight greater than the combined weight of eight inputs. This gives $3+8=11$ steps. The upper bound at eleven clauses applies throughout the four-variable plateau. The matching lower bounds use separate witnesses in [FourNine.lean](Beavers/FourNine.lean) and [FourTen.lean](Beavers/FourTen.lean), then a selector construction at eleven clauses.

[EightUpper.lean](Beavers/EightUpper.lean) proves a uniform upper bound of eleven steps. With **five variables** the answer drops to **ten**. [FiveEight.lean](Beavers/FiveEight.lean) gives a matching example. The [upper bound](Beavers/FiveEightUpper.lean) first handles units and variables occurring only once in one polarity. If all clauses have width at least three, each excludes at most one eighth of the assignments. The eight faces must partition the cube, so the two signs of each variable occur equally often. [Volume.lean](Beavers/Volume.lean) makes this counting argument precise. Some variable occurs at least three times in each sign, giving a short proof by splitting.

Otherwise a binary clause $x\lor y$ in the saturated formula has companions containing $x\lor\neg y$ and $\neg x\lor y$. After handling companions of width two, [coordinate permutations and sign changes](Beavers/CoverSymmetry.lean) reduce the three clauses to 20 patterns. [CoverSound.lean](Beavers/CoverSound.lean) proves that a search extending these patterns covers every remaining case. Each step picks an uncovered assignment and tries all compatible faces containing it. The kernel checks the search and the resulting decision trees. Run `python3 tools/cover.py` to regenerate the hints.

The lower-bound witnesses through nine clauses can be regenerated with `python3 tools/certificates.py` (Python 3.10+). The script groups prefixes that share witnesses and computes the weights by minimizing the number of decision-tree leaves on each face. Lean checks the certificates in the kernel. Building the project requires only Lean and Lake.

### Why nine clauses can take thirteen steps

The nine clauses of [NineInput.lean](Beavers/NineInput.lean) exclude these faces of the five-dimensional cube, in order $x_4,x_3,x_2,x_1,x_0$.

```text
01***   00*00   **001
*001*   *01*1   **110
1*0*0   11*11   1*10*
```

A refutation costing at most twelve could use at most eleven resolutions if a gate is indispensable. The nine input clauses and the gate's three defining clauses must all be used. This requires a tree with no shared lines. [TreeGate.lean](Beavers/TreeGate.lean) converts it to an ordinary proof within the same budget, for any signs on the two inputs.

[Prefix.lean](Beavers/Prefix.lean) checks four ordinary resolutions. In most cases a nine-point certificate forces at least nine more steps. Where that fails, the checker considers a fifth resolution and verifies an eight-point certificate. Both cases give a total of at least thirteen. The proof permits independent resolutions to be reordered and removes tautological lines. [Nine.lean](Beavers/Nine.lean) combines the arguments.

The five-variable bound is **exactly 13**. [NineUpper.lean](Beavers/NineUpper.lean) rules out a harder formula by counting literal occurrences. A key case is a split on a variable occurring three times with each sign. One side would have to be a six-clause problem requiring seven steps. [SixWidth.lean](Beavers/SixWidth.lean) shows that such a problem on four variables has at least four binaries and no ternary clauses. Only three clauses can shorten in the split, so the original formula would need a binary. [NineBinary.lean](Beavers/NineBinary.lean) shows that a binary would force two clauses of width at least four, which leaves too few occurrences to satisfy all the width constraints.

The [six-variable example](Beavers/SixNine.lean) excludes these faces, now in order $x_5,\ldots,x_0$.

```text
01****   *0*00*   *00**0
**0*11   ***101   001***
11*0**   1**1*0   1*1*1*
```

Here all four-step prefixes already admit nine-point certificates. [Prefix.of_ordinary](Beavers/Prefix.lean) transfers both lower bounds to ER using the tree argument. Together with the seven-variable cycle this gives $B(n,9)\ge13$ for $n=5,6,7$.

[SixNineUpper.lean](Beavers/SixNineUpper.lean) proves the matching upper bound and combines all cases to give **at most 13 steps for any nine clauses**. The six-variable case starts by ruling out units and variables occurring only once in one sign. If every clause has width at least three, [SixNineWide.lean](Beavers/SixNineWide.lean) shows that a hypothetical counterexample has at most five occurrences per variable. Some sign occurs three times. Splitting on it leaves six clauses on five variables, with at most two clauses shortened. Their faces can just cover the cube, so they must partition it. [Partition.lean](Beavers/Partition.lean) proves that a partition into $n+1$ faces using all $n$ coordinates fixes some coordinate in every face. That would give six occurrences of one variable.

With a binary clause, [CoverSixSymmetry.lean](Beavers/CoverSixSymmetry.lean) reduces the initial triples to 41 patterns. The search tracks which clauses can cover an uncovered assignment and which can supply a missing literal. [CoverReserve.lean](Beavers/CoverReserve.lean) counts how many clauses are needed when these sets of candidates are disjoint. If only one slot remains, all requirements outside those sets must be met by the same clause. [CoverDemandSound.lean](Beavers/CoverDemandSound.lean) verifies the search, and [CoverTree.lean](Beavers/CoverTree.lean) checks the proofs, allowing later trees to reuse earlier results. Run `python3 tools/cover6.py` to regenerate the hints.

### Why five variables and ten clauses take exactly fifteen steps

The [five-variable example](Beavers/FiveTen.lean) excludes these faces, again in order $x_4,\ldots,x_0$.

```text
000**   0*100   *0*01   *011*   01**1
111**   1*011   *1*10   *100*   10**0
```

For ordinary resolution, [FiveTenOrdinary.lean](Beavers/FiveTenOrdinary.lean) groups the 36 possible first resolutions into four classes under [signed permutations](Beavers/PrefixSymmetry.lean) preserving the input. After five resolutions a ten-point certificate usually suffices. Where it fails, the search checks up to three further resolutions, reducing the certificate size by one each time. Run `python3 tools/five_ten.py` to regenerate the hints.

With a budget of 14 steps, an indispensable gate leaves at most 13 resolutions to combine 13 clauses. At most one line can be reused. [SharedGate.lean](Beavers/SharedGate.lean) and [GateSplit.lean](Beavers/GateSplit.lean) convert any such proof into an ordinary one within the budget, as described [above](#comparing-the-two-proof-systems). This argument also applies to the seven-variable example.

The matching [upper bound](Beavers/FiveTenUpper.lean) starts with a saturated formula. [TenDegree.lean](Beavers/TenDegree.lean) rules out units and signs occurring only once in any counterexample. [TenBinary.lean](Beavers/TenBinary.lean) rules out binary clauses using a counting argument. When a literal occurs in a unique clause of width $w$ on $n$ active variables, its opposite occurs at most $2^{n-w}$ times. To see why, flip the pivot in a private assignment of each opposite clause. The resulting assignments are distinct and must all falsify the unique clause. [SingularWidth.lean](Beavers/SingularWidth.lean) proves this bound.

Once every clause has width at least three, each variable can occur at most six times in a counterexample. Counting occurrences gives $3\cdot10 \le 6\cdot5$ with equality, so every clause has width three. [CoverTernaryProof.lean](Beavers/CoverTernaryProof.lean) normalizes one clause to `000**` and verifies the remaining search. Lean checks all 131 resulting tree certificates. Run `python3 tools/ternary.py` to regenerate the hints.

### Why six variables and ten clauses take exactly sixteen steps

The [six-variable example](Beavers/SixTen.lean) needs [exactly 16 steps in both systems](Beavers/Bounds.lean). It is `mu_6_10_5307.cnf` in [Peitl and Szeider’s catalogue](https://doi.org/10.5281/zenodo.3951546). In order $x_5,\ldots,x_0$, the excluded faces are

```text
****00   *0*1*1   0**11*   0010**   01**01
**00**   *11*1*   1*1**1   1101**   10**10
```

[Orbits.lean](Beavers/Orbits.lean) reduces the first resolution to six choices. [SixTenChecks.lean](Beavers/SixTenChecks.lean) checks 12,618,170 six-step prefixes. A collection of 112 ten-point certificates covers all but 24 of them. For the remaining branches, the checker uses 66 nine-point and nine eight-point certificates after seven and eight steps respectively. Run `python3 tools/six_ten.py` to regenerate the hints.

At cost 15, one indispensable gate leaves at most 14 resolutions for 13 distinct inputs. The trace can merge two pairs of requests. [TwoMerges.lean](Beavers/TwoMerges.lean) charges each shared line once and then makes it free. If an earlier gate also occurs, at most one of its clauses can be used. Setting its fresh literal to true satisfies that clause.

[ThreeBlocks.lean](Beavers/ThreeBlocks.lean) starts with three pairs of private assignment blocks. A shared clause that splits a block incurs an extra charge. Otherwise it can touch at most one of the pairs without covering an entire pair and earning the extra charge there. Two shared lines leave at least one pair for the empty clause, which also earns the extra charge. The [certificate](Beavers/TripleCertificate.lean) checks that at least one of two triples of pairs works for each of the 144 ordered pairs of signed inputs, including repeated and complementary literals. [BlockCertificate.lean](Beavers/BlockCertificate.lean) reduces inputs outside the six original variables to constants or signed projections.

The [upper bound](Beavers/SixTenExact.lean) starts by saturating the formula. If a sign occurs only once, [SixTenStructure.lean](Beavers/SixTenStructure.lean) either eliminates a variable in at most three steps and uses the 13-step bound for five variables and nine clauses, or finds another literal that occurs at least five times with at least two occurrences of its opposite. Splitting on this literal costs at most $5+10+1=16$ steps.

Otherwise a binary clause gives 41 starting triples up to symmetry. If all clauses have width at least three, one must be ternary because ten clauses of width four or more exclude at most 40 of the 64 assignments. Normalize it to `000***`. In either search, each selected clause must retain a private assignment on both sides of every variable missing from it. [CoverProtect.lean](Beavers/CoverProtect.lean) uses this requirement to discard candidates. The [kernel checks](Beavers/CoverSixTenCases.lean) cover 82,770 completions with a binary clause and 5,745 without one. Only 11 certificates use a shared line. Run `python3 tools/cover_six_ten.py` with Python 3.10+ and a C++20 compiler supporting 128-bit integers to regenerate the hints.

### Why seven variables and ten clauses take exactly fifteen steps

The [seven-variable example](Beavers/SevenTen.lean) needs **exactly 15 steps**. It is `rsmu/rsmu_7_10/mu_101.cnf` in the same catalogue. In order $x_6,\ldots,x_0$, the excluded faces are

```text
*****00   ****0*1   **00*1*   00*1***   *11*1**
1**11**   01***1*   *010***   **0*101   1***010
```

[SevenTenSteps.lean](Beavers/SevenTenSteps.lean) checks 16 first moves up to symmetry. The search uses 91 ten-point certificates after five resolutions. For the remaining branches, it uses 66 nine-point, 15 eight-point and four seven-point certificates after six, seven and eight resolutions respectively. [PackedCertificate.lean](Beavers/PackedCertificate.lean) stores each packing with the maximal faces of weight one. [PackedRank.lean](Beavers/PackedRank.lean) reconstructs the weights and checks their inequalities in parallel using bit operations. Run `python3 tools/seven_ten.py` to regenerate the hints.

The preliminary upper bounds $B(7,10)\le17$ and $B(8,11)\le20$ use [OneConflict.lean](Beavers/OneConflict.lean). In a minimal problem with one more clause than variables, two clauses must conflict if their private assignments span their respective faces. To see this, contract a variable occurring only once in each sign. If the two clauses do not already conflict on it, both can be kept and no new active literal appears on either one. Repeat in the smaller problem.

[ThreeSplit.lean](Beavers/ThreeSplit.lean) applies this to a split on the most frequent literal. When one branch has deficiency one and the other deletes two clauses, those two clauses retain their private assignments on the first branch. They therefore conflict. Unless another variable already gives a cheap split, the conflicting variable has a sign occurring at most once in the second branch. This saves one resolution by [HardTwo.lean](Beavers/HardTwo.lean). [SevenTenUpper.lean](Beavers/SevenTenUpper.lean) handles the remaining case where all signs occur twice by finding a binary clause and eliminating one of its variables.

The [matching upper bound](Beavers/SevenTenExact.lean) starts by saturating the formula. [SevenTenStructure.lean](Beavers/SevenTenStructure.lean) shows that in a hypothetical counterexample every literal occurs two to four times. If one sign occurs at least three times, its opposite occurs exactly twice. Setting the frequent sign true leaves a minimal problem with one more clause than active variables.

A minimal input with $s$ clauses refuted in $s-1$ resolutions leaves no room for reuse. Removing the last pivot makes each of its two parents exclude the entire smaller cube. Under resolution the number of assignments excluded by a clause is at most the sum for its parents. Thus on the smaller cube the input faces, counted with multiplicity, must cover at least twice its size. [RootVolume.lean](Beavers/RootVolume.lean) proves this also when the list of free variables includes unused coordinates.

If every clause has width at least three, apply this test after setting a most frequent sign true. On the five remaining coordinates, the required total is at least 64. A surviving clause contributes at most 4 points, plus 8 for containing the first pivot and 4 for containing the last. [SevenTenWide.lean](Beavers/SevenTenWide.lean) shows that equality is necessary. It rules out frequency four and forces every clause to be ternary, with at least three variables of degree five. That would give at least $3\cdot5+4\cdot4=31$ occurrences in ten ternary clauses.

With a binary clause, [CoverSevenSymmetry.lean](Beavers/CoverSevenSymmetry.lean) gives 74 starting triples. [CoverSevenSplit.lean](Beavers/CoverSevenSplit.lean) checks further signed permutations that preserve the selected faces. The [remaining search](Beavers/CoverSevenCases.lean) checks 9,912 completed covers. For 50 of them the certificate first derives one or two clauses that can be reused. All certificates cost at most 15 resolutions. Run `python3 tools/cover7.py` with Python 3.10+ and a C++20 compiler supporting 128-bit integers to regenerate the hints. Lean and Lake alone suffice to verify them.

### Other proof ideas

* [Core.lean](Beavers/Core.lean) and [Lower.lean](Beavers/Lower.lean) show that a refutation using r resolutions has an unsatisfiable input core of size at most r+1, regardless of introductions. Splitting the assignment cube constructs minimally unsatisfiable inputs of every size from 1 to $2^n$.
* [Upper.lean](Beavers/Upper.lean) converts a decision tree to a resolution derivation. [Near.lean](Beavers/Near.lean) shows how to save one or two resolutions when the formula has fewer clauses than assignments. [Matching.lean](Beavers/Matching.lean) and [Prune.lean](Beavers/Prune.lean) save a third resolution when there are at least four fewer clauses than assignments. [FiveEdges.lean](Beavers/FiveEdges.lean) and [Square.lean](Beavers/Square.lean) save four steps when the deficit is at least five.
* [Small.lean](Beavers/Small.lean) and [Sparse.lean](Beavers/Sparse.lean) prove the clause bound by unit propagation, branching, and eliminating a variable when one polarity occurs in just one distinct clause.
* [Restriction.lean](Beavers/Restriction.lean) proves $B(n+1,m+k)\ge B(n,m)+k$ for feasible $(n,m)$ and $1\le k\le2^n$. A new selector chooses between an extremal formula and a minimally unsatisfiable k-clause formula. Restricting the selector preserves a proof of the first formula and accounts separately for at least k resolutions needed by the second. Iterating it to add $d$ variables requires at least $d$ extra clauses.
* [Branch.lean](Beavers/Branch.lean) combines both budgets. If one sign occurs only once, choose the cheaper of elimination and a split. Otherwise each side of a split removes at least two clauses. A binary clause creates a unit on one side. If all clauses have width at least three, [Incidence.lean](Beavers/Incidence.lean) finds a variable occurring at least as often as the average. When every literal occurs exactly twice, each branch leaves another variable with at most one occurrence of one sign.
* [CoreStep.lean](Beavers/CoreStep.lean) tracks exact dimensions after saturation. If every literal occurs at least twice, dropping two or three clauses keeps all the nonpivot variables active. A binary clause then lets one branch eliminate a unit. When both literals of a binary occur exactly twice, satisfying one leaves just one occurrence of the other. The recurrence compares the cost of eliminating that variable with the usual split bound.
* [BinaryElim.lean](Beavers/BinaryElim.lean) handles a binary $l\lor k$ when $\neg k$ occurs twice. Another clause containing $l$ also contains $\neg k$ by saturation. Resolving it with the binary removes $\neg k$ from it. Now only one clause contains $\neg k$, so we can eliminate the variable of $k$ at a cost bounded by the original frequency of $k$. A minimal core after the first resolution can lose at most one clause, since we can replace the resolvent by its two parents. All other variables stay active.
* [TwoSingles.lean](Beavers/TwoSingles.lean) applies when every literal occurs exactly twice and all clauses have width at least three. In a clause deleted by a split, two other literals each lose one occurrence. Their remaining occurrences lie in different clauses. One of the two elimination orders costs at most four steps in total.
* [FourDrop.lean](Beavers/FourDrop.lean) handles a split that deletes four clauses. Suppose every literal occurs at least twice and two other variables disappear. Both variables occur in all four deleted clauses. Saturation forces all four sign patterns on the pair, so three resolutions replace those clauses by one clause omitting both variables.
* [Profile.lean](Beavers/Profile.lean) checks the bounds for arbitrary subproblems and [CoreProfile.lean](Beavers/CoreProfile.lean) checks the sharper bounds for exact dimensions. Run `python3 tools/profile.py` and `python3 tools/core_profile.py` to reproduce the proposed rows. [Residual.lean](Beavers/Residual.lean) lifts proofs from the smaller problems back to the original input.

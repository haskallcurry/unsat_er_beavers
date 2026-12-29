# Extended resolution beavers

**B(n, m)** is the largest minimum extended resolution (ER) refutation cost among unsatisfiable CNFs with at most **n variables** and **m clauses**. This Lean 4 project proves exact values for every budget with **n ≤ 4** or **m ≤ 8**, as well as several general bounds.

## Small beavers

A single number is exact. A range gives inclusive lower and upper bounds. The seven-clause row shows how the maximum rises from **6** to **8** to **9** as the variable budget grows.

**m** = clause budget (rows), **n** = variable budget (columns). A blank cell repeats its neighbor above or to the left when $m>2^n$, $n\ge m$, or $m\ge4$ and $n\ge m-1$.

| m/n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1 |  |  |  |  |  |  |  |  |  |
| 3 |  | 2 |  |  |  |  |  |  |  |  |
| 4 |  | 3 |  |  |  |  |  |  |  |  |
| 5 |  |  | 5 |  |  |  |  |  |  |  |
| 6 |  |  | 5 | 7 |  |  |  |  |  |  |
| 7 |  |  | 6 | 8 | 9 |  |  |  |  |  |
| 8 |  |  | 7 | 11 | 11 | 11 |  |  |  |  |
| 9 |  |  |  | 11 | 13–15 | 13–18 | 13–18 |  |  |  |
| 10 |  |  |  | 11 | 13–19 | 14–21 | 14–23 | 15–23 |  |  |
| 11 |  |  |  | 11 | 14–20 | 15–28 | 15–31 | 15–32 | 17–32 |  |
| 12 |  |  |  | 12 | 15–23 | 16–32 | 16–38 | 16–43 | 17–45 | 19–45 |
| 13 |  |  |  | 13 | 16–23 | 17–35 | 17–49 | 17–55 | 18–57 | 19–58 |
| 14 |  |  |  | 13 | 17–23 | 18–40 | 18–57 | 18–68 | 19–76 | 20–79 |
| 15 |  |  |  | 14 | 18–25 | 19–43 | 19–61 | 19–83 | 20–99 | 21–103 |
| 16 |  |  |  | 15 | 19–25 | 20–47 | 20–69 | 20–99 | 21–119 | 22–134 |

**Every endpoint in the table is verified by Lean.** The command `lake exe bounds --table` uses the functions in [Beavers.bounds](Beavers/Bounds.lean), which proves that the two computed endpoints enclose B for all inputs. The certificate checks run in the Lean kernel.

### Related work

Tomáš Peitl and Stefan Szeider study ordinary resolution in [Finding the Hardest Formulas for Resolution](https://ac.tuwien.ac.at/files/tr/ac-tr-20-008.pdf) (CP 2020, TU Wien AC-TR-20-008). Their length includes the input clauses used. For a minimally unsatisfiable formula with $m$ clauses, subtract $m$ to count just the resolution steps. Here inputs are free, the budgets are upper limits, and an ER proof can also introduce variables. Their results guide the search for examples. The table above uses only the proofs in this repository.

## Run

The project uses Lean 4.34.0 and its standard library. With Lean and Lake available, run the following from the repository root.

```sh
lake build
lake exe bounds 4 6
lake exe bounds 5 7
lake exe bounds --table
```

To use the results in Lean, import the library.

```lean
import Beavers
open Beavers

example : B 4 6 = 7 := exact_of_bounds (by decide)
example : B 4 8 = 11 := exact_of_bounds (by decide)
example : B 5 7 = 9 := B_seven (by decide)
example : B 6 8 = 11 := B_eight (by decide)
example : 13 ≤ B 5 9 := Certificate.Nine.lower
example (n : Nat) (h : 3 ≤ n) : B n (2^n - 3) = 2^n - 3 :=
  B_minus_three h
```

## Proof system

[Core.lean](Beavers/Core.lean) represents clauses as sets of signed variables and CNFs as lists of clauses. Input variable names are normalized to indices below n. Input clauses cost zero and all derived lines remain available for reuse. The goal is the empty clause.

* **One resolution** derives $A \lor B$ from $A \lor x$ and $\neg x \lor B$, removing the indicated pivot literals and taking the union.
* **One introduction** chooses variables $x,y$ and a fresh $z$ and adds all three clauses $\neg z \lor x \lor y$, $z \lor \neg x$, and $z \lor \neg y$. This defines $z \leftrightarrow (x \lor y)$. The inputs are variables and may coincide.

`Derive F G r e` counts resolutions and introductions separately. `Refutes F k` asks for a derivation containing the empty clause with $r+e \le k$. An input empty clause therefore costs zero. For $m=0$ there is no eligible formula, and the convention is $B(n,0)=0$.

[Number.lean](Beavers/Number.lean) defines B as the least uniform cost bound. The theorem `max_min` proves that when $m>0$ an eligible formula attains this bound and every eligible formula has a minimum cost at most B.

## General results

For all budgets, using truncated natural subtraction,

$$
\min(m,2^n)-1 \le B(n,m) \le \min(2^n-1,T(m)).
$$

The clause bound has initial values $T(0),\ldots,T(4)=0,0,1,2,3$ and recurrence $T(m)=2T(m-2)+1$ for $m\ge5$.

| Hypotheses | Exact value | Lean theorem |
| --- | --- | --- |
| $m\le4$ | $\min(m,2^n)-1$ | `B_small` |
| $n\le2$ | $\min(m,2^n)-1$ | `B_two_vars` |
| $n=3$ | $5$ if $m=5$, otherwise $\min(m,8)-1$ | `B_three` |
| $n\ge3$, $m=5$ | $5$ | `B_five` |
| $n\ge4$, $m=6$ | $7$ | `B_six` |
| $n\ge5$, $m=7$ | $9$ | `B_seven` |
| $n\ge4$, $m=8$ | $11$ | `B_eight` |
| $n=4$, all $m$ | `fourValue m` (see column 4) | `B_four` |
| $n=4$, $8\le m\le11$ | $11$ | `B_four_plateau` |
| $m+2\ge2^n$ | $\min(m,2^n)-1$ | `B_near` |
| $n\ge3$, $m=2^n-3$ | $2^n-3$ | `B_minus_three` |
| $n\ge4$, $m=2^n-4$ | $2^n-4$ | `B_minus_four` |
| $n\ge4$, $m=2^n-5$ | $2^n-5$ | `B_minus_five` |

### Why the table has blank cells

[Domination.lean](Beavers/Domination.lean) proves `dominated_eq` for the predicate used by the table printer. For $m\ge4$ and $n\ge m-2$ it proves the stronger identity

$$
B(n,m) = \max\bigl(B(m-3,m),\,2m-5\bigr).
$$

Take a minimally unsatisfiable core with $a$ active variables and $b$ clauses. [Deficiency.lean](Beavers/Deficiency.lean) proves $b\ge a+1$ by [saturating](Beavers/Saturation.lean) the core and splitting a variable of minimum degree. [Singular.lean](Beavers/Singular.lean) proves that $b=a+1$ costs exactly $a$ steps and $b=a+2$ costs at most $2a-1$. Any smaller core in the identity uses at most $m-3$ variables. [Rename.lean](Beavers/Rename.lean) transfers its ER proof to the original input, keeping the auxiliary variables fresh. The cycle on $m-2$ variables attains the other term.

### Why five clauses can take five steps

Take the three implications $x\to y$, $y\to z$, $z\to x$ and the clauses $x\lor y\lor z$ and $\neg x\lor\neg y\lor\neg z$. The implications force equality, and the two wide clauses exclude both constant assignments.

On a directed cycle of $d\ge1$ variables, this construction has $d+2$ clauses and minimum ER cost **exactly $2d-1$**. Resolving around the cycle reduces each wide clause to a unit in $d-1$ steps. One final resolution closes the proof. For the lower bound, every introduction is satisfied by both constant assignments. Each resolution can remove at most one variable from the literals common to all positive clauses or to all negative clauses. Only the empty clause can make progress on both sides at once. See [Polarity.lean](Beavers/Polarity.lean) and [Cycle.lean](Beavers/Cycle.lean).

### Seven clauses

[SevenUpper.lean](Beavers/SevenUpper.lean) proves a uniform upper bound of nine steps. The five-variable cycle attains it. One useful case is when each variable occurs twice in each sign. Splitting on one variable deletes two input clauses per branch. Another variable then has at most one occurrence of one sign, and [Degree.lean](Beavers/Degree.lean) shows that the remaining five clauses cost at most four steps on each side.

With four variables the answer drops to **eight**. [FourSeven.lean](Beavers/FourSeven.lean) counts each occurrence in a binary clause with weight three, and other occurrences with weight two. After ruling out units, seven clauses contribute at least 42. A variable contributing more than ten would give an eight-step refutation by splitting or [eliminating it](Beavers/Eliminate.lean). Four variables can contribute only 40 without such a shortcut. [Seven.lean](Beavers/Seven.lean) certifies a matching lower bound with the method below.

### Why eight clauses can take eleven steps

The eight clauses in [Eight.lean](Beavers/Eight.lean) each exclude one of the following pairs of assignments. The bits are listed in variable order $x_3,x_2,x_1,x_0$, and a star means either value.

```text
*000   0*01   001*   01*0
*111   10*1   1*10   110*
```

These eight edges partition the four-dimensional cube. Pick one assignment from each edge. Each input clause excludes at most one of the eight selected assignments. [Overhead.lean](Beavers/Overhead.lean) shows that any ER proof costing less than $8+3$ would yield an ordinary resolution proof at least as short. The key is that the last indispensable introduction must contribute all three of its defining clauses.

For ordinary resolution, [Certificate.lean](Beavers/Certificate.lean) checks every possible prefix of three resolutions. After each prefix, there is still a choice of eight assignments with the same property for all available clauses. This forces at least seven more steps. [Tight.lean](Beavers/Tight.lean) rules out equality using clause weights checked by [Rank.lean](Beavers/Rank.lean). Seven steps would leave no room for reuse, and the empty clause has weight greater than the combined weight of eight inputs. This gives $3+8=11$ steps. The upper bound at eleven clauses then settles all four budgets from eight through eleven.

The data in Seven.lean and Eight.lean can be regenerated with `python3 tools/certificates.py` (Python 3.10+). The script groups prefixes that share witnesses and computes the weights by minimizing the number of decision-tree leaves on each face. Lean checks the certificates in the kernel. Building the project requires only Lean and Lake.

### Why extra variables do not raise the eight-clause maximum

By `B_cut`, it suffices to handle five active variables. [LowDegree.lean](Beavers/LowDegree.lean) proves that a minimal six-clause problem needing seven steps must use each active literal exactly twice. [EightDegree.lean](Beavers/EightDegree.lean) uses that restriction in the branches of a hypothetical eight-clause counterexample. Counting the occurrences forces both signs of all five variables to occur twice.

That leaves 20 literal occurrences, so at least four of the eight clauses are binary. [EightUpper.lean](Beavers/EightUpper.lean) shows that in a saturated counterexample each sign can belong to at most one binary clause. Eight binary occurrences on five variables therefore put both signs of some variable in binary clauses. Splitting on that variable leaves two branches costing at most five each. The total is at most $5+5+1=11$.

### A nine-clause example requiring at least thirteen steps

The nine clauses of [NineInput.lean](Beavers/NineInput.lean) exclude these faces of the five-dimensional cube, in order $x_4,x_3,x_2,x_1,x_0$.

```text
01***   00*00   **001
*001*   *01*1   **110
1*0*0   11*11   1*10*
```

[Pairs.lean](Beavers/Pairs.lean) pairs two private assignments per clause. Each possible nonconstant pivot, including the output of one OR introduction, separates some pair. Count the pairs containing a falsifying assignment and add one if the clause is false on every selected assignment. This weight is subadditive under resolution. Each input has weight one, the gate clauses have weight zero, and the empty clause has weight ten. [Tight.lean](Beavers/Tight.lean) uses the weight to show that any ER refutation costing at most twelve would give an ordinary refutation at that cost.

[Prefix.lean](Beavers/Prefix.lean) checks four ordinary resolutions. In most cases a nine-point certificate forces at least nine more steps. Where that fails, the checker considers a fifth resolution and verifies an eight-point certificate. Both cases give a total of at least thirteen. The proof permits independent resolutions to be reordered and removes tautological lines. [Nine.lean](Beavers/Nine.lean) combines the arguments. Run `python3 tools/nine.py` to regenerate the two witness tables.

### Other proof ideas

* [Core.lean](Beavers/Core.lean) and [Lower.lean](Beavers/Lower.lean) show that a refutation using r resolutions has an unsatisfiable input core of size at most r+1, regardless of introductions. Splitting the assignment cube constructs minimally unsatisfiable inputs of every size from 1 to $2^n$.
* [Upper.lean](Beavers/Upper.lean) converts a decision tree to a resolution derivation. [Near.lean](Beavers/Near.lean) shows how to save one or two resolutions when the formula has fewer clauses than assignments. [Matching.lean](Beavers/Matching.lean) and [Prune.lean](Beavers/Prune.lean) save a third resolution when there are at least four fewer clauses than assignments. [FiveEdges.lean](Beavers/FiveEdges.lean) and [Square.lean](Beavers/Square.lean) save four steps when the deficit is at least five.
* [Small.lean](Beavers/Small.lean) and [Sparse.lean](Beavers/Sparse.lean) prove the clause bound by unit propagation, branching, and eliminating a variable when one polarity occurs in just one distinct clause.
* [Restriction.lean](Beavers/Restriction.lean) proves $B(n+1,m+k)\ge B(n,m)+k$ for $m>0$ and $0\le k\le2^n$. A new selector chooses between an extremal formula and a minimally unsatisfiable k-clause formula for positive k. Restricting the selector preserves a proof of the first formula and accounts separately for at least k resolutions needed by the second. Iterating this argument lifts the cycle lower bounds to larger budgets.
* [Branch.lean](Beavers/Branch.lean) combines both budgets. If one sign occurs only once, choose the cheaper of elimination and a split. Otherwise each side of a split removes at least two clauses. A binary clause creates a unit on one side. If all clauses have width at least three, [Incidence.lean](Beavers/Incidence.lean) finds a variable occurring at least as often as the average. When every literal occurs exactly twice, each branch leaves another variable with at most one occurrence of one sign.
* [Profile.lean](Beavers/Profile.lean) checks the upper bounds for the table in the kernel. Run `python3 tools/profile.py` to reproduce its proposed rows. [Residual.lean](Beavers/Residual.lean) lifts proofs from the smaller problems back to the original input.

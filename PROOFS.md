# From the paper to the Lean statements

All names below are in `Delone`. Consult [Statements.lean](Statements.lean) and its [captured output](evidence/statements.txt) for the quantifiers. The linear upper bounds have one hypothesis, Green’s theorem on large primitive groups, described in section 4. Everything else is proved.

## 1. What the recognition theorem says

[Match](Delone/Match.lean) uses `E d = EuclideanSpace ℝ (Fin d)` and the full group `Motion d` of real affine isometry equivalences. Products act from right to left. Orientation is unrestricted. A set `X` has site type `↥X`. The assumption `Data X R` gives positive R, a site within distance R of **each ambient point**, and a positive spacing witness. The main result works with any closed covering bound. For the infimum convention, [Order](Delone/Order.lean) uses the least such bound.

`Match X Y t x y g` fixes the prescribed image of x and gives equivalence of membership for every point of the closed t-ball about x. `match_iff` proves equivalence with equality of the patch image and the target patch, together with the center equation. `stab X t x` is a subgroup of actual ambient motions. `Few X ρ m` includes finiteness of the quotient of all sites by pointed ρ-matches before a bound on its natural cardinality can be used.

The paper’s linear recognition theorem is [`radius`](Delone/Radius.lean), conditional on `LinearBound B` and B ≥ 1. Its multiplier is `K B = 34 + 2B`. For ρ ≥ KmdR and at most m types, `Conclusion` gives

- symmetry of each supplied ρ-match,
- equality of the ρ-type and global orbit relations, with a finite orbit count exactly equal to the number of ρ-types,
- determination up to a single ambient motion for any nonempty Y with `Occurs X Y ρ`.

In the last clause, every site of **Y** must have a pointed ρ-match into X. There is no common covering bound and no assumption that all types in X occur in Y. [Propagation](Delone/Propagation.lean) proves this direction for the same map along every edge.

[`main_results`](Delone/Main.lean) assumes `GreenAlternating` and gives the recognition theorem, both bounds on the optimal multiplier, both bounds on the maximal drop and the expanding window with **one integer B before all dimensions, type counts and sets**. The spacing does not enter the constant. [`quadratic_radius`](Delone/Packing.lean) is the recognition theorem without the hypothesis, with B replaced by 5d.

[`regularityRadius`](Delone/Order.lean) is the infimum in display (1.1), over all s > 0 such that one type at radius sR forces regularity for every Delone set in dimension d with exact covering radius R. [`radius_lower`](Delone/Sharp.lean) is the lower bound 2d for every d ≥ 1. It uses the quadratic bound only to know that the infimum is over a nonempty set.

## 2. From local stability to global symmetry

| Paper step | Checked declarations and files |
|---|---|
| Restriction and motion group | [Match](Delone/Match.lean) proves `Match.cut`, `inv`, `mul`, `shift`, `conj_iff` and `transfer`. Conjugation respects the entire local group. |
| Closed 2R graph and span | [Geometry](Delone/Geometry.lean) proves local finiteness by compact ball covers. The gap lemma makes the region reachable under any neighbor-closed predicate clopen. [Faithful](Delone/Faithful.lean) excludes nonzero normals to patch differences and obtains an injective restriction to a finite patch. [Frame](Delone/Frame.lean) deduces the full span and a basis. |
| Propagation | [Propagation](Delone/Propagation.lean) uses `Plateau.same` to correct an arbitrary larger match by an element at the source. `Plateau.other` composes a cross-set match with a return match. `Plateau.propagate` proves local equivalence everywhere on X. Covering X makes the equivalence apply to a preimage of every ambient point. |
| Types and counting | [Types](Delone/Types.lean) constructs the surjective restriction between actual quotients, proves strict increase for a changed relation and chooses distinct H-representatives via `Few.reps`. [Count](Delone/Count.lean) bounds changes of pairs and finite families. [Stabilize](Delone/Stabilize.lean) finds a common index among all q transitions including the last. |
| Uniform radii | [Radii](Delone/Radii.lean) uses J = md, L = 16(J+1)R, q = mBd+m, H = L+2qR. The inequalities J ≤ q and H ≤ KmdR leave room for both simultaneous comparisons. |
| Regular-set drops | [Radius](Delone/Radius.lean) uses transitivity at an auxiliary horizon for separation. The grid begins at 2R with zero-based index i denoting 2(i+1)R. L for J = d occurs at index 8(d+1)−1. `finite_drops` turns the uniform prefix bound into finiteness and the same cardinal bound on the entire set of drop indices. |

## 3. Separation of the local groups

The proposition on separation is [`separation`](Delone/Separation.lean). Its representatives come from the finite quotient. There is no separation hypothesis on the local group here.

- [Deviation](Delone/Deviation.lean) uses the pointwise norm inequality defining `Dev`, equivalent to the operator bound for a linear map minus the identity. `small_comm` and `all_comm` control the linear parts. [Local](Delone/Local.lean) checks both commutator words and the translation estimate. Validity requires both directions on inputs and puts no restriction on the output radius.
- [Commute](Delone/Commute.lean) keeps the reserve s − 8u/3 ≥ 2R while u and v shrink by factors of four. Its induction starts from a finite n with 2Rv+u < (n+1)σ. The base case uses spacing and `Data.faithful`. [Descent](Delone/Descent.lean) uses the finite order of the original centered g. When D = [g,h] commutes with g, the identities Dⁱ = [gⁱ,h] give a closed displacement sum with all linear parts within 1/4 of the identity. It follows that D = 1. Intermediate words need no finite-order or stabilizer premise.
- [Average](Delone/Average.lean) successively averages finite orbits of commuting motions. [Fixed](Delone/Fixed.lean) proves nonemptiness and transport for the nested affine spaces defined by the actual small elements at sites within 2jR. [Rank](Delone/Rank.lean) finds a single unchanged index by summing direction ranks. Inclusion, equal direction rank and a point of the smaller space give equality.
- [Separation](Delone/Separation.lean) transfers the equality from representatives, then along neighbors. A common fixed point and the finite representative list bound displacement of a purported small motion on all sites. Covering extends that bound everywhere. Scaling about the motion’s center forces identity. This proves the same contradiction as the geometric argument in the paper.

## 4. Short chains in separated finite groups

`LinearBound B` concerns all positive dimensions and every finite subgroup of the real orthogonal group whose only element with deviation at most 1/8 is the identity. [Radius](Delone/Radius.lean) applies it to the **image** of the actual finite patch stabilizer and proves the pullback to the centered motions. `Short G n` says that every chain of subgroups of G has at most n strict steps. [FiniteChain](Delone/FiniteChain.lean) proves `cap_finite`, identifying the prefix formulation of a cap with testing all finite descending chains including repeats.

### The one cited input

[`GreenAlternating`](Delone/Green.lean) is Proposition 4.2 of B. Green, *On the width of transitive sets: bounds on matrix coefficients of finite groups*, in the corrected version arXiv:1802.01904v3. In Lean it reads as follows. There are natural numbers c and b₀ such that for every b ≥ b₀ and every finite primitive group P of isometries of ℂᵇ whose scalar subgroup has index at least exp(b/log b), there are n with b ≤ c·n·(log b)⁴ and a normal subgroup of P isomorphic to the alternating group on n letters. `Primitive` is Green’s definition. P permutes no decomposition of ℂᵇ into a direct sum of more than one nonzero subspace, orthogonal or not. The published proof uses the classification of finite simple groups. The hypothesis is an ordinary argument of the theorems, not a Lean declaration without proof, and the audit rejects any dependence on it outside `main_results`, `order`, `criterion`, `linear_bound` and `primitive_linear`.

### Chains in symmetric groups

[`perm_linear`](Delone/Linear.lean) proves that chains in the symmetric group on n letters have at most 300n steps. The theorem of Cameron, Solomon and Turull cited in the paper gives a better constant, below 2n, and uses the classification. The elementary proof is by induction on n and has these steps.

- [Index](Delone/Index.lean) bounds a chain in G by a chain in any subgroup H and log₂ of the index of H. H need not be normal.
- An intransitive or imprimitive group is bounded through its orbits or blocks ([`class_bound`](Delone/Linear.lean), [Pairs](Delone/Pairs.lean)).
- For a primitive group that is not doubly transitive, [Split](Delone/Split.lean) follows Babai’s argument (*On the order of uniprimitive permutation groups*, 1981). Any two points are separated by at least a constant times √n points, so [a few random points](Delone/Cover.lean) form a base of size O(√n log n).
- For a doubly transitive group without the alternating group, [`moves_many`](Delone/Bochert.lean) is a bound of Bochert’s kind. Every element other than 1 moves more than n/8 points. [`not_highly`](Delone/Cycles.lean) then bounds the degree of transitivity, following an argument of Babai and Seress with primes from Bertrand’s postulate. After fixing points the group is still transitive and no longer doubly transitive, and the previous cases apply.

### Primitive quotients

[`primitive_linear`](Delone/Green.lean) is the lemma on the primitive quotient.

- [Splitting](Delone/Splitting.lean) proves that primitive groups are irreducible and that their commutative normal subgroups are scalar.
- In place of Jordan’s theorem with Collins’s bound, [`nearby_index`](Delone/Jordan.lean) uses the classical argument with short commutators and volume. The elements within a small distance of the identity generate a commutative normal subgroup, of index at most 17^(2r²) in dimension r. This is much larger than the bound (r+1)! in the paper, but only a bound whose logarithm is polynomial in r is needed.
- [Automorphisms](Delone/Automorphisms.lean) proves for n ≥ 7 that every automorphism of the alternating group is conjugation by a unique permutation. Hence P acts on n letters with the centralizer D of the alternating subgroup N as kernel, and [P : ND] ≤ 2.
- For the multiplicity, the paper restricts to disjoint three-cycles and bounds the number r of copies of the irreducible module. Lean uses commuting [involutions](Delone/Involutions.lean) instead. They cut out a nonzero subspace Y of dimension r with n·r ≤ 8b, which D preserves (`small_block`). This replaces the decomposition into copies and Schur’s lemma.
- `core_scalar` shows that a normal core of the nearly trivial elements of D on Y is scalar. [Core](Delone/Core.lean) bounds the index through the two conjugates, as in the paper. [Growth](Delone/Growth.lean) proves r² = O(b) from r = O((log b)⁴).

### From primitive actions to the full group

- [Complexify](Delone/Complexify.lean) extends real isometries to ℂᵈ with the same operator bound.
- [`primitive_blocks`](Delone/Refine.lean) takes a permuted decomposition with the largest number of summands. The paper first decomposes into irreducible modules. That step is not needed, since transitivity on the blocks is not used. Each setwise stabilizer acts primitively on its summand, by refinement of the decomposition.
- [`scalar_size`](Delone/Scalar.lean) bounds the group acting by scalars on all h blocks by 64ʰ. Equal labels in the 64 [sectors](Delone/Sectors.lean) for all blocks give an element whose eigenvalues are all near 1. The eigenspaces of an isometry are orthogonal, although the blocks need not be.
- [Blocks](Delone/Blocks.lean) combines the action on blocks, the primitive quotients and the joint kernel. [Chains](Delone/Chains.lean), [Length](Delone/Length.lean) and [Products](Delone/Products.lean) prove the extension and product bounds.

### Lower examples

- [Layers](Delone/Layers.lean) defines the layered sets of Engel in the form given by Baburin et al. (*On the origin of crystallinity*, 2018). Layers of a cubic lattice are stacked at distance 2, and after every second layer one horizontal coordinate moves by a quarter of a period. [`layered_regular`](Delone/Layers.lean) proves transitivity of the set with periodic shifts. [`layered_types`](Delone/Layers.lean) proves that the set with one shift reversed has a single type of patch at every radius below 2d. The covering radius is slightly larger than 1.
- [`layered_irregular`](Delone/Sharp.lean) proves that this second set is not regular. For d = 1 the example has one exceptional gap, as in the paper. [`lower_examples`](Delone/Sharp.lean) combines both cases with exact covering radii.
- [`lower_drops`](Delone/Strict.lean) proves for the regular layered set that the pointed symmetry groups drop at each of the first d − 2 steps. [`maxDrops`](Delone/Main.lean) is the supremum over all regular sets, and `maxDrops_lower` and `maxDrops_le` are the two bounds in the corollary. The supremum is over a set that is bounded in every dimension by the volume argument.

## 5. Reconstruction from one expanding window

- [Locate](Delone/Locate.lean) proves that the ball of radius 2(m−1)U about o meets all orbits. If an enlargement adds no orbit, chain induction already reaches every orbit. [Observation](Delone/Observation.lean) proves that `localTest` on the actual observation at 2mU+t+2U is equivalent to `Plateau` on X under the promises.
- [Stopping](Delone/Stopping.lean) proves existence and the bound for the **first** passing index. Neither B nor an orbit list enters the test. [Representatives](Delone/Representatives.lean) and [Generators](Delone/Generators.lean) derive the correctness of a selection containing o, the full local stabilizer lists and one link per distinct neighbor. [Window](Delone/Window.lean) proves that admissible selections and links exist and *every* such choice gives exactly the global group. Choice functions are queried only on finite sets.
- [Frame](Delone/Frame.lean) and [Enumeration](Delone/Enumeration.lean) justify the finite search for matches separately. The trial linear map sends the source basis to the proposed target differences, which is the basis-free form of VM⁻¹. The Gram test and patch equality accept exactly the desired functions. This is a proof of the search specification. It does not execute real arithmetic or implement the data acquisition.
- [Packing](Delone/Packing.lean) uses additive Haar measure on the normed space of real operators to bound the order by 17 raised to d². [Prescribed](Delone/Prescribed.lean) proves single-window recovery at 2mU+16(md+1)U+2U(5md²+m). It instantiates the stopping proof with a degree-specific bound. Its theorem needs only positive d and m, the covering and spacing hypotheses, U ≥ R, the promised orbit limit and the starting site.

- [Algorithm](Delone/Algorithm.lean) is the procedure as a function over an arbitrary field with a linear order. It has the form in the paper. A frame of independent differences M, all matrices V of target differences, the test of VM⁻¹ for orthogonality and for the patch image, the comparison of types and pointed groups between t and t+2U, a greedy choice of one site per type, and one match to every neighbor of a chosen site. The inverse is given by Cramer’s rule. The loop has an explicit limit of 8(md+1)+5md²+m steps, which the volume argument shows to be sufficient, so that the function is total. It returns nothing if no test succeeds, which can happen only when a promise is false.
- [`Exec.reconstruct_correct`](Delone/Correct.lean) takes an ordered field K with an order preserving embedding into ℝ, a set whose observed sites have coordinates in K and a bound U in K. The result names one site of each orbit, every returned map is a motion, and these motions generate the symmetry group. The program stops at the first successful test. The last observation is at most the prescribed radius, and at most (36+2B)mdU for every admissible B in this dimension. [`Exec.observable`](Delone/Correct.lean) shows that the required lists of sites exist, in particular for K = ℝ and every Delone set.
- [Run](Delone/Run.lean) evaluates the program over ℚ for four sets. These evaluations are tests by the compiler and enter no proof.

Literature priority and the example outside the promises remain in the written paper. The statements here make no time, bit complexity or robustness guarantee.

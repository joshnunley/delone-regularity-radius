# From the paper to the Lean statements

All names below are in `Delone`. Consult [Statements.lean](Statements.lean) and its [captured output](evidence/statements.txt) for the quantifiers. The paper’s section names locate written proofs that supply inputs. In particular, the principal linear estimate has two levels of conditional formal verification.

## 1. What the recognition theorem says

[Match](Delone/Match.lean) uses `E d = EuclideanSpace ℝ (Fin d)` and the full group `Motion d` of real affine isometry equivalences. Products act from right to left. Orientation is unrestricted. A set `X` has site type `↥X`. The assumption `Data X R` gives positive R, a site within distance R of **each ambient point**, and a positive spacing witness. The main result works with any closed covering bound. For the infimum convention, [Order](Delone/Order.lean) uses the least such bound.

`Match X Y t x y g` fixes the prescribed image of x and gives equivalence of membership for every point of the closed t-ball about x. `match_iff` proves equivalence with equality of the patch image and the target patch, together with the center equation. `stab X t x` is a subgroup of actual ambient motions. `Few X ρ m` includes finiteness of the quotient of all sites by pointed ρ-matches before a bound on its natural cardinality can be used.

The paper’s linear recognition theorem is [`radius`](Delone/Radius.lean), conditional on `LinearBound B` and B ≥ 1. Its multiplier is `K B = 34 + 2B`. For ρ ≥ KmdR and at most m types, `Conclusion` gives

- symmetry of each supplied ρ-match,
- equality of the ρ-type and global orbit relations, with a finite orbit count exactly equal to the number of ρ-types,
- determination up to a single ambient motion for any nonempty Y with `Occurs X Y ρ`.

In the last clause, every site of **Y** must have a pointed ρ-match into X. There is no common covering bound and no assumption that all types in X occur in Y. [Propagation](Delone/Propagation.lean) proves this direction for the same map along every edge.

[`criterion`](Delone/Blocks.lean) derives the recognition theorem, one-type case and regular-set drop bound with **one integer B before all dimensions, type counts and sets**, from the more detailed structural inputs below. Both this theorem and `uniform_radius` leave the spacing out of the constant. [`order`](Delone/Order.lean) additionally assumes `LowerExamples d` at each dimension to derive both bounds on the infimum. This input is the cited family of nonregular examples, normalized to radius (2d − ε)R. Existence of those examples and their attribution are in the paper’s introduction.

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

`LinearBound B` concerns all positive dimensions and every finite subgroup of the real orthogonal group whose only element with deviation at most 1/8 is the identity. [Radius](Delone/Radius.lean) applies it to the **image** of the actual finite patch stabilizer and proves the pullback to the centered motions.

[Blocks](Delone/Blocks.lean) proves `linear_bound` from **two inputs**. Neither is declared as an axiom.

1. `PermutationBound` is the 2n chain-length upper bound for the symmetric group on n positive letters used from Cameron–Solomon–Turull. [FiniteChain](Delone/FiniteChain.lean) proves `cap_finite`, identifying the prefix formulation of a cap with testing all finite descending chains including repeats.
2. `RepresentationInput` supplies a single Jordan index function j and absolute natural parameters c and T before all dimensions and groups. The account below explains how the paper’s complex representation arguments are to supply its fields. Construction of these data from those arguments is **written**.

### Supplying the representation fields

- For each finite U ≤ O(d), complexify and choose the irreducible decompositions and maximal systems of blocks in “From primitive actions to the full group.” The representation inputs are requested even before separation. `Blocks` needs positive block dimensions summing to d, the block permutation map σ, the projective groups Qᵢ and maps from ker σ to Qᵢ. Take Qᵢ to be the scalar quotient of the **setwise stabilizer image** on block i. Its primitivity is the written maximality argument. The maps out of ker σ need not be surjective.
- [Primitive](Delone/Primitive.lean) asks for each Q to be a surjective image of a finite group P with every abelian normal subgroup in the kernel (`Scalars`). Use the primitive image and its quotient by the scalar subgroup. The isotypic argument and Schur’s lemma are written. For degrees b ≤ T, supply Jordan’s abelian normal subgroup of index at most j(b). For b ≥ 2, cardinality at most exp(b/log b) is a separate branch. For larger exceptional quotients use `AlternatingCase`.
- In this last branch N is the alternating normal subgroup from Green, D its normal centralizer in P. Supply the conjugation map from Q to the symmetric group on n > 15 letters with kernel contained in the image of D, the index bound [P : ND] ≤ 2, and commutation of N and D. These use the stated automorphism result. For the restriction consisting of r copies of degree a, supply ar = b and the injection from strings of ⌊n/3⌋ ternary digits to a ternary digits. This is precisely the faithful diagonal-character step for disjoint triples. The Schur embedding and Jordan give an abelian normal subgroup in D of index at most j(r).
- The uniform condition `JordanSize` asks for j(r) ≤ (r+1)! for r ≥ 71. Take a natural c at least the reciprocal of Green’s positive constant so b ≤ c n (log b)⁴, and enlarge the absolute cutoff T as in “The primitive quotient.” The cited theorems and this choice are external inputs. The Lean proof does not use the alternative announced structure theorem discussed in the paper.
- For the joint kernel of the projective maps, `Spectrum` supplies angles in [0,2π) on all h blocks. For each quotient a⁻¹b and each real vector v, orthogonally resolve v in its complex unitary eigenspaces. Each eigenvalue is a quotient of block phases since the blocks span. Associate each eigenspace to one block carrying that ratio, aggregating squared projection lengths into nonnegative weights. These sum to ‖v‖². Multiplication by each eigenvalue minus one contributes a factor 2(1−cos θ) to the squared displacement, as required in [Sectors](Delone/Sectors.lean). Equal eigenvalues need only one assigned block. No orthogonality of the original block decomposition is assumed. Complexification, spectral resolution and the assignment of eigenvalues to blocks remain written.

### What follows in Lean

[Chains](Delone/Chains.lean), [Length](Delone/Length.lean) and [Products](Delone/Products.lean) prove the image/kernel test for strict inclusion, extension and product bounds, subgroup and isomorphism transfer and the power-of-two order bound. [Core](Delone/Core.lean) proves the centralizer bound through the normal core. The index-two premise reduces the calculation to two conjugates. The core goes **inside** the scalar kernel. Mathlib’s subgroup index inequality for an intersection gives the square of the Jordan bound.

[Growth](Delone/Growth.lean) proves the digit bound n ≤ 3a+2 and the uniform estimates, using a deliberately coarse inequality (log b)⁸ ≤ 8! b to bound r² by an absolute multiple of b. It bounds j(r) by 2 raised to a constant times r². [Primitive](Delone/Primitive.lean) combines all three cases into one projective constant C. [Sectors](Delone/Sectors.lean) constructs the half-open sector labels and uses the supplied spectral identity to prove joint injectivity and the bound 64ʰ. [Blocks](Delone/Blocks.lean) then gives B = C+8. No individual projection is assumed separated.

## 5. Reconstruction from one expanding window

- [Locate](Delone/Locate.lean) proves that the ball of radius 2(m−1)U about o meets all orbits. If an enlargement adds no orbit, chain induction already reaches every orbit. [Observation](Delone/Observation.lean) proves that `localTest` on the actual observation at 2mU+t+2U is equivalent to `Plateau` on X under the promises.
- [Stopping](Delone/Stopping.lean) proves existence and the bound for the **first** passing index. Neither B nor an orbit list enters the test. [Representatives](Delone/Representatives.lean) and [Generators](Delone/Generators.lean) derive the correctness of a selection containing o, the full local stabilizer lists and one link per distinct neighbor. [Window](Delone/Window.lean) proves that admissible selections and links exist and *every* such choice gives exactly the global group. Choice functions are queried only on finite sets.
- [Frame](Delone/Frame.lean) and [Enumeration](Delone/Enumeration.lean) justify the finite search for matches separately. The trial linear map sends the source basis to the proposed target differences, which is the basis-free form of VM⁻¹. The Gram test and patch equality accept exactly the desired functions. This is a proof of the search specification. It does not execute real arithmetic or implement the data acquisition.
- [Packing](Delone/Packing.lean) uses additive Haar measure on the normed space of real operators to bound the order by 17 raised to d². [Prescribed](Delone/Prescribed.lean) proves single-window recovery at 2mU+16(md+1)U+2U(5md²+m). It instantiates the stopping proof with a degree-specific bound. Its theorem needs only positive d and m, the covering and spacing hypotheses, U ≥ R, the promised orbit limit and the starting site.

The reduction to exact real field operations and order tests, the optional use of algebraic coordinates, literature priority and the example outside the promises remain in the written paper. No executable implementation is supplied. The statements here make no time, bit complexity or robustness guarantee.

# Abdollahi's Class-2 Theorem (2007): Non-Inner Automorphisms of Order p

Standalone Lean 4 / Mathlib formalization of `NonInnerAutomorphism.abdollahi_class_two_non_inner_order_p` from `FormalConjectures/Wikipedia/NonInnerAutomorphism.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (commit `eef6dee9d889a551dba1d506a43599ff56dd5291`).

## Statement

Every non-abelian finite $p$-group $G$ of nilpotency class $2$ ($[G, G] \le Z(G)$) admits a non-inner automorphism $\varphi \in \operatorname{Aut}(G) \setminus \operatorname{Inn}(G)$ of exact order $p$.

This resolves the class-$2$ case of the non-inner automorphism conjecture (Berkovich, Kourovka Notebook Problem 4.13, 1973), proved by A. Abdollahi in *Finite $p$-groups of class $2$ have noninner automorphisms of order $p$*, J. Algebra **312** (2007), 876–879 ([arXiv:math/0608581](https://arxiv.org/abs/math/0608581)).

## Proof Overview (`Solution.lean`)

The proof follows Abdollahi (2007) in seven self-contained sections (2,640 lines, zero `sorry`):

1. **Class-2 commutator calculus** (`comm_mul_left`, `comm_mul_right`, `mul_pow_class2`, `pow_orderOf_comm_mem_center_left/right`): bilinearity of `[x, y]` and the power identity `(x * y)^n = x^n * y^n * [y, x]^(n(n-1)/2)`.
2. **Burnside basis & $\mathbb{F}_p$-vector space counting** (`isCyclic_of_quot_pow_cyclic`, `card_monoidHom_elemAbelian`, `exists_hom_killing_one_ne_zero`): cyclic lifting across `G / G^p` and homomorphism counting between elementary abelian $p$-groups.
3. **Central automorphisms** (`centralAut`, `centralAut_pow_p`, `orderOf_eq_prime_of_nonInner`): constructing order-$p$ automorphisms `x ↦ x * f(x)` from homomorphisms `f : G →* Z(G)`.
4. **Non-cyclic center case** (`exists_nonInner_of_not_isCyclic_center`): handles both `Ω₁(Z(G)) ≰ [G, G]` (explicit central automorphism killing `[G, G]` but mapping a generator to `z ∉ [G, G]`) and `Ω₁(Z(G)) ≤ [G, G] ≤ Φ(G)` (cardinality comparison `|Hom(G/Φ, Ω₁(Z))| > |G/Φ| ≥ |Ω₁(G/Z)|`).
5. **Central product decomposition & automorphism gluing** (`central_product_decomp`, `glue_aut`, `extend_nonInner_left`): for cyclic `[G, G] = ⟨[a, b]⟩`, `G = H * K` with `H = ⟨a, b⟩` and `K = C_G(H)`, allowing non-inner automorphisms fixing `Z(H)` to extend to `G`.
6. **Normal forms & explicit automorphisms on 2-generator class-2 $p$-groups** (`exists_normal_form_H`, `normal_form_H_unique`, `mk_H_aut`, `shear_aut_of_pow_eq_one`): every element of `H = ⟨a, b⟩` uniquely writes as `a^s * b^t * z` (`0 ≤ s, t < |[a, b]|`, `z ∈ Z(H)`), enabling clean automorphism construction on generators.
7. **Three cases for cyclic $Z(G)$**:
   - `p ≠ 2` or `|[G, G]| = p^n` with `n ≥ 2` (`abdollahi_H_odd_or_ge_two`): direct construction of a non-inner order-$p$ automorphism on `H` fixing `Z(H)`, lifted to `G`.
   - `p = 2` and `|[G, G]| = 2` (`abdollahi_H_two_n_one` + strong induction `abdollahi_two_comm_two` on `|G|`): either a non-inner involution fixing `Z(G)` exists, or `|Z(G)| ≥ 4` and an involution inverting `Z(G)` exists (which is necessarily non-inner since a cyclic group of order `≥ 4` has elements of order `≥ 4`).

## Repository Structure

| File | Description |
| --- | --- |
| `Challenge.lean` | Verbatim target theorem signature (`sorry` body) |
| `Solution.lean` | Complete Lean 4 proof (0 `sorry`, standard axioms only) |
| `comparator.json` | Palomar Comparator configuration (`propext`, `Quot.sound`, `Classical.choice`) |
| `formalization.yaml` | Palomar v0.4 metadata |
| `lakefile.toml` | Standalone Lake package configuration |

## Verification

```bash
lake build Challenge Solution
lake comparator
```

Verified on Lean `v4.37.0-rc1` (`mathlib` rev `6ebcce37335bcb6bca64596e5d57bb3035648030`) with zero `sorry`, standard axioms (`[propext, Classical.choice, Quot.sound]`), and 3-kernel `lake comparator` acceptance (`Lean default`, `nanoda_bin`, `con-ron` verifying 18,940 declarations).

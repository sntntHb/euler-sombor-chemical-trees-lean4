# Maximal Euler–Sombor Index of Chemical Trees with Fixed Order and Segment Number (Lean 4)

[![Verify Lean 4](https://github.com/sntntHb/euler-sombor-chemical-trees-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/euler-sombor-chemical-trees-lean4/actions/workflows/verify.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24763717.svg)](https://doi.org/10.5281/zenodo.24763717)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24763716.svg)](https://doi.org/10.5281/zenodo.24763716)

Complete rigorous resolution and pure Lean 4 (`v4.36.0`) formalization of **Open Problem (O1)** posed by Ali, Gutman, Réti, Albalahi, and Hamza (*Discrete Mathematics Letters* **17**, 2026, p. 107; DOI: `10.47443/dml.2026.056`): maximizing the Euler–Sombor index

$$
\mathrm{EU}(T) = \sum_{uv \in E(T)} \sqrt{d_T(u)^2 + d_T(v)^2 + d_T(u)d_T(v)}
$$

over all chemical trees ($\Delta(T) \le 4$) of order $n$ with exactly $k$ segments, and characterizing all extremal graphs.

- **Full Paper (LaTeX):** [`paper/euler_sombor_chemical_trees.tex`](paper/euler_sombor_chemical_trees.tex)
- **Pure Lean 4 Formalization:** [`EulerSombor.lean`](EulerSombor.lean) (`leanprover/lean4:v4.36.0`, 8,067 lines, 1,908 verified declarations `[PASS]`, zero external imports)
- **Python Verification Suite:** [`verify_all.py`](verify_all.py) (pure Python stdlib, 5/5 suites passing)
- **Zenodo Archive:** Concept DOI [`10.5281/zenodo.24763716`](https://doi.org/10.5281/zenodo.24763716) | Version DOI (`v1.0.0`) [`10.5281/zenodo.24763717`](https://doi.org/10.5281/zenodo.24763717)

## Summary of Main Theorems

1. **Exact Feasibility & Sharp Upper Bound (`chemical_tree_segment_max`, `chemical_tree_segment_max_iff`):**
   - No tree of order $n \ge 2$ has $k = 2$ segments; feasible pairs are $(k = 1, n \ge 2)$ and $(k \ge 3, n \ge k + 1)$.
   - Across every feasible $(n, k)$, $\mathrm{EU}(T) \le \mathrm{EU}^*(n, k)$ holds in any ordered commutative ring equipped with `RadModel R` for $\{\sqrt{3}, \sqrt{7}, \sqrt{13}, \sqrt{19}, \sqrt{21}, \sqrt{37}\}$, with full necessary-and-sufficient extremal characterization:
     - Optimal branching degrees $(n_3, n_4)$ are uniquely fixed by $(k - 1) \bmod 3$.
     - For $k - 1 = 3t + 1$ ($t \ge 5$, i.e. $k \ge 20$), exact radical competition drives a structural phase transition between Skeleton A $(0, 6, t - 5)$ (unique when $n_2 \le t - 5$), Skeleton B $(1, 4, t - 4)$ (unique when $t - 4 \le n_2 \le t$), and an exact multi-skeleton tie when $n_2 \ge t + 1$.
     - Subdivisions strictly prioritize $(4,4)$-edges, then $(3,4)$-edges, then $(3,3)$-edges, with zero pendent subdivisions and all remaining degree-2 vertices placed as internal $(2,2)$-edges.
2. **Constructive Sharpness (`optEuRadVec_achievable`) & Non-Uniqueness Tie Witness (`tieWitness_k20_n27`):**
   - Every feasible $(n, k)$ is realized by an explicit `SimpleGraph n` chemical tree attaining `optEuRadVec n k`.
   - At $(k = 20, n = 27)$, explicit non-isomorphic optimal trees $G_A$ and $G_B$ attain the exact maximum with identical edge-type counts $m_{i,j}$, distinguished by a degree-2 vertex with two degree-3 neighbors in $G_B$ vs. none in $G_A$.
3. **General Chemical $k$-Cyclic Minimization LP (`six_mul_kcyclic_lp_eq`, `kcyclic_lower_bound_lp`, `kcyclic_lp_tight_m22_lt`):**
   - Proves positive reduced costs for all seven penalty edge types with degree pairs outside $\{2,3\}$ and $m_{2,2}$-monotonicity among LP-tight graphs, plus 10-vertex connected witnesses (`minTricyclic_10_props`, `subdivK4_10_props`, `theta344_10_props`).

## Literature Distinction

Sekar, Das, Balachandran, and Elumalai (*J. Comb. Optim.* 2026, `10.1007/s10878-026-01456-x`) resolved the corresponding fixed-segment chemical-tree problem for the *elliptic Sombor index* ($ESO$), leaving Open Problem (O1) for the *Euler–Sombor index* ($EU$) open.

## Verification

```bash
# Pure Lean 4 v4.36.0 (0 external imports, 1,908 declarations [PASS])
lean EulerSombor.lean

# Pure-stdlib Python verification (5/5 suites exit 0)
python3 verify_all.py
```

## License

MIT License — see [`LICENSE`](LICENSE).

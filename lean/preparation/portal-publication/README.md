# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Shortest closed geodesics on Euclidean Stiefel manifolds

## Original statement

    For every pair of integers $p\ge 2$ and $n\ge p+2$, prove or disprove that the minimum length among nonconstant closed geodesics of $\operatorname{St}(n,p)$ with the Euclidean metric is $2\pi$. In each such dimension, the claim is that every nonconstant closed geodesic has length at least $2\pi$ and that some such geodesic has length exactly $2\pi$.
    
    Zimmermann and Stoye construct a closed geodesic of length $2\pi$ on $\operatorname{St}(4,2)$ and note that it extends by adding fixed orthonormal columns and zero rows to every dimension in the stated range. They conjecture that this example is shortest.

## Source or original work

    Ralf Zimmermann and Jakob Stoye (2024). High curvature means low-rank: On the sectional curvature of Grassmann and Stiefel manifolds and the underlying matrix trace inequalities. Section Three dot Four, page twenty, final paragraph immediately before Section Four.

## Definitions and assumptions

    Write $\operatorname{St}(n,p)=\{U\in\mathbb{R}^{n\times p}:U^\top U=I_p\}$. The Euclidean metric is induced by the Frobenius inner product $\langle X,Y\rangle_{\mathrm F}=\operatorname{tr}(X^\top Y)$. Parametrize a closed geodesic as an affinely parametrized periodic curve $c:\mathbb{R}\to\operatorname{St}(n,p)$ with $c(t+1)=c(t)$ for every $t$. Its length over this period is $\int_0^1\lVert\dot c(t)\rVert_{\mathrm F}\,dt$. In the ambient matrix coordinates the geodesic equation is $\ddot c=-c(\dot c^\top\dot c)$.

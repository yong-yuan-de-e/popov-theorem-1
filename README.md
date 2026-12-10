# Perimeter bounds for circumscribed polygons with four or more sides

**Jinhan Chen · 陈锦翰**  
[ORCID 0009-0001-0724-3481](https://orcid.org/0009-0001-0724-3481)  
10 December 2026 · v1.0.0

| Manuscript | PDF | LaTeX |
| --- | --- | --- |
| English | [Read](paper/theorem-1.pdf) | [Source](paper/theorem-1.tex) |
| 中文 | [阅读](paper/theorem-1-zh.pdf) | [源码](paper/theorem-1-zh.tex) |

## Main theorem

Let $K$ be a compact planar convex set with nonempty interior and perimeter $L$. Let $E_n(K)$ be the least Euclidean Hausdorff error among convex polygons with at most $n$ sides that contain $K$. For every integer $n\ge4$, put $A_n=2n\cot(\pi/n)$ and $\Phi(t)=t/2+\sqrt{t^2/4+4/(t+2)^2}$. Then

$$
E_n(K)\le \frac{L}{\Phi(A_n)} < \frac{L\tan(\pi/n)}{2n}.
$$

In particular, $E_4(K)\le 5L/(20+\sqrt{401})$.

## Lean reproduction

[OuterPolygon.lean](OuterPolygon.lean) contains `OuterPolygon.circumscribed_polygon`, `OuterPolygon.strict_coefficient`, `OuterPolygon.quadrilateral` and `OuterPolygon.explicit_quadrilateral`. [Audit.lean](Audit.lean) checks the allowed axioms of the named results and replays the compiled project declarations. The snapshot uses Lean 4.19.0 with the mathlib commit pinned in [lake-manifest.json](lake-manifest.json).

Install [Elan](https://github.com/leanprover/elan), then run these commands from the repository root.

~~~sh
lake exe cache get
lake build
lake env lean --run Audit.lean
~~~

The Lean sources are the existing formalization. A fresh independent Lean build of this release is pending.

## Citation

Chen, Jinhan. *Perimeter bounds for circumscribed polygons with four or more sides*. Version 1.0.0, 10 December 2026. [Citation metadata](CITATION.cff).

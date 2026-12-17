# Ergodicity of the square of the unbiased triangle map

**PC-90158 · 17 December 2026**

## 1. Statement and argument

Write $\mathbb T=\mathbb R/\mathbb Z$ and equip $\mathbb T^2$ with Lebesgue probability measure $\mu$. Put $\theta=1$ on $[0,1/2)$ and $\theta=-1$ on $[1/2,1)$. All coordinates below are taken modulo one. Define
$$
 T(q,p)=(q+p+\alpha\theta(q),p+\alpha\theta(q)),
 \qquad Uf=f\circ T.
$$

**Theorem.** For every irrational $\alpha\in(0,1)$, $T^2$ is ergodic for $\mu$. In fact, the only nonzero $L^2(\mu)$ eigenfunctions of $U$ are constants, with eigenvalue $1$.

This answers the ergodicity question in Degli Esposti [1, Conjecture 2, p. 13]. The proof first shows, for **every** $\alpha$, that an eigenfunction depends only on $p$. Irrationality enters just once, in the last one-dimensional Fourier calculation.

The shear moves the momentum frequency $n$ to $n+k$ at position frequency $k$. Count crossings of an integer threshold in this move, with weight $|k|$. The resulting nonnegative quadratic form detects each nonzero position frequency for some threshold. Its value on a measurable eigenfunction could initially be infinite. We construct approximants whose energies stay bounded and whose pairings with the eigenfunction go to zero. The crucial estimate comes from subtracting the exact eigenfunction **before** estimating the two ends of an orbit average.

The triangular billiard proofs [6,7] inspired the use of Fourier tails and orbit segments avoiding singularities. For the discrete map we use a frequency crossing identity, a bounded difference operator and a single sequence of scales. We invoke no billiard theorem.

## 2. Operators and Fourier conventions

The kick $(q,p)\mapsto(q,p+\alpha\theta(q))$ followed by the shear $(q,p)\mapsto(q+p,p)$ gives $T$. Both are measurable with measurable inverses given by subtraction. Both preserve $\mu$ by integration in the translated variable. Hence $U$ is unitary and preserves essential bounds.

Use complex $L^2(\mu)$ with the real scalar product
$$
 (x,y)=\operatorname{Re}\int\overline{x}\,y\,d\mu
$$
and norm $\|\cdot\|=\|\cdot\|_2$. Let $e_{k,n}(q,p)=\exp(2\pi i(kq+np))$ for integers $k,n$ and $x_{k,n}=\int\overline{e_{k,n}}x\,d\mu$. We will use
$$
 (x,y)=\sum_{k,n}\operatorname{Re}(\overline{x_{k,n}}y_{k,n}).
 \tag{1}
$$
For clarity, the characters are orthonormal for the complex scalar product by direct integration. To see completeness, the kernels $J_r(u)=r^{-1}|\sum_{j=0}^{r-1}e^{2\pi i j u}|^2$ have integral one, are nonnegative trigonometric polynomials and have integral tending to zero outside any neighborhood of zero, by the geometric sum formula. Convolution with $J_r\otimes J_r$ therefore approximates every continuous function uniformly, by uniform continuity.

Continuous functions are dense in $L^2$ here. Indeed, a measurable set can be enclosed between a compact subset and an open superset differing by arbitrarily little measure by Lebesgue regularity. A continuous function between zero and one equal to one on the compact set and zero outside the open set is obtained by the ratio of the distance to the closed complement to the sum of the two distances, with constant choices for empty sets. Approximation of simple functions gives the density. Thus projections on growing finite Fourier boxes converge in norm by best approximation. Taking scalar products proves (1), with absolute convergence by Cauchy–Schwarz. The same reasoning in one variable gives the circle version.

Fix $|\lambda|=1$ and define
$$
 Sx(q,p)=x(q+p,p),\qquad Mx(q,p)=x(q,p-\alpha\theta(q)),
 \qquad W=\lambda M,\qquad L=S-W.
$$
Both $S$ and $W$ are unitary. Since $U=M^{-1}S$, we have
$$
 L=M(U-\lambda I),\qquad Uf=\lambda f\ \Longleftrightarrow\ Sf=Wf.
 \tag{2}
$$
We first consider a bounded solution, scaled so that $\|f\|_\infty\le1$.

Fix an integer $m$. Put $b(n)=\mathbf{1}_{\{n\ge m\}}$ and let $P$ multiply the $(k,n)$ coefficient by $b(n)$. It is an orthogonal projection. It commutes with $W$, because on each momentum character $a(q)e^{2\pi i n p}$ the action of $W$ multiplies $a(q)$ by $\lambda e^{-2\pi i n\alpha\theta(q)}$. These characters with variable $a$ span a dense subspace. Also,
$$
 Se_{k,n}=e_{k,n+k}.
 \tag{3}
$$

For $0<\varepsilon<1/8$ use two bounded operators, acting only in position,
$$
 A x(q,p)=\frac{1}{2\varepsilon}\int_{-\varepsilon}^{\varepsilon} x(q+u,p)\,du,
 \qquad R x(q,p)=\frac{x(q+\varepsilon,p)-x(q-\varepsilon,p)}{4\pi i}.
 \tag{4}
$$
We suppress their $\varepsilon$ dependence. Translation preserves the norm, so $A$ and $R$ are contractions. Their real Fourier multipliers are respectively
$$
 a_\varepsilon(k)=
 \begin{cases}
  \sin(2\pi k\varepsilon)/(2\pi k\varepsilon),&k\ne0,\\
  1,&k=0,
 \end{cases}
 \qquad
 r_\varepsilon(k)=\frac{\sin(2\pi k\varepsilon)}{2\pi}
                 =\varepsilon k a_\varepsilon(k).
 \tag{5}
$$
These follow by applying (4) to a character. Thus $A,R$ are self-adjoint, commute with each other and with $P,S$, and
$$
 Ax\longrightarrow x,\qquad Rx\longrightarrow0
 \quad\text{in }L^2\text{ for each fixed }x,\quad \varepsilon\downarrow0.
 \tag{6}
$$
Indeed this holds for finite sums and hence by the norm bounds and density. There is no uniform rate assumed for (6).

Let $D=\{0,1/2\}\subset\mathbb T$ and
$$
 B_\varepsilon=\{(q,p):\operatorname{dist}_{\mathbb T}(q,D)\le 2\varepsilon\}.
$$
Then $\mu(B_\varepsilon)\le8\varepsilon$. The following restricted commutations will suffice.

**Lemma 1.** If $g=0$ almost everywhere on $B_\varepsilon$, then
$$
 WAg=AWg,\qquad WRg=RWg.
 \tag{7}
$$

**Proof.** Write $\tau_u g(q,p)=g(q+u,p)$. For $|u|\le\varepsilon$, the two orders of applying $W$ and $\tau_u$ evaluate $g$ at position $q+u$ with momentum translates determined by $\theta(q)$ and $\theta(q+u)$. When these signs differ, the arc traversed from $q$ to $q+u$ meets $D$, so $q+u$ is within $\varepsilon$ of $D$. Both evaluations are then zero, using a representative vanishing on the entire strip. The translates preserve null sets for each fixed $u$. Integration in $u$ and the two choices $u=\pm\varepsilon$ prove (7). $\square$

## 3. A positive Fourier form

Define, for $k,n\in\mathbb Z$,
$$
 c_m(k,n)=k\big(b(n+k)-b(n)\big),\qquad
 E_m(x)=\sum_{k,n}c_m(k,n)|x_{k,n}|^2\in[0,\infty].
$$
Monotonicity of $b$ shows that $c_m$ equals $|k|$ when exactly one of $n,n+k$ is at least $m$, and zero otherwise. Write
$$
 Q_m(x,y)=\sum_{k,n}c_m(k,n)\operatorname{Re}(\overline{x_{k,n}}y_{k,n})
$$
whenever the sum is absolutely convergent.

**Lemma 2.** For all $x,g\in L^2$, $Q_m(x,Ag)$ converges absolutely and
$$
 \varepsilon Q_m(x,Ag)
   =(PSx,SRg)-(Px,Rg)
   =(PSx,SRg)-(PWx,WRg).
 \tag{8}
$$
If $g$ vanishes on $B_\varepsilon$ and $Sf=Wf$, then
$$
 \begin{split}
 \varepsilon Q_m(f,Ag)&=(RPSf,Lg),\\
 \varepsilon E_m(Ag)&=(PALg,SRg)+(PWRg,ALg).
 \end{split}
 \tag{9}
$$
In particular,
$$
 \varepsilon |Q_m(f,Ag)|\le \|RPSf\|\,\|Lg\|,
 \qquad
 0\le\varepsilon E_m(Ag)\le2\|Rg\|\,\|Lg\|.
 \tag{10}
$$

**Proof.** By (5), $\varepsilon c_m(k,n)|a_\varepsilon(k)|\le |r_\varepsilon(k)|\le1$, so absolute convergence follows from Cauchy–Schwarz. In the first scalar product of (8) reindex (1) using $(k,n)\mapsto(k,n+k)$, a bijection. Subtracting the second scalar product gives the multiplier $(b(n+k)-b(n))r_\varepsilon(k)=\varepsilon c_m(k,n)a_\varepsilon(k)$. The last equality in (8) uses $PW=WP$ and unitarity.

For $x=f$ the last expression in (8) becomes $(PSf,SRg-WRg)=(PSf,RLg)$ by (7), proving the first equality in (9). For $x=Ag$, subtract and add $(PWAg,SRg)$ to get
$$
 (P(S-W)Ag,SRg)+(PWAg,(S-W)Rg)
   =(PALg,SRg)+(PAWg,RLg).
$$
The second term on the right is $(RPAWg,Lg)=(APWRg,Lg)=(PWRg,ALg)$, using (7) specifically on $g$. This proves (9). Cauchy–Schwarz and the operator norm bounds give (10). $\square$

The difference operator in (8) stays bounded even on a discontinuous function. No differentiation of the kick or of $f$ occurs.

## 4. Approximants that avoid the cuts

**Lemma 3.** Let $Uf=\lambda f$, $|\lambda|=1$, $\|f\|_\infty\le1$. For $0<t\le1$, $0<\varepsilon\le t^2$, $\varepsilon<1/8$, there exists $g$ vanishing on $B_\varepsilon$ such that
$$
 \|g-f\|\le4t,\qquad t\|Lg\|\le8\varepsilon.
 \tag{11}
$$

**Proof.** Set $N=\lceil t^2/\varepsilon\rceil$, so $t^2\le N\varepsilon\le2t^2$. Keep the starting points
$$
 G=\{z:T^jz\notin B_\varepsilon\text{ for }0\le j<N\}.
$$
By measure preservation and the union bound, $\mu(G^c)\le8N\varepsilon\le16t^2$. Put $a=f\mathbf{1}_G$, $d=a-f$. Then $\|d\|\le4t$. Define
$$
 C_N x=\frac1N\sum_{j=0}^{N-1}\lambda^j U^{-j}x,
 \qquad g=C_N a.
$$
If $z\in B_\varepsilon$ then $T^{-j}z\notin G$ for every displayed $j$, since its $j$-th forward iterate is $z$. Hence $g=0$ on the strip. Each summand before division is an isometry, so $\|C_N\|\le1$, and $C_N f=f$ by the eigenrelation. Thus $g-f=C_Nd$ and $\|g-f\|\le4t$.

For the residual, cancellation of consecutive terms gives
$$
 (U-\lambda I)g=(U-\lambda I)C_N d
      =\frac{Ud-\lambda^N U^{1-N}d}{N}.
$$
In particular, by (2), $\|Lg\|\le2\|d\|/N\le 8t/N\le8\varepsilon/t$. Estimating the two endpoints using $d$ supplies the factor $t$ in the numerator. $\square$

**Lemma 4.** For each fixed $m$ there are $w_j\to f$ in $L^2$ with
$$
 E_m(w_j)\le80,\qquad Q_m(f,w_j)\longrightarrow0.
 \tag{12}
$$

**Proof.** For $t=1/j$, $j\ge1$, choose $0<\varepsilon=\varepsilon_j\le t^2$, $\varepsilon<1/8$, so small that
$$
 \|Rf\|\le t^2,\qquad \|RPSf\|\le t^2.
$$
This is possible by (6), since $f$ and $PSf$ are fixed. Take $g$ from Lemma 3 and set $w_j=Ag$. Then
$$
 \|w_j-f\|\le 4t+\|Af-f\|\longrightarrow0,\qquad
 \|Rg\|\le\|R(g-f)\|+\|Rf\|\le4t+t^2\le5t.
$$
Substituting in (10) gives
$$
 E_m(w_j)\le\frac{2(5t)(8\varepsilon/t)}{\varepsilon}=80,
 \qquad
 |Q_m(f,w_j)|\le\frac{t^2(8\varepsilon/t)}{\varepsilon}=8t.
$$
This proves (12). $\square$

## 5. Passage to measurable eigenfunctions

**Lemma 5.** Suppose $c_i\ge0$ on a countable index set and define $E(x)=\sum_i c_i|x_i|^2$ and $Q(x,y)=\sum_i c_i\operatorname{Re}(\overline{x_i}y_i)$. If $u_{j,i}\to x_i$ for every $i$, $E(u_j)\le C<\infty$, and the absolutely convergent pairings $Q(x,u_j)$ tend to zero, then $E(x)=0$.

**Proof.** For every finite set of indices the energy sum for $x$ is a limit of sums bounded by $C$, so $E(x)\le C$. Fix $s>0$. The sequence $x+s u_j$ converges coordinatewise to $(1+s)x$, and
$$
 E(x+s u_j)=E(x)+2s Q(x,u_j)+s^2 E(u_j)
 \le E(x)+2s Q(x,u_j)+s^2 C.
$$
Take a finite subsum on the left, let $j$ tend to infinity and then take the supremum over finite sets. This gives
$$
 (1+s)^2E(x)\le E(x)+s^2 C.
$$
Thus $2E(x)\le s C$ for every $s>0$, proving the claim. $\square$

Apply Lemma 5 to the Fourier coefficients in Lemma 4 with $c=c_m$. Norm convergence implies coordinatewise convergence by Cauchy–Schwarz, and Lemma 2 gives the required absolute convergence. Consequently $E_m(f)=0$ for each $m\in\mathbb Z$. If $k>0$, choose $m=n+k$, and if $k<0$, choose $m=n$. In both cases $c_m(k,n)=|k|>0$, so
$$
 f_{k,n}=0\qquad(k\ne0).
 \tag{13}
$$
The approximants may depend on $m$. All applications of Lemma 5 have the same limit $f$.

It follows that $f(q,p)=F(p)$ almost everywhere, since the momentum function $F(p)=\int_{\mathbb T} f(q,p)\,dq$ has precisely the remaining coefficients. This also holds for any $L^2$ eigenfunction. Indeed, unitarity forces $|\lambda|=1$ for a nonzero eigenfunction. Then $|f|\circ T=|f|$ almost everywhere and $f\mathbf{1}_{\{|f|\le r\}}$ obeys the same eigenrelation for every positive integer $r$. The truncations converge in $L^2$, so their vanishing coefficients in (13) pass to the limit.

## 6. Irrational kicks and the square

For a momentum function the eigenrelation on the two positive-length halves of the $q$ circle implies, by Fubini,
$$
 F(p+\alpha)=\lambda F(p)=F(p-\alpha)\qquad\text{for almost every }p.
 \tag{14}
$$
If its $n$-th circle coefficient is nonzero, translating in (14) gives
$$
 e^{2\pi i n\alpha}=\lambda=e^{-2\pi i n\alpha}.
$$
Thus $2n\alpha\in\mathbb Z$. For irrational $\alpha$ this forces $n=0$ and $\lambda=1$. Fourier completeness proves the eigenfunction assertion.

For any $h\in L^2$ with $U^2h=h$, the functions $h_+=(h+Uh)/2$ and $h_-=(h-Uh)/2$ satisfy $Uh_+=h_+$ and $Uh_-=-h_-$. The first is constant and the second is zero. Hence $h=h_++h_-$ is constant. Taking $h=\mathbf{1}_E$ for a measurable set with $\mu(E\triangle T^{-2}E)=0$ gives $\mu(E)=0$ or $1$. This proves the theorem. $\square$

## 7. Rational comparison and approximation

For $\alpha=a/b$ in lowest terms, $b>0$, write $d=b/\gcd(b,2)$. The fixed space of $U^2$ is exactly
$$
 \{\,H(dp\bmod 1): H\in L^2(\mathbb T)\,\}.
 \tag{15}
$$
Indeed, the same splitting and (13)–(14) leave only momentum modes with $b\mid 2n$, equivalently $d\mid n$. Conversely each such character acquires the same factor $e^{2\pi i n a/b}\in\{1,-1\}$ on both halves, so its square-step factor is one. The closed span of these characters is (15), since $p\mapsto dp$ preserves normalized length, as seen by splitting the circle into $d$ equal intervals. For $U$ itself the condition is $b\mid n$. Thus even denominators add precisely the extra odd multiples of $b/2$ in the square's fixed space.

Taking $H=\mathbf{1}_{[0,1/2)}$ in (15) gives an invariant set of measure $1/2$ at every rational kick. Hence the nonergodic parameters in $(0,1)$ are exactly the rationals. They form a dense meager set, being a countable union of singletons with empty interior. The ergodic parameters form the complementary dense $G_\delta$ and include every Liouville number in the interval.

In particular, consider any sequence of reduced rationals tending to an irrational and any corresponding sets $E_j$ invariant modulo null sets for their squared maps. The denominators tend to infinity because a bounded interval contains only finitely many reduced rationals of bounded denominator. By (15), $\mathbf{1}_{E_j}-\mu(E_j)$ eventually has zero pairing with every fixed trigonometric polynomial. Its $L^2$ norm is at most one, so density gives weak convergence to zero. If the sets converge in measure to a set $E$, the squared $L^2$ distance of the indicators is $\mu(E_j\triangle E)\to0$. The weak limit then forces $\mathbf{1}_E=\mu(E)$ almost everywhere. This rules out nontrivial limits of exact rational invariant sets, including any sequence with summable successive symmetric differences. In the summable case the union of all changes after index $r$ has measure at most the corresponding series tail, so membership stabilizes almost everywhere.

For approximate invariants the theorem excludes a nontrivial invariant limit. More precisely, if $\alpha_j\to\alpha$ and $U_j$ denotes the Koopman operator at $\alpha_j$, then $U_j x\to Ux$ in $L^2$ for continuous $x$ by uniform continuity, since both coordinates of the images differ by at most $|\alpha_j-\alpha|$ in circle distance. The claim extends to each fixed $x\in L^2$ by density and unitarity. Thus $U_j^2 x\to U^2 x$ by applying this twice and using the triangle inequality. If $x_j\to x$ in $L^2$ and $\|U_j^2x_j-x_j\|\to0$, then
$$
 \|U^2x-x\|\le \|(U^2-U_j^2)x\|+2\|x_j-x\|+\|U_j^2x_j-x_j\|\to0.
$$
For irrational $\alpha$ such a limit is constant. No assertion of compactness of approximate invariants is involved.

## References

[1] M. Degli Esposti, *Random-walk scaling without Bernoulli statistics: transport, persistence and resonances in the triangle map*, [arXiv:2610.34179v2](https://arxiv.org/abs/2610.34179v2), 29 October 2026 (Proposition 1 and Conjecture 2).

[2] M. Horvat, M. Degli Esposti, S. Isola, T. Prosen and L. Bunimovich, *On ergodic and mixing properties of the triangle map*, [arXiv:0802.4211v2](https://arxiv.org/abs/0802.4211v2), §2.4, Lemmas 4–5 and Eqs. (19)–(25).

[3] G. Casati and T. Prosen, *The triangle map: a model of quantum chaos*, [arXiv:nlin/0009030v1](https://arxiv.org/abs/nlin/0009030v1), [DOI 10.1103/PhysRevLett.85.4261](https://doi.org/10.1103/PhysRevLett.85.4261).

[4] S. M. Duarte Queirós, *The role of ergodicity and mixing in the central limit theorem for Casati-Prosen triangle map variables*, [arXiv:0802.0406v4](https://arxiv.org/abs/0802.0406v4).

[5] K. Yoshida, G. Casati, S. Watanabe and A. Shudo, *Sublinear diffusion in the generalized triangle map*, [DOI 10.1103/PhysRevE.106.014206](https://doi.org/10.1103/PhysRevE.106.014206), 2022.

[6] OpenAI, *Ergodicity of triangular billiards with an irrational angle*, 25 September 2026, [https://github.com/openai/math/tree/main/preprints/Ergodicity-of-triangular-billiards-with-an-irrational-angle-September-25-2026](https://github.com/openai/math/tree/main/preprints/Ergodicity-of-triangular-billiards-with-an-irrational-angle-September-25-2026), §§4–5.

[7] OpenAI, *Weak mixing of triangular billiards with an irrational angle*, 5 October 2026, [https://github.com/openai/math/tree/main/preprints/Weak-mixing-of-triangular-billiards-with-an-irrational-angle-October-5-2026](https://github.com/openai/math/tree/main/preprints/Weak-mixing-of-triangular-billiards-with-an-irrational-angle-October-5-2026).

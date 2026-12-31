#import "layout.typ": *
#show: layout.with("en", "Exact revival of two-state quantum walks", "Research article")
#titleblock([Exact revival of homogeneous two-state quantum walks on cycles and finite abelian groups], [Research manuscript · 1 December 2026])

*Abstract.* A discrete-time walk with two internal states on a ring can return every state exactly when its one-step operator has finite order. We determine all ring sizes and all mixing unitary coins for which this occurs. The admissible lengths are precisely $2,3,4,5,6,8,10$. On eight sites the diagonal probability must equal $1/2$, and on five or ten sites it must solve $5rho(1-rho)=1$. The diagonal phases at these three lengths form finite sets. On three and six sites a family indexed by rational angles and twelve isolated diagonal entries give the complete answer. The exclusion of all other lengths uses a bound on every conjugate of the diagonal probability and an integral product over the momentum modes. For two translations on an arbitrary finite abelian group, revival for a fixed coin reduces to the standard ring of twice the order of their difference.

= 1. The cycle problem

Let $N>=2$ and let $U$ be one time step on $CC^2 ⊗ CC^(N)$. The same coin acts at every site and time. Its two outgoing channels move one site in opposite directions, with the two labels kept even on two sites. Exact global revival means $U^T=I$ for one integer $T>0$. Thus both coin amplitudes, at every site, return for every initial state at the same time. Let $rho$ denote the squared modulus of a diagonal coin entry. The mixing range $0<rho<1$ excludes deterministic transmission and exchange.

Tregenna, Flanagan, Maile and Kendon exhibited seven lengths and asked how exhaustive their list was [1, §6, Table 1 and Eq. (34)]. Dukes derived simultaneous rational-angle conditions, obtained infinite families at four lengths, and explicitly left existence at the other lengths open [2, conclusion]. For the fixed Hadamard coin, Konno, Shimizu and Takei proved the exact list $2,4,8$ [3]. A bound uniform in the coin and the return time is required to pass from these results to a classification.

#th([Theorem 1.], [Some homogeneous mixing two-state unitary coin has exact global revival on the standard $N$-cycle if and only if
$ N in {2,3,4,5,6,8,10}. $
For a finite abelian group with two channel displacements $p,q$, such a coin exists if and only if $op("ord")(p-q)<=5$.])

The positive ring lengths were already known. We prove that the list is exhaustive, determine the full coin sets below, and identify the spatial invariant controlling the general two-translation walk.

#pagebreak()
= 2. The coins that revive

Every unitary coin has the form $g C(a,u)$, with $abs(g)=1$ and
$ C(a,u)=mat(a,u; -overline(u),overline(a)), quad rho=abs(a)^2, quad abs(u)^2=1-rho. $
Take either square root $g$ of the determinant. Unitarity gives the displayed second row after division by $g$. Write $mu_k={v in CC: v^k=1}$ and $cal(T)={2cos(2pi h):h in QQ}$. Put $phi=(1+sqrt(5))/2$ and $omega=exp(2pi i/3)$.

#th([Theorem 2.], [For $0<rho<1$, the following table gives necessary and sufficient conditions on the normalized coin $C(a,u)$. The argument of $u$ is arbitrary. The actual coin $g C(a,u)$ has exact revival precisely when the normalized condition holds and $g$ is a root of unity. For revival up to one common scalar phase, only the normalized condition is required.])

#gridtab((.88fr, 4.7fr),
  [*Length*], [*Complete condition on the diagonal entry*],
  [$2$], [$a+overline(a) in cal(T)$.],
  [$4$], [$a+overline(a) in cal(T)$ and $i(a-overline(a)) in cal(T)$.],
  [$3,6$], [The ordered traces $x_j=a omega^j+overline(a) omega^(-j)$, $j=0,1,2$, are a permutation of $(0,t,-t)$ for $t in cal(T)$, or of $plus.minus(1,phi-1,-phi)$ with one common sign.],
  [$8$], [$rho=1/2$ and $a/sqrt(rho) in mu_8$.],
  [$5,10$], [$rho=(5 plus.minus sqrt(5))/10$ and $a/sqrt(rho) in i mu_(10)$.],
)
#v(.45em)
#image("coin-loci.svg",width:100%)
#cap([*Figure 1.* Normalized diagonal entries in the complex plane. In (a), blue points sample rational angles of denominator at most 25 on three diameters. The twelve diamonds give the complete sporadic set. Panels (b) and (c) display every allowed entry. The outer circle marks $abs(a)=1$.])

At $N=3,6$, inversion gives $a=(x_0+x_1 omega^(-1)+x_2 omega^(-2))/3$. The first family has $rho=t^2/3$, so $0<t^2<3$. The twelve other points have $rho=2/3$. At $N=2$ the imaginary part of $a$ can vary continuously for an allowed real part. The finite list of lengths is compatible with infinitely many coins.

#pagebreak()
= 3. Momentum modes and their conjugates

Use incoming displacements in position space, so that the first channel at $x$ receives the first output of the coin at $x+1$, and the second receives the second output at $x-1$. Reversing both signs relabels the modes. A Fourier transform in position gives the blocks
$ B(v)=op("diag")(v,v^(-1)) C(a,u), quad v^N=1. $
Their determinants are one and their traces are $a v+overline(a)v^(-1)$. Global revival is equivalent to every block having finite order. Indeed, the transform is invertible, and the finitely many orders have a common multiple. A block of determinant one in the mixing range has trace of modulus at most $2sqrt(rho)<2$. Its characteristic roots are distinct and reciprocal. It has finite order exactly when its trace belongs to $cal(T)$.

For the scalar factor $g$, the determinant at the constant mode forces $g^(2T)=1$ whenever the full operator returns at $T$. Doubling $T$ then gives a normalized return. Conversely take a common multiple of a normalized period and the order of $g$. If a normalized walk returns up to a scalar $h$, its block determinants give $h^2=1$ and doubling the time gives exact return. These arguments also show that the choice of square root for $g$ is immaterial.

Put $z=exp(2pi i/N)$, $w=z^2$ and $m=N/gcd(N,2)$, the order of $w$. Write $b=overline(a)$ in the physical embedding and
$ t_j=a z^j+b z^(-j) quad (0<=j<m). $
In a periodic walk each $t_j$ is the sum of a root of unity and its inverse. When $m>=2$, adjoin $z$ and one such root for every $j$ to $QQ$. The resulting number field contains $a=(t_0-z t_1)/(1-z^2)$ and $b=t_0-a$. No arithmetic hypothesis on the input coin is needed.

#th([Lemma 3.], [If $m>=4$, every embedding $sigma$ of this field into $CC$ sends $a b$ to a real number $r$ with $0<=r<=6/5$. In particular $abs(sigma(a b(1-a b)))<=1/4$.])

*Proof.* The embedded traces are real and have absolute value at most two. For $1<=k<m$ expand the even moment. Summation of the powers of the primitive root $w$ gives
$ sum_(j=0)^(m-1) t_j^(2k) = m binom(2k,k)(a b)^k. $
Indeed, the exponents of $w^j$ run from $-k$ to $k$ and only zero survives. Apply this identity after embedding. The second moment gives $r>=0$. Since $t^6<=4t^4$ on $[-2,2]$, the next two moments give $20m r^3<=24m r^2$. Finally $r(1-r)$ is between $-6/25$ and $1/4$ on the resulting interval. $square$

#pagebreak()
= 4. A denominator bound independent of the period

Let $Q=a b(1-a b)$. The physical value is positive. We use the elementary norm fact that an algebraic integer whose images under every embedding have modulus strictly less than one is zero. Indeed, a nonzero algebraic integer has a nonzero rational integer as its field norm.

#th([Lemma 4.], [For each $1<=j<m$, the number $Q(1-w^j)^4$ is an algebraic integer. Consequently $m^4 Q^(m-1)$ is an algebraic integer.])

*Proof.* Let $D=1-w^j$. Roots of unity, their inverses and their pairwise traces are algebraic integers. The identities
$ a D=t_0-z^j t_j, quad b D=z^j t_j-w^j t_0 $
therefore make both $a D$ and $b D$ integral. Their product $L=a b D^2$ gives $Q D^4=L(D^2-L)$. Multiplying over $j$ proves the second assertion, since $product_(j=1)^(m-1)(1-w^j)=m$ by evaluating $(X^m-1)/(X-1)$ at one. $square$

For $m>=7$ we have $m^4<4^(m-1)$. The first inequality is $2401<4096$, and $(m+1)^4<=4m^4$ propagates it. Lemmas 3 and 4 make every conjugate of $m^4 Q^(m-1)$ strictly smaller than one in modulus. Thus $Q=0$, contradicting mixing. For $m=6$, a primitive sixth root satisfies $w(1-w)=1$. As $1-w$ is a unit among the algebraic integers, Lemma 4 already makes $Q$ integral. Lemma 3 again gives $Q=0$.

For $m=4,5$ we can retain a single power of $m$. At four, $(1-w)^4=-4$. At five, factoring the four terms of $product_(j=1)^4(1-w^j)$ gives
$ 5=(1-w)^4(1+w)(1+w+w^2)(1+w+w^2+w^3). $
In both cases $Y=m Q$ is integral. All its conjugates are real in $[-5/4,5/4]$. On that interval $abs(y(y-1)(y+1))<1$. For $abs(y)<=1$, use $abs(y)(1-y^2)<1$. For $1<=abs(y)<=5/4$, its maximum is $45/64$. Applying the norm fact to the integral cubic gives $Y in {-1,0,1}$. Physical positivity selects $Y=1$.

We have proved both the upper bound $m<=5$ and the necessary bias identities $4rho(1-rho)=1$ at $m=4$ and $5rho(1-rho)=1$ at $m=5$. Inverting $m=N/gcd(N,2)$ for $N>=2$ gives precisely the seven candidates in Theorem 1. Their realizability is proved in the next section.

#pagebreak()
= 5. Vanishing modes and periodic constructions

#th([Lemma 5.], [At $m=4$ or $5$ a mixing periodic walk has a zero trace in one of its first $m$ modes.])

*Proof.* Let $H=product_(j=0)^(m-1)t_j$, an algebraic integer. Under any embedding write $A,B,Z$ for the images of $a,b,z$. We have $abs(Z)=1$. Reality of the first two traces gives $A+B=overline(A)+overline(B)$ and $A Z+B Z^(-1)=overline(A)Z^(-1)+overline(B)Z$. Since $Z^2!=1$, these two identities give $B=overline(A)$. Factoring the polynomial with roots the powers of $Z^2$ now gives
$ abs(sigma(H))=abs(product_(j=0)^(m-1)(B+A Z^(2j)))=abs(B^m-(-A)^m)<=2abs(A)^m. $
At $m=4$, $abs(A)^2=1/2$. At $m=5$, $5abs(A)^2(1-abs(A)^2)=1$ implies $abs(A)^2<3/4$. The respective bounds are $1/2$ and $2(3/4)^(5/2)<1$. Hence $H=0$. $square$

Write $d^N=1$ for a zero mode. Then $a d$ is purely imaginary and $a/sqrt(rho) in {i,-i} mu_N$. This gives $mu_8$ at eight sites and $i mu_(10)$ at five or ten sites. Conversely, each of these phases has such a $d$. The complete set of squared traces is obtained from the vertical representative $a=i sqrt(rho)$ by permuting modes, since
$ (a v+overline(a)v^(-1))^2=rho (2-((v/d)^2+(v/d)^(-2))). $
Changing the sign of a torsion trace preserves membership in $cal(T)$.

For the vertical representative put $X=2-(w+w^(-1))$ with $w=v^2$. For $w^3=1$ its values are $0,3$, for $w^4=1$ they are $0,2,4$, and for $w^5=1$ the nonzero values satisfy $X^2-5X+5=0$. These follow by factoring $w^k-1$. Squared traces equal $rho X$.

#gridtab((.75fr,1.25fr,2.0fr,1.3fr),
  [*$N$*], [*$rho$*], [*Squared traces*], [*Return time*],
  [$6$], [$1/3$], [$0,1$], [$12$],
  [$8$], [$1/2$], [$0,1,2$], [$24$],
  [$10$], [$5rho(1-rho)=1$], [$0,1,5rho-1$], [$60$],
)
For determinant one and trace $t$, define $S_0=0$, $S_1=1$, $S_(k+2)=t S_(k+1)-S_k$. Cayley–Hamilton gives $B^k=S_k B-S_(k-1)I$ for $k>=1$. If $S_k=0$, the scalar matrix $B^k$ has determinant one, hence $B^(2k)=I$. At $t^2=0,1,2$ use $k=2,3,4$ respectively. At $t^2=5rho-1$ use $k=5$, since $S_5=t^4-3t^2+1=0$. Divisors of the displayed lengths inherit a common return time. This completes Theorem 1 on cycles and the last two rows of Theorem 2.

#pagebreak()
= 6. Three real traces from roots of unity

A triple of torsion traces with zero sum is a vanishing sum of six roots of unity, a setting of classical trigonometric Diophantine equations [4]. The following direct argument keeps the physical bias visible and avoids classifying arbitrary short sums. In this section all formulas are invariant under passage to any embedding of the common cyclotomic field.

#th([Lemma 6.], [Let $x,y,z in cal(T)$ with $x+y+z=0$, and put $s=x^2+x y+y^2$, $V=x y z$. Then $V=0$, or $s=3$, or $s=2$ with $V=plus.minus 1$.])

*Proof.* Set $D=3-s$ and $F=V D$. These are real algebraic integers in every embedding. Each trace belongs to $[-2,2]$. Expanding the two nonnegative products $(2 plus.minus x)(2 plus.minus y)(2 plus.minus z)$ gives $abs(V)<=2(D+1)$. The cubic with roots $x,y,z$ is $X^3-s X-V$. Its discriminant is the square of the product of the three root differences, so $27V^2<=4s^3$. Also $s=(x^2+y^2+z^2)/2>=0$.

The following bounds show that $abs(F)<=5/4$ and that $abs(F)=1$ is possible only for $0<D<2$. They apply separately to each embedding.

#gridtab((1.27fr,2.0fr,1.35fr),
  [*Range*],[*Estimate used*],[*Consequence*],
  [$D<=0$], [$abs(F)<=-2D(D+1)$], [$abs(F)<=1/2$],
  [$0<D<=1/2$], [$s<=3$, $abs(V)<=2$], [$abs(F)<=1$],
  [$1/2<D<=1$], [$D s<=2$, $s<=5/2$], [$27F^2<=40$],
  [$1<D<2$], [$D s<=9/4$, $s<=2$], [$27F^2<=81/2$],
  [$2<=D$], [$D s<=2$, $s<=1$], [$27F^2<=16$],
)
Here $D s=D(3-D)$ and $27F^2<=4(D s)^2 s$. Thus each intermediate estimate is an elementary inequality on the stated interval.

The integral cubic $F(F-1)(F+1)$ has all conjugates strictly inside the unit disk by the bound in §4. It vanishes. If $F=0$ we obtain $V=0$ or $s=3$. Otherwise $F=plus.minus 1$ and every embedding satisfies $0<D<2$. All conjugates of the algebraic integer $D-1$ then have modulus less than one. Applying the norm argument a second time yields $D=1$, whence $s=2$ and $V=plus.minus 1$. $square$

The two norm arguments serve different purposes. The first discretizes the product of a cubic invariant and the bias deficit. The second fixes the deficit once that product is nonzero. The discriminant inequality alone leaves a continuum of possible triples.

#pagebreak()
= 7. Resolving the short rings

On three sites the sums of $omega^j$ and $omega^(-j)$ vanish. Thus the three real traces $x,y,z$ have zero sum. The second moment gives $x^2+y^2+z^2=6rho$, or $s=3rho$. The inverse Fourier formula in §2 recovers the diagonal entry uniquely from the ordered triple. Conversely any real zero-sum triple reconstructs these modes, with $rho=s/3$.

Lemma 6 discards $s=3$ in the mixing range. When $V=0$ the traces are $(0,t,-t)$ in some order. They are torsion exactly when $t in cal(T)$, and mixing amounts to $0<t^2<3$. When $s=2$ and $V=-1$, the cubic factors as
$ X^3-2X+1=(X-1)(X^2+X-1). $
Its roots are $1,phi-1,-phi$. For $V=1$ all three signs reverse. Each is a torsion trace, since $1=2cos(pi/3)$, $phi-1=2cos(2pi/5)$ and $-phi=2cos(4pi/5)$. Both unordered triples have three distinct entries and are disjoint. Their permutations give twelve diagonal entries of squared modulus $2/3$. For example, $a=1/2-i sqrt(15)/6$ and $u=1/sqrt(3)$ give the ordered triple $(1,phi-1,-phi)$.

For every odd $N$ the $2N$-th roots are the disjoint union of the $N$-th roots and their negatives. Since $B(-v)=-B(v)$, a period on $N$ sites gives a period, after doubling if necessary, on $2N$ sites. Restriction to the original modes proves the converse. This accounts for the identical coin sets at three and six, and at five and ten. For $N=2$ the two traces are $plus.minus(a+overline(a))$. For $N=4$ the two further traces are $plus.minus i(a-overline(a))$. The trace criterion in §3 proves the first two rows of Theorem 2 and completes its proof.

== Choice of the laboratory phase

The convention in [1,2] fixes the upper-left entry of the physical coin to $sqrt(rho)>0$. To use the table in that convention, set $g=overline(a)/abs(a)$ and apply the torsion test on $g$ for an exact return. All seven ring lengths survive this restriction. The vertical representatives in §5 have $g=-i$, and multiplication by a root of unity preserves the existence of a return. A phase chosen differently can alter the smallest return time. The distinction matters in comparisons of period tables even when the cycle lengths agree.

The same phase test holds on every finite abelian position group. Spatially constant states evolve by the physical coin $g C(a,u)$ itself, so a return at $T$ forces $g^(2T)=1$ by its determinant.

For the sporadic three-site example the normalized block orders are six at trace one and five at the two other modes. Their least common multiple is 30. On six sites the three additional negatives still have orders dividing 30. Thus this normalized coin has first return 30 on both rings.

Two related forms of revival involve other choices of dynamics. Kubota, Sekido and Yata proved periodicity criteria for mixed cycles with a graph-determined reflection coin and a phase on arcs [5]. Huo and collaborators demonstrated full-state revival in a photonic walk by intervening twice on the coin [6]. In Theorems 1 and 2 the control parameters are the entries of a single, freely chosen unitary repeated at every step.

#pagebreak()
= 8. Two translations on a finite abelian group

Let $G$ be a finite abelian group in additive notation. Let $tau_q$ act by $(tau_q f)(x)=f(x+q)$, on both channels. A step with incoming offsets $p,q$ is $U_(p,q)=op("diag")(tau_p,tau_q)C(a,u)$.

#th([Theorem 7.], [For a fixed normalized coin and $m=op("ord")(p-q)$, $U_(p,q)$ has finite order if and only if the standard walk with the same coin has finite order on $2m$ sites. In particular, the complete lists of §2 transfer to $G$ by substituting $N=2m$.])

*Proof.* Write $d=p-q$. The operator $U_(p,q)$ factors as the common translation $tau_q$ times $U_(d,0)$. The factors commute and $tau_q$ has finite order. If either walk has finite order, raising to a common multiple with the translation order proves the same for the other walk. Each coset of the cyclic subgroup generated by $d$ is invariant under $U_(d,0)$. Choose one origin per coset. Translation by $d$ becomes the same length-$m$ cyclic shift on each coset, so the full operator has finite order exactly when one such copy does.

The Fourier blocks on a copy are $op("diag")(w,1)C(a,u)$, $w^m=1$. As $v$ ranges over $mu_(2m)$, $v^2$ ranges over $mu_m$, and
$ op("diag")(v^2,1) C(a,u) = v B(v). $
All scalar factors $v$ have orders dividing $2m$. Taking one further multiple by $2m$ in either direction proves the equivalence. By Theorem 1, the even length $2m$ admits a mixing periodic coin exactly when $1<=m<=5$. $square$


For cyclic $G=ZZ slash N ZZ$, the invariant is $N/gcd(N,p-q)$ with integer representatives. For $G=ZZ slash 5ZZ times ZZ slash 7ZZ$, take $p=(1,1)$ and $q=(0,1)$. Their difference has order five. A lower golden bias and a vertical diagonal entry give first return 420, as checked independently in position space in the companion manuscript. Common translation explains why the reduction preserves existence while the two first-return times can differ.

== Proof and computation materials

The Lean development checks the cycle and coin classifications, the Fourier equivalence to position evolution, and the group reduction. A separate rational-arithmetic program iterates position states and gives first returns for twelve explicit instances. The companion derivation records the coordinate choices, exact period checks and theorem identifiers.

== References
#refs()

#import "layout.typ": *
#show: layout.with("en", "Exact revival · derivations and verification", "Companion manuscript")
#titleblock([Derivations and exact position-space checks], [Companion to “Exact revival of homogeneous two-state quantum walks on cycles and finite abelian groups”])

= A. Recovering a coin and its absolute phase

For the three-site walk put $omega=exp(2pi i/3)$. The trace coordinates of a diagonal entry $a$ satisfy $x_0=2op("Re")(a)$ and $x_1=-op("Re")(a)-sqrt(3)op("Im")(a)$. With $(x_0,x_1,x_2)=(1,phi-1,-phi)$, elimination gives $a=1/2-i sqrt(15)/6$. Its squared modulus is $2/3$. The three eigenvalue pairs are obtained from the traces $2cos(pi/3)$, $2cos(2pi/5)$ and $2cos(4pi/5)$. The normalized walk has first return $op("lcm")(6,5)=30$. Every cyclic permutation of the trace coordinates rotates $a$ by a third root of unity. Interchanging the last two coordinates conjugates $a$, and changing all three signs replaces $a$ by $-a$. This accounts for all twelve sporadic entries.

There is a measurable distinction between permitting any unitary coin and fixing its upper-left entry to be real and positive. In the latter convention the scalar needed for this example is $g=overline(a)/abs(a)$. If $g$ were a root of unity, $g^2+g^(-2)$ would be an algebraic integer. Yet
$ g^2+g^(-2)=4 (op("Re")(a))^2/abs(a)^2-2=-1/2. $
A rational algebraic integer is integral in $ZZ$. All rotations, conjugations and sign changes described above preserve the property of having root-of-unity phase. Thus none of these twelve sporadic normalized entries gives an exact return in the positive-entry convention. They do give a common projective return in it. All seven cycle lengths still have exact examples in that convention.

The ordinary Hadamard coin illustrates the same period convention with a torsion scalar. Choose $g=-i$ and $a=u=i/sqrt(2)$. This gives the usual real Hadamard matrix. Its normalized vertical coin has period four on two sites, whereas the physical coin and the two-site translation both square to one. In the three-site trace table one mode vanishes and either nonzero trace has square $3/2$, a rational noninteger. The three- and six-site tests therefore fail. Its bias also fails the five- and ten-site test. This recovers the fixed-coin lengths $2,4,8$ obtained in [3] of the main article.

= B. The two golden biases

For $w^5=1$, $w!=1$, set $h=w+w^(-1)$. Dividing $1+w+w^2+w^3+w^4=0$ by $w^2$ gives $h^2+h-1=0$. Thus the two nonzero chord values $X=2-h$ have sum five and product five. For $5rho(1-rho)=1$ the two squared trace values $rho X$ have sum $5rho$ and product $5rho^2=5rho-1$. Their monic quadratic is $(s-1)(s-(5rho-1))$. The second root satisfies $s^2-3s+1=0$. This gives the same set of possible block orders for the two choices of bias.

#pagebreak()
= C. A 35-site walk with first return 420

On $G=ZZ slash 5ZZ times ZZ slash 7ZZ$ take $p=(1,1)$ and $q=(0,1)$, with $a=i sqrt(rho)$, $u=sqrt(1-rho)$ and $rho=(5-sqrt(5))/10$. One step is a product of the shift in the second spatial coordinate and a walk $R$ on the first, whose channel offsets are $1$ and $0$. A state supported in one horizontal layer moves to a distinct layer until the time is a multiple of seven. At such times a full return is equivalent to $R^T=I$.

The blocks of $R$ are $v B(v)$ with $v^(10)=1$. Thus $R^60=I$. The constant-mode block has trace zero and order four. Among the other modes, a normalized trace of square one gives an eigenvalue ratio of order three, while a trace of square $s$ with $s^2-3s+1=0$ gives a ratio of order five. For the latter, the ratio $l$ satisfies $l+l^(-1)=s-2$ and hence $l^4+l^3+l^2+l+1=0$. Both ratios are unchanged by multiplication by $v$. Every period of $R$ is consequently divisible by $4,3,5$, so its order is 60. The whole walk has order $op("lcm")(7,60)=420$.

= D. Arithmetic of the independent check

The file #raw("verify.py") applies the two position updates directly at each site. Translation invariance reduces all basis vectors to the two channel vectors supported at the origin and their translates. It checks the first return by comparing both columns with their initial values at every positive time up to the reported one.

For the imaginary diagonal, coefficients are represented in the basis $1,sqrt(5),X,X sqrt(5),Y,Y sqrt(5),X Y,X Y sqrt(5)$ with $X^2=-rho$ and $Y^2=1-rho$. For the sporadic coin use $X^2=-15$, $Y^2=1/3$. All coordinates are rational. In each case $Y^2$ is nonsquare in $QQ(sqrt(5))$. For rational $Y^2$ it is neither a rational square nor five times one. For a golden bias its norm is $1/5$, which is not a rational square. Adjoining the real $Y$ gives a real field, in which the negative $X^2$ has no square root. Thus these coordinates detect equality in the physical embedding as well as in the quotient algebra.

#gridtab((1.6fr,2.9fr,1.3fr), [*Cases*],[*Diagonal choice*],[*First return*],
 [$2,4,8$],[$a=i/sqrt(2)$],[$4,8,24$],
 [$3,6$],[$a=i/sqrt(3)$],[$12,12$],
 [$5,10$],[$a=i sqrt(rho)$, each golden bias],[$60$ each],
 [$3,6$],[$a=1/2-i sqrt(15)/6$],[$30,30$],
 [group of §C],[lower golden bias],[$420$],
)

The general claims are checked in Lean by #raw("cycle_length_iff"), #raw("three_iff"), #raw("high_phase_iff"), #raw("position_cycle_iff") and #raw("abelian_reduction"), all in the #raw("Revival") namespace. The package README locates the remaining statements and the source of the arithmetic estimates.

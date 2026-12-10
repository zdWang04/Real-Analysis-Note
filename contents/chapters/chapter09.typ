#import "@preview/theorion:0.6.0": *
#import cosmos.fancy: *

= 实数上的连续函数

== 实数轴上的子集

#definition[区间][
    $a, b in RR^*$，定义闭区间$[a, b]$为
    $
        [a, b] := {x in RR^*: a<= x <= b}
    $

    定义半开区间为
    $
        (a, b] := {x in RR^*: a < x <= b}\
        [a, b) := {x in RR^*: a <= x < b}\
    $

    定义开区间为
    $
        (a, b) := {x in RR^*: a < x < b}
    $

    此外，称$a$为这些区间的左端点，$b$为这些区间的右端点
]

#definition[$epsilon$-黏附点][
    $X subset.eq RR, epsilon in RR^+, x in RR$，称$x$是$epsilon$-黏附于集合$X$的，当且仅当$exists y in X$，满足$abs(x - y) <= epsilon$
]

#definition[黏附点][
    $X subset.eq RR, x in RR$，称$x$是$X$的黏附点，当且仅当
    $
        forall epsilon in RR^+, exists y in X, abs(x - y) <= epsilon
    $
]

#tip-block[
    再一次的，$epsilon$-黏附点这个非正式的概念只会在早期学习中使用，当有了足够好的工具后，这个概念会被舍弃
]

#definition[闭包(Closure)][
    $X subset.eq RR$，$X$的闭包定义为集合
    $
        overline(X) := {x in RR: forall epsilon in RR^+, exists y in X, abs(x - y) <= epsilon}
    $也就是所有$X$的黏附点组成的集合
]

#lemma[闭包的基本性质][
    $X, Y subset.eq RR$，有如下成立
    + $X subset.eq overline(X)$
    + $overline(X union Y) = overline(X) union overline(Y)$
    + $overline(X inter Y) subset.eq overline(X) inter overline(Y)$
    + $X subset.eq Y => overline(X) subset.eq overline(Y)$
]<lemma:closure-basic-property>
#proof[
    + 任选$x in X$，存在元素$x in X$，使得$abs(x - x) = 0$，小于任意正实数，所以$x in overline(X)$，于是$X subset.eq overline(X)$
    + 任选$x in overline(X union Y)$，就有
        $
            forall epsilon in RR^+, exists y in X union Y, abs(x - y) <= epsilon
        $如果$y in Y$，那么就有
        $
            abs(x - y) <= epsilon
        $这说明$x in overline(Y)$，同理如果$y in X$就有$x in overline(X)$，所以$x in overline(X) union overline(Y)$，所以$overline(X union Y) subset.eq overline(X) union overline(Y)$

        任选$x in overline(X) union overline(Y)$，如果$x in overline(X)$，那么
        $
            forall epsilon in RR^+, exists y in X, abs(x - y) <= epsilon
        $由于$y in X => y in X union Y$，这说明$x in overline(X union Y)$，同理如果$x in overline(Y)$也有$x in overline(X union Y)$，所以$overline(X) union overline(Y) subset.eq overline(X union Y)$.
        综上就有$overline(X union Y) = overline(X) union overline(Y)$
    + 任选$x in overline(X inter Y)$，就有
        $
            forall epsilon in RR^+, exists y in X inter Y, abs(x - y) <= epsilon
        $由于$y in X and y in Y$，那么就有
        $
            forall epsilon in RR^+, exists y in X, abs(x - y) <= epsilon=> x in overline(X) \
            forall epsilon in RR^+, exists y in Y, abs(x - y) <= epsilon=> x in overline(Y)
        $所以$x in overline(X) inter overline(Y)$，所以$overline(X inter Y)subset.eq overline(X) inter overline(Y)$

    + 任取$x in overline(X)$，就有
        $
            forall epsilon in RR^+, exists y in X, abs(x - y) <= epsilon
        $由于$X subset.eq Y$，那么$forall x in X, x in Y$，所以就有
        $
            forall epsilon in RR^+, exists y in Y, abs(x - y) <= epsilon
        $所以$x in overline(Y)$，综上就有$overline(X) subset.eq overline(Y)$
]

#lemma[区间的闭包][
    + $a, b in RR, a < b$，$I$是区间$(a,b),[a,b],(a,b],[a,b)$之一，那么$I$的闭包是$[a,b]$
    + $(a, oo), [a, oo)$的闭包是$[a, oo)$
    + $(-oo, a), (-oo, a]$的闭包是$(-oo, a]$
    + $(-oo, oo)$的闭包是$(-oo, oo)$
]
#proof[
    只证明$overline((a, b)) = [a, b]$

    任选$x in [a, b]$，如果$x in (a, b)$，那么显然$x in overline((a, b))$；如果$x = a$，对于任意的$epsilon in RR^+$，取$y = min(a + epsilon/2, (b+a)/2) in (a, b)$，如果$y = a + epsilon/2$，那么就有
    $
        abs(a - y) = abs(epsilon/2) <= epsilon
    $如果$(a+b)/2 < a + epsilon/2 => 0 <b -a < epsilon$就有
    $
        abs(a - y) = abs((a-b)/2) < epsilon/2 <= epsilon
    $所以${a} in overline((a, b))$，同理${b} in overline((a, b))$，所以$[a, b] subset.eq overline((a, b))$

    假设存在$overline((a, b))$的元素不在$[a, b]$中.
    $x > b$时，$forall y in (a, b), x > b > y$，那么$abs(x - y) > 0 => exists epsilon in RR^+, abs(x - y) >= epsilon > 0$，所以这种情况下$x in.not overline((a, b))$，矛盾.
    $x < a$时同理得到矛盾，所以任意$overline((a, b))$中元素一定在$[a,b]$中

    综上$overline((a, b)) = [a, b]$
]


#lemma[常用集合的闭包][
    + $overline(NN) = NN$
    + $overline(ZZ) = ZZ$
    + $overline(QQ) = RR$
    + $overline(RR) = RR$
    + $overline(emptyset) = emptyset$
]<lemma:common-set-closure>
#proof[
    + 由@lemma:closure-basic-property 可知，$NN subset.eq overline(NN)$.
        任取$x in overline(NN)$，如果$x< 0$，那么$forall y in NN, y > x => abs(y - x) > 0 => exists epsilon in RR^+, abs(y - x) >= epsilon > 0$，所以这样的$x$不在$overline(NN)$中.
        如果$x > 0 and x in.not NN$，那么$exists n in NN$使得
        $
            n < x < n+ 1
        $取$y in NN$，如果$y <= n$，那么
        $
            abs(x - y) > 0 => exists epsilon in RR^+, abs(x - y) >= epsilon > 0
        $如果$y > n => y >= n+1$，那么
        $
            abs(y - x) > 0 => exists epsilon in RR^+, abs(y - x) >= epsilon > 0
        $所以这种情况下$x$都不是$NN$的闭包中的元素，综上$overline(NN)$的元素都在自然数中，所以$overline(NN) = NN$

    + 定义集合$-NN := {-i: i in NN}$，易知$overline(-NN) = -NN$，由于$ZZ = -NN union NN$，那么
        $
            overline(ZZ) = overline(-NN union NN) = overline(-NN) union overline(NN) = -NN union NN = ZZ
        $
    + $forall x in RR, forall epsilon in RR^+$，由有理数的稠密性，就存在$q in QQ$，满足
        $
            abs(x - q) <= epsilon
        $这说明$x in overline(QQ)$，于是$RR subset.eq overline(QQ)$，由$overline(QQ)$的定义，自然有$overline(QQ) subset.eq RR$，综上说明$overline(QQ) = RR$

    + 易有$RR subset.eq overline(RR)$，结合$overline(RR)$的定义，就有$overline(RR) subset.eq RR$，于是$overline(RR) = RR$

    + 根据定义
        $
            overline(emptyset) = {x in RR: forall epsilon in RR^+, exists y in emptyset, abs(x - y) <= epsilon}
        $由于$exists y in emptyset$总为假，所以对于任意$x$，上述条件恒为假，于是
        $
            overline(emptyset) = emptyset
        $
]

#lemma[$X subset.eq RR, x in RR, x in overline(X) <=> exists (a_n)_(n=1)^oo subset.eq X , lim_(n->oo)a_n = x$]<lemma:lim-lang-for-closure>
#proof[
    1. $=>$\
        如果$x in overline(X)$，那么
        $
            forall epsilon in RR^+, exists y in X, abs(x - y) <= epsilon
        $对任意$n in NN^+$，定义集合
        $
            A_n := {y in X: abs(x - y) <= 1/n}
        $易知任意$A_n$非空，所以定义序列$(a_n)_(n=1)^oo$，由选择公理易知$forall a_n in X, abs(x - a_n) <= 1/n$

        任取$epsilon in RR^+$，存在$N >= ceil(1/epsilon)$，对于任意$n >= N$，就有
        $
            abs(x - a_n) <= 1/n <= 1/N <= epsilon
        $于是$(a_n)_(n=1)^oo$收敛到$x$

    2. $arrow.double.l$\
        如果存在这样的序列，那么说明
        $
            forall epsilon in RR^+, exists N >= 1, forall n >= N, abs(x - a_n) <= epsilon
        $这意味这对于任意$epsilon$，总能找到$a_n in X$，使得$abs(x - a_n) <= epsilon$成立，这正是$x in overline(X)$的定义
]

#definition[闭的(Closed)][
    $E subset.eq RR$，称$E$是闭的，当且仅当$E = overline(E)$
]

#corollary[使用序列定义闭的][
    $X subset.eq RR$，如果$X$是闭的，那么有收敛序列$(a_n)_(n=0)^oo subset.eq X$满足$lim_(n->oo)a_n in X$；

    同理，如果任意一个由$X$中元素组成的收敛序列，都收敛到$X$中，则$X$必然是闭的
]<corollary:lim-lang-for-closed>

#definition[极限点(Limit points)][
    + $X subset.eq RR$，称$x$是$X$的一个极限点/聚点，当且仅当$x in overline(X without {x})$

    + 称$x$是孤立点，当且仅当$x in X, exists epsilon in RR^+, forall y in X without{x}, abs(x - y) > epsilon$

]

#lemma[
    $a, b in RR, a < b$，$I$是区间$(a,b),[a,b],(a,b],[a,b), (a, oo),[a, +oo), (-oo, a), (-oo, a]$之一，那么任意$I$中元素都是$I$的极限点
]
#proof[
    只证明$I = [a, b]$的情况，任选$x in I$
    + 当$x = a$时，定义序列$(x + 1/n)_(n=N)^oo$，易知当$N>= 1/(b-a)$时
        $
            forall n >= N, a < x+1/n <= b =>forall n>= N, (x + 1/n) in I without {a}
        $且该序列收敛到$x$，那么由@lemma:lim-lang-for-closure 可知$x in overline(I without {a})$，所以$x = a$是$I$的一个极限点
    + 当$x = b$时，考虑序列$(x - 1/n)_(n=1)^oo$，同理$x = b$也是$I$的极限点
    + 当$a < x < b$时，可以同样使用序列$(a+1/n)_(n=N)^oo$，但是要调整$N$
]


#definition[有界集][
    $X subset.eq RR$被称作是有界集，当且仅当$exists M in RR^+, X subset.eq [-M, M]$；如果不存在这样的$M$，则称为无界集
]

#theorem[直线上的 Heine–Borel 定理][
    $X subset.eq RR$，下列两个命题是等价的
    + $X$是闭的、有界的
    + 给定实数序列$(a_n)_(n=0)^oo subset.eq X$，存在原序列的子序列$(a_(n_j))_(j=0)^oo$收敛到$L, L in X$
]<theorem:heine-borel-on-RR-line>

#problem[证明@lemma:closure-basic-property][见前]
#problem[证明@lemma:common-set-closure][见前]
#problem[试举一例：$X, Y subset.eq RR, overline(X inter Y) != overline(X) inter overline(Y)$]
#solution[
    取$X = [0, 1], Y =(1, 2]$就有
    $
                  overline(X inter Y) & = overline(emptyset) = emptyset \
        overline(X) inter overline(Y) & = [0, 1] inter [1, 2] = {1}
    $

]

#problem[证明@lemma:lim-lang-for-closure][见前]

#problem[$X subset.eq RR$，证明$overline(X)$是闭的.
    进一步的，证明任意包含$X$的闭集$Y$也包含$overline(X)$]
#proof[
    + 任选$x in overline(overline(X))$，那么就有
        $
            forall epsilon in RR^+, exists y in overline(X), abs(x - y) <= epsilon
        $由于$y in overline(X)$，那么就有
        $
            forall delta in RR^+, exists z in X, abs(y - z) <= delta
        $综上就有
        $
            abs(x - z) <= abs(x - y) + abs(y - z) <= epsilon + delta
        $由于$epsilon, delta$是任取的，这说明$x in overline(X)$，于是就有$overline(overline(X)) subset.eq overline(X)$，再由@lemma:closure-basic-property 易有$overline(X) subset.eq overline(overline(X))$，于是$overline(X) = overline(overline(X))$，也即$overline(X)$是闭的

    + 任选$x in overline(X)$，就有
        $
            forall epsilon in RR^+, exists y in X, abs(x - y) <= epsilon
        $由于$X subset.eq Y$，那么$y in Y$，这说明$x in overline(Y)$，所以$overline(X) subset.eq overline(Y)$，由于$Y$是闭的，那么$overline(Y) = Y$，所以$overline(X) subset.eq Y$
]

#problem[$X subset.eq RR$，集合$Y$满足$X subset.eq Y subset.eq overline(X)$，证明$overline(Y) = overline(X)$]
#proof[
    + 任选$x in overline(X)$，那么有
        $
            forall epsilon in RR^+, exists y in X, abs(x - y) <= epsilon
        $由于$X subset.eq Y$，那么$y in Y$，这说明$x in overline(Y)$，于是$overline(X) subset.eq overline(Y)$
    + 任选$x in overline(Y)$，就有
        $
            forall epsilon in RR^+, exists y in Y, abs(x - y) <= epsilon
        $由于$Y subset.eq overline(X)$，那么$y in overline(X)$，这说明$x in overline(overline(X)) = overline(X)$，于是$overline(Y) subset.eq overline(X)$
    + 综上$overline(Y) = overline(X)$
]

#problem[$n, i in ZZ^+, 1<=i<=n, X_i$是$RR$上的闭集，证明$union.big_(i=1)^n X_i$也是闭的]
#proof[
    由@lemma:closure-basic-property ，有限并的闭包是闭包的有限并，于是
    $
        overline(union.big_(i=1)^n X_i) = union.big_(i=1)^n overline(X_i)
    $由于$X_i$都是闭的，那么
    $
        union.big_(i=1)^n overline(X_i) = union.big_(i=1)^n X_i
    $综上有
    $
        overline(union.big_(i=1)^n X_i) = union.big_(i=1)^n X_i
    $所以闭集的有限并也是闭集
]

#problem[$I$非空(可能无限)，$forall alpha in I, X_alpha subset.eq RR$且是闭集，证明$inter.big_(alpha in I) X_alpha$也是闭集]
#proof[

    由于
    $
        forall alpha in I, inter.big_(alpha in I)X_alpha subset.eq X_alpha
    $所以由@lemma:closure-basic-property 就有
    $
        forall alpha in I, overline(inter.big_(alpha in I)X_alpha) subset.eq overline(X_alpha) => overline(inter.big_(alpha in I)X_alpha) subset.eq inter.big_(alpha in I) overline(X_alpha)
    $由于$X_alpha$均为闭集，那么
    $
        overline(inter.big_(alpha in I)X_alpha) subset.eq inter.big_(alpha in I) X_alpha
    $再由@lemma:closure-basic-property 有
    $
        inter.big_(alpha in I) X_alpha subset.eq overline(inter.big_(alpha in I) X_alpha)
    $

    综上，闭集的任意交也是闭集
]

#problem[$X subset.eq RR$，$overline(X)$中的任意元素都是$X$的极限点或孤立点，但不能同时是.
    反之，$X$的任意一个极限点或孤立点都在$overline(X)$中]
#proof[
    + 任选$x in overline(X)$
        - 如果$x in.not X$，由于$x in overline(X)$，那么
            $
                forall epsilon in RR^+, exists y in X, abs(x - y) <= epsilon
            $易知$y != x$，所以这说明$x in overline(X without {x})$，所以$x$是$X$的极限点，同时由于$x in.not X$，所以$x$一定不是孤立点
        - 如果$x in X$
            - 如果存在$epsilon in RR^+$，使得$forall y in X, abs(x - y) <= epsilon$，那么$y = x$，那么$forall y in X without {x}, abs(x - y) > epsilon$，这正是孤立点的定义.
                如果$x$同时也是极限点的话，说明存在$y' in X without {x}$，使得$abs(x - y') <= epsilon$，这显然矛盾，所以不可能是极限点
            - 如果不存在$epsilon in RR^+$，使得
                $
                    forall y in X, abs(x - y) <= epsilon
                $成立，说明$y != x$，结合$x in overline(X)$，就有
                $
                    forall epsilon in RR^+, exists y in X without {x}, abs(x - y) <=epsilon
                $这正是极限点的定义.
                如果$x$同时也是孤立点的话，则存在$epsilon in RR^+$，满足$forall y in X, abs(x -y) <= epsilon => x = y$，显然矛盾

    + 如果$x$是$X$的一个孤立点，由定义$x in X subset.eq overline(X)$，所以孤立点一定在闭包内，如果$x$是$X$的一个极限点，由定义$x in overline(X without {x}) subset.eq overline(X)$，所以极限点也一定在闭包内
]

#problem[$X subset.eq RR and X != emptyset$，$X$有界当且仅当$-oo < inf(X), sup(X) < +oo$]
#proof[
    + $=>$\
        如果$X$有界，那么$exists M in RR^+, X subset.eq [-M, M]$，这说明
        $
            & forall x in X, -M <= x <= M => -M <= sup(X) <= M \
            & forall x in X, M >= x >= -M => M >= inf(X) >= -M \
        $所以$-oo < inf(X), sup(X) < +oo$
    + $arrow.double.l$\
        如果$-oo < inf(X), sup(X) < +oo$，那么取$inf(X) = N, sup(X) = M$，由上下确界的定义
        $
            forall x in X, N <= x <= M
        $取$M' = max(abs(N), abs(M))$，易有
        $
            forall x in X, -M'<=x <= M'
        $于是确实存在$M' in RR^+$满足上式，所以$X$有界
]

#problem[$X subset.eq RR$是有界的，那么$overline(X)$也是有界的]
#proof[
    假设$overline(X)$不是有界的，那么$
        exists y in overline(X), forall r in RR^+, abs(y) > r
    $由于$y in overline(X)$，那么
    $
        forall epsilon in RR^+, exists z in X, abs(y - z) <= epsilon
    $由于$X$是有界的，那么
    $
        exists M in RR^+, forall x in X, abs(x) <= M
    $特别的，有
    $
        abs(z) <= M
    $所以有
    $
        abs(y - z) <= epsilon => abs(y) <= abs(y-z) + abs(z) <= epsilon + M
    $这和$abs(y)$大于任意正实数矛盾，所以$overline(X)$不可能不是有界的
]

#problem[证明有限个有界集合的并集仍然是有界的；举例说明对（不）可数无限个集合不成立]
#proof[

    + $n in NN, X_1,...,X_n subset.eq RR$且有界，接下来证明$union.big_(n=1)^N X_n$也有界

        对$N$进行归纳，当$N=1$时，$union.big_(n=1)^1 X_n = X_1$，$X_1$有界，$union.big_(n=1)^1 X_n$也有界；现在归纳性的假设在$N$时成立，证明$N+1$的情况.

        由归纳假设
        $
            exists M in RR^+, forall x in union.big_(n=1)^N X_n, abs(x) <= M
        $对于$union.big_(n=1)^(N+1) X_n = X_(N+1) union union.big_(n=1)^N X_n$，$X_(N+1)$有界，令界为$N$，取新的界为$M' = max(N, M)$，易知
        $
            forall x in union.big_(n=1)^(N+1) X_n, abs(x) <= M'
        $所以在$N+1$时也是有界的

    + 无穷个有界集合的并集不一定也有界，定义集合
        $
            n in NN, X_n := {x in RR: abs(x) <= n }
        $取无穷并集$X = union.big_(n=1)^oo X_n$，易知$forall n in NN, X_n subset.eq X_(n+1)$，假设$X$有界，那么
        $
            exists M in RR^+, forall x in X, abs(x) <= M
        $易知也存在一个正整数$M'$满足$M <= M'$；可是根据$X_n$的定义，有集合
        $
            X_(M' + 1) = {x in RR^+: abs(x) <= M' + 1} subset.eq X
        $该集合的界为$M' + 1 > M' >= M$，矛盾.
        所以无穷个有界集合的并集不一定也有界
    + 有些无穷有界集合的并集是有界的，比如定义集合
        $
            n in ZZ^+, X_n := {x in RR: abs(x) <= 1/n}
        $易知$X_1 supset.eq X_2 supset.eq ...$
        ，于是
        $
            union.big_(n=1)^oo X_n = X_1
        $显然有界

]

#tip-block[

    有界集的有限并一定是有界的；无穷并有时候有界，有时候没有界，这和集合有关系：那些“越来越大”的集合，每一次并集都把界给撑大；那些“越来越小”的集合，都生活在前面集合的内部，所以界大不过最大集合的界
]


#problem[证明@theorem:heine-borel-on-RR-line]
#proof[
    + $=>$\
        取序列$(a_n)_(n=0)^oo$，由于$X$是有界的，那么$(a_n)_(n=0)^oo$也是有界的，根据@thm:bolzano-Weierstrass 可知也一定存在子序列收敛到$L in RR$

        而且$X$是闭的，根据@corollary:lim-lang-for-closed 可知子序列可以收敛到$L in X$.

    + $arrow.double.l$\
        如果$X$无界，那么存在一个序列$(a_n)_(n=0)^oo subset.eq X, n->oo, a_n -> oo$，其子序列不可能收敛到任何实数，矛盾

        任取序列$(a_n)_(n=0)^oo subset.eq X$，假设$a_n -> x in RR$，由条件该序列有子序列收敛到$L in X$，但是整个序列都收敛到$x$，这说明$x = L in X$，根据@corollary:lim-lang-for-closed 可知$X$是闭的

        综上$X$有界且是闭的
]


#problem[证明任意$RR$的有限子集都是有界且闭的]
#proof[
    取$X subset.eq RR, \#(X) = n, n in NN$，对$n$进行归纳，当$n=1$时，$X = {x_0}, x_0 in RR$，易知常数序列$(x_0)_(n=0)^oo$收敛到$x_0 in X$，所以$X$是闭的，易知界为$abs(x_0) in RR^+$，所以是有界的

    归纳性的假设$\#(X) = N$时，$X$是闭的且有界，令界为$M$.

    现在证明$\#(X') = N+1$的情况，令$X' = X union {x'}, x' in.not X$，由于$X$是有界的，那么令$M' = max(M, abs(x')) in RR^+$，易知$M'$是$X'$的界，所以$X'$是有界的，由于闭集的有限并也是闭集，而$X, {x'}$都是闭集，那么$X' = X union {x'}$也是闭集，综上，实数的有限子集有界且为闭的
]


#problem[$E subset.eq RR$是一个非空有界集合，令$S := sup(E)$，证明$S in overline(E) and S in overline(RR without E)$]
#proof[

    由于$X$有界，那么$S = sup(E) in RR$，就有
    $
        forall n >= 1, exists e_n in E, S - 1/n < e_n <= S
    $定义序列$(e_n)_(n=0)^oo$，由夹逼定理易知$e_n -> S$，根据@lemma:lim-lang-for-closure 可知$S in overline(E)$

    定义序列$(S + 1/n)_(n=1)^oo$，易知
    $
        forall n >=1, (S+1/n) > S => forall n>=1, (S + 1/n) in RR without E
    $易知$(S+1/n) -> S$，所以再由@lemma:lim-lang-for-closure 可知$S in overline(RR without E)$
]

== 实值函数的代数

#definition[函数的限制][
    有函数$f:X->Y$，可以选取$X$的子集$X'$，如下定义新函数
    $
        f|_X'(x) = cases(f(x)\, &x in X', "undefined" \, &x in.not X')
    $函数$f|_X'$称为$f$在$X'$上的限制
]

#definition[函数代数运算][
    对于函数$f: X->RR, g:X->RR$，定义

    + 加法：$(f+g): X->RR, (f+g)(x) = f(x) + g(x)$
    + 减法：$(f-g): X->RR, (f-g)(x) = f(x) - g(x)$
    + 最大值：$max(f, g): X->RR, max(f, g)(x) = max(f(x), g(x))$
    + 最小值：$min(f, g): X->RR, min(f, g)(x) = min(f(x), g(x))$
    + 乘法：$(f g):X->RR, (f g)(x) = f(x)g(x)$
    + 除法：$(f\/g):X->RR, (f\/g)(x) = f(x)\/g(x), g(x) != 0$
    + 数乘：$c in RR, c f: X->RR, (c f)(x) = c f(x)$
]

#tip-block[
    + 数乘可以看作乘法的特例，考虑常数函数$g: X->RR, forall x in X, f(x) = c$，那么$(f g)(x) = f(x)g(x) = c f(x)$
    + 乘法和函数复合不是一种操作
]

#problem[$f:RR->RR, g:RR->RR, h:RR->RR$，下列等式哪些是对的，哪些是错的？
    给错的等式举一个反例
    + $(f + g) compose h = (f compose h) + (g compose h)$
    + $f compose (g + h) = (f compose g) + (f compose h)$
    + $(f + g) h = (f h) + (g h)$
    + $f (g + h) = (f g) + (f h)$
]
#solution[
    + 成立
        $
            forall x in X, ((f+g) compose h)(x) & = (f+g)(h(x)) = f(h(x)) + g(h(x)) \
            & = (f compose h)(x) + (g compose h)(x) = ((f compose h) + (g compose h))(x)
        $
    + 不成立，取$g(x) = -2x, h(x) = 2x，f(x) = x^2$，就有
        $
            (f compose (g + h))(x) = f((g+h)(x)) = f(g(x) + h(x)) = f(0) = 0
        $而
        $
            (f compose g)(x) = f(g(x)) = 4x^2\
            (f compose h)(x) = f(h(x)) = 4x^2\
        $显然不相等
    + 成立
        $
            ((f + g) h)(x) & = (f + g)(x) h(x) = (f(x) + g(x)) h(x) \
                           & = f(x) h(x) + g(x) h(x) \
                           & = (f h)(x) + (g h)(x) \
                           & = ((f h) + (g h))(x)
        $
    + 成立
        $
            (f (g + h))(x) & = f(x) (g + h)(x) = f(x) (g(x) + h(x)) \
                           & = f(x) g(x) + f(x) h(x) \
                           & = (f g)(x) + (f h)(x) \
                           & = ((f g) + (f h))(x)
        $
]
#tip-block[
    对于第二个式子，如果选取一个$f, g, h$都是线性的函数，则成立；这是因为复合运算不保加法，除非函数本身是线性的，否则一般不成立
]

== 函数的极限值

#definition[$epsilon$-接近性][
    $X subset.eq RR, f:X ->RR, L in RR, epsilon in RR^+$，称$f$是$epsilon$-接近于$L$的，当且仅当$forall x in X, abs(f(x) - L) <= epsilon$
]

#definition[局部$epsilon$-接近性][
    $X subset.eq RR, f: X->RR, L in RR, x_0 in overline(X), epsilon in RR^+$，称$f$在$x_0$处$epsilon$-接近于$L$，当且仅当存在$delta in RR^+$，使得$f$在${x in X: abs(x - x_0) < delta}$的限制上$epsilon$-接近于$L$
]

#definition[函数在一点收敛][
    $X subset.eq RR, f:X->RR, E subset.eq X, x_0 in overline(E), L in RR$，称$f$在$E$中沿$x_0$收敛到$L$，当且仅当$f$限制在$E without {x_0}$上时，对任意$epsilon in RR^+$，$f$都在$x_0$处$epsilon$-接近于$L$，记作
    $
        lim_(x -> x_0; x in E) f(x) = L
    $

    反之，则称$f$在$x_0$处发散.

    注意是$x_0 in overline(E)$
]

#remark[上述定义的另一种说法][
    $
        lim_(x->x_0; x in E)f(x) = L \ <=> \ forall epsilon in RR^+, exists delta in RR^+, forall x in {x in E: 0 < abs(x - x_0) < delta}, abs(f(x) - L) <= epsilon
    $
]


#proposition[函数在一点收敛的另一种说法][
    $X subset.eq RR, f: X->RR, E subset.eq X, x_0 in overline(E), L in RR$，下列两命题等价
    + 极限命题：$f$在$E$中沿$x_0$收敛到$L$
    + 序列命题：$forall (a_n)_(n=0)^oo subset.eq E without {x_0} and lim_(n->oo)a_n = x_0 => lim_(n->oo)f(a_n) = L$
]<proposition:f-limit-on-point-2ways>
#proof[
    + $=>$\
        由于$f$在$E$中沿$x_0$收敛到$L$，那么就有
        $
            forall epsilon in RR^+, exists delta in RR^+, forall x in {x in E: 0< abs(x - x_0) < delta} => abs(f(x) - L) <= epsilon
        $由于任取了$(a_n)_(n=0)^oo subset.eq E without {x_0}$且有$a_n -> x_0$，说明对于一个$delta in RR^+$，有$N >= 0, forall n >= N, 0 < abs(a_n - x_0) < delta$，所以可以推出
        $
            abs(f(a_n) - L) <= epsilon
        $这说明$lim_(n->oo)f(a_n) = L$
    + $arrow.double.l$\
        序列命题成立，但是假设$f$在$E$中不沿着$x_0$收敛到$L$，那么
        $
            exists epsilon in RR^+, forall delta in RR^+, exists x in {x in E: 0< abs(x - x_0)<delta}, abs(f(x) - L) > epsilon
        $固定$epsilon$，对$n >= 1$，令$delta = 1/n$，那么存在$a_n in E$使得
        $
            0 < abs(a_n - x_0) < 1/n, abs(f(a_n) - L) > epsilon
        $由于假设，应该有$a_n -> x_0, f(a_n) -> L$，但实际上$f(a_n)$总是不能$epsilon$-接近于$L$，矛盾，所以$f$在$E$中沿$x_0$收敛到$L$
]

#corollary[函数在每个点至多有一个极限][
    $X subset.eq RR, E subset.eq X, x_0 in overline(E), f: X->RR, forall x_0 in E, f$在$x_0$处至多有一个极限
]
#proof[
    如果$f$在$x_0$处有两个极限$L, L'$，由于$x_0 in overline(E)$，那么根据@lemma:lim-lang-for-closure 可知有一个序列$(a_n)_(n=0)^oo subset.eq E$收敛到$x_0$，由于$L$是$f$在$E$中沿着$x_0$的极限，说明序列$(f(a_n))_(n=0)^oo$收敛到$L$，又因为$L'$也是$x_0$处的极限，所以序列$(f(a_n))_(n=0)^oo$也收敛到$L'$

    根据@thm:uniqueness-of-real-limit，只能是$L = L'$，也即函数在每个点至多有一个极限
]

#property[函数的极限法则][
    $X subset.eq RR, E subset.eq X, x_0 in overline(E), f: X->RR, g:X->RR$，考虑
    $
        lim_(x->x_0; x in E) f(x) = L, lim_(x->x_0; x in E)g(x) = M
    $那么有
    + $(f+g)$在上述条件下(之后省略)收敛到$L + M$
    + $f - g$收敛到$L - M$
    + $max(f, g)$收敛到$max(L, M)$
    + $min(f, g)$收敛到$min(L, M)$
    + $f g$收敛到$L M$
    + $c in RR, c f$收敛到$c L$
    + $M != 0$时，$f\/g$收敛到$L/M$
]<property:function-limit-law>
#proof[
    记$(a_n)_(n=0)^oo subset.eq E$且收敛到$x_0$，由于$f$和$g$在$E$中沿$x_0$分别收敛到$L$和$M$，那么序列$(f(a_n))_(n=0)^oo$和$(g(a_n))_(n=0)^oo$分别收敛到$L, M$

    + 序列$((f+g)(a_n))_(n=0)^oo$收敛到$lim_(n->oo)(f+g)(a_n) = lim_(n->oo)f(a_n) + lim_(n->oo)g(n) = L + M$
    + 剩下的内容可以按照实值函数的代数和@thm:limit-law 推出
]

#proposition[极限是局部的][
    $X subset.eq RR, E subset.eq X, x_0 in overline(E), f: X->RR, L in RR, delta in RR^+$，那么有
    $
        lim_(x->x_0;x in E)f(x) = L <=> lim_(x->x_0; x in E inter (x_0 - delta, x_0 + delta))f(x) = L
    $
]<proposition:limit-are-local>
#proof[
    定义集合$E' = E inter (x_0 - delta, x_0 + delta)$
    + $=>$\
        如果$lim_(x->x_0;x in E)f(x) = L$，那么说明
        $
            forall epsilon in RR^+, exists eta in RR^+, forall x in {x in E: 0 < abs(x - x_0) < eta}, abs(f(x) - L) <= epsilon
        $取$eta' = min(eta, delta)$，任意$x in {x in E': 0 < abs(x - x_0) < eta'}$，都有$abs(x - x_0) < eta' <= eta$，所以就有$abs(f(x) - L) <= epsilon$，这说明
        $
            lim_(x->x_0; x in E inter (x_0 - delta, x_0 + delta))f(x) = L
        $
    + $arrow.double.l$\
        如果$lim_(x->x_0;x in E') f(x) = L$，说明
        $
            forall epsilon in RR^+, exists eta in RR^+, forall x in {x in E': 0 < abs(x - x_0) < eta}, abs(f(x) - L) <= epsilon
        $令$eta' = min(eta, delta)$，那么$forall x in {x in E: 0< abs(x - x_0) < eta'}$都有$x < eta' < eta$，于是$abs(f(x) - L) <= epsilon$，所以有
        $
            lim_(x->x_0; x in E)f(x) = L
        $
]
#tip-block[
    如果函数在$x_0$处的极限存在，那么极限值和$x_0$附近相关，和远处的关系不大
]

#problem[证明@proposition:f-limit-on-point-2ways][见前]
#problem[证明@property:function-limit-law][见前]
#problem[证明@proposition:limit-are-local][见前]
#problem[$X subset.eq RR, E subset.eq X, x_0 in overline(E), f: X->RR, g: X->RR, h: X->RR$，满足$forall x in E, f(x) <= g(x) <= h(x)$，证明
    $
        lim_(x -> x_0; x in E)f(x) = lim_(x->x_0;x in E)h(x) = L => lim_(x->x_0;x in E)g(x) = L
    $
]
#proof[
    取序列$(a_n)_(n=0)^oo subset.eq E without {x_0}$，且$lim_(n->oo)a_n = x_0$，由于$f, g$都在$E$中沿$x_0$收敛到$L$，于是序列$(f(a_n))_(n=0)^oo$和序列$(h(a_n))_(n=0)^oo$收敛到$L$
    由于$forall x in E, f(x) <= g(x) <= h(x)$，那么
    $
        forall n >= 0, f(a_n) <= g(a_n) <= h(a_n)
    $根据@cor:squeeze-test 可知序列$(g(a_n))_(n=0)^oo$收敛到$L$，于是函数$g$在$E$中沿$x_0$收敛到$L$
]

== 连续函数

#definition[连续][
    $X subset.eq RR, f: X->RR, x_0 in X$，称$f$在$x_0$处连续，当且仅当
    $
        lim_(x->x_0;x in X without {x_0}) f(x) = f(x_0)
    $反之则称在$x_0$处不连续

    称$f$在$X$上连续，当且仅当任意$x in X$，$f$都在$x$处连续
]

#proposition[连续性的等价表述][
    $X subset.eq RR, f:X->RR, x_0 in X$，那么下面的四个命题等价
    + $f$在$x_0$处连续
    + $forall (a_n)_(n=0)^oo subset.eq X, lim_(n->oo) a_n = x_0 => lim_(n->oo)f(a_n) = f(x_0)$
    + $forall epsilon in RR^+, exists delta in RR^+, forall x in {x in X: 0<abs(x - x_0) < delta}, abs(f(x) - f(x_0)) < epsilon$
    + $forall epsilon in RR^+, exists delta in RR^+, forall x in {x in X: 0<abs(x - x_0) <= delta}, abs(f(x) - f(x_0)) <= epsilon$
]<proposition:equivalent-formulation-for-continuity>
#proof[
    + $1=>2$，1的意思是$f$在$X$中沿$x_0$收敛到$f(x_0)$，2是序列语言下的收敛定义，由@proposition:f-limit-on-point-2ways 易知二者等价
    + $2=>3$，3是序列语言的极限描述，同样由@proposition:f-limit-on-point-2ways 可知二者等价
]

#proposition[函数的代数运算保连续性][
    $X subset.eq RR, f:X->RR, g: X->RR, x_0 in X$，如果$f, g$都在$x_0$处连续，那么$f + g, f - g, f g$也在$x_0$处连续；如果$g$在$X$上是非零的，那么$f\/g$也在$x_0$处连续

]

#remark[
    最后一条中，$g$需要在$X$上非零，是为了保障$f\/g$是一个$X$上的合法函数，但是如果只关心$x_0$处的行为的话，可以这样说：$g(x_0) != 0$，那么存在一个$x_0$的领域$U$，使得$f\/g$在$U inter X$上有定义，这样子的话就不要求整个$X$上$g$都为非零了
]

#proposition[指数是连续的I][
    $a in RR^+, f:RR->RR, f(x) := a^x$是连续的
]<proposition:exp-continuity-I>

#proposition[指数是连续的II][
    $p in RR, f: (0, oo) ->RR, f(x) = x^p$是连续的
]<proposition:exp-continuity-II>

#proposition[绝对值是连续的][
    $f: RR->RR, f(x) = abs(x)$是连续的
]

#proposition[函数复合保连续性][
    $X, Y subset.eq RR, f:X->Y, g:Y->RR$是函数，$x_0 in X$，如果$f$在$x_0$处连续，$g$在$f(x_0)$处连续，那么$g compose f: X->RR$在$x_0$处连续
]<proposition:compose-conserve-continuity>

#problem[证明@proposition:equivalent-formulation-for-continuity][见前]
#problem[$X subset.eq RR, c in RR$，证明常数函数$f:X->RR, f(x) := c$是连续的；证明恒等映射$g:X->RR, g(x) := x$是连续的]
#proof[
    + 对于常数函数$f(x) = c$，任取$x_0 in X$，易有
        $
            forall x in X without {x_0}, abs(f(x) - f(x_0)) = abs(c - c) = 0
        $所以自然满足
        $
            forall epsilon in RR^+, exists delta in RR^+, forall x in {x in X: 0 < abs(x - x_0) < delta}, abs(f(x) - f(x_0)) = 0 < epsilon
        $所以$f$在$x_0$处连续，由于$x_0$是任取的，那么$f$在$X$上连续
    + 对于恒等映射$g(x) = x$，任选$x_0 in X$，有
        $
            abs(g(x) - g(x_0)) = abs(x - x_0)
        $于是对于任意$epsilon in RR^+$，存在$delta = epsilon in RR^+$，满足
        $
            forall x in {x in X: 0< abs(x - x_0) < delta}, abs(g(x) - g(x_0)) = abs(x - x_0) < delta = epsilon
        $于是$g$在$x_0$处连续，由于$x_0$是任选的，那么$g$在$X$上连续
]

#problem[证明@proposition:exp-continuity-I][]
#proof[
    + $a = 1$时，$f(x) = 1$是常数函数，易知在$X$上连续
    + $a > 1$时，易知有
        $
            lim_(n->oo)a^(-1/n) = lim_(n->oo)a^(1/n) = 1
        $所以有
        $
            forall epsilon in RR^+, exists N >= 1, forall n>=N, abs(a^(1/n)-1) <= epsilon
        $同样选择足够大的$N$就有
        $
            1- epsilon < a^(-1/N) < a^(1/n) < 1 + epsilon
        $取$delta = 1/N$，结合$f(x) = a^x$的单调递增就有
        $
            forall x in {x in RR: 0 < abs(x) < delta}, -1/N < x < 1/N => a^(-1/N) < a^x < a^(1/N)
        $进一步就有
        $
            1-epsilon < a^x < 1 + epsilon => abs(a^x - 1) < epsilon
        $所以
        $
            lim_(x->0)a^x = 1 = f(0)
        $于是$f(x)$在$0$处连续，任选$x_0 in X$，有
        $
            a^(x_0) = a^(x_0 - x) a^x
        $取$x->x_0$就有
        $
            lim_(x->x_0)a^(x_0 - x)a^x = a^(x_0) = f(x_0)
        $于是$f$在$RR$上连续
    + $0 < a < 1$时，$f$单调递减，其他同上
]

#problem[证明@proposition:exp-continuity-II][]
#proof[
    + 函数$x|->x$在$x=1$上连续，其本身的可数次乘法/除法也都在$x=1$连续，于是$x|->x^p, p in ZZ$在$x=1$上连续.
    + 首先证明$x_k->1, x_k^(1/n) -> 1, n in ZZ^+$，令$a = x_k^(1/n) => x_k = a^n$，那么由二项式展开就有
        $
                       a - 1 & = (a^n - 1)/(a^(n-1) + a^(n-1)b + ... + b^(n-1)) \
            => x_k^(1/n) - 1 & = (x_k - 1)/(a^(n-1) + a^(n-1)b + ... + b^(n-1))
        $当$x_k -> 1$时，$x_k^(1/n) -> 1$，而$1 = 1^(1/n)$，所以$x|->x^(1/n)$在$x=1$时连续
    + 对于有理数$q$可以表示为$q = 1/b, a,b in ZZ, b!=0$，于是函数$x|->x^q = (x^a)""^(1/b)$在$x=1$处连续
    + 接下来证明$x|->x^r, r in RR$在$x=1$处连续，取两个有理数序列$(q_n)_(n=0)^oo, (p_n)_(n=0)^oo$满足
        $
            forall n >= 0, q_n <= r <= p_n
        $且$n->oo, q_n,p_n->r$，当$x > 1$时由于单调性就有
        $
            forall n >= 0, x^(q_n) <= x^r <= x^(p_n)
        $对于固定下来的$q_n,p_n$，当$x->1$时，有$x^(q_n), x^(p_n) -> 1$，由@cor:squeeze-test 易有$x->1, x^r -> 1$，于是函数$x |-> x^r, r in RR$在$x= 1$处连续
    + 接下来证明在$(0, oo)$上$x^p, p in RR$连续，对于任意$x_0 > 0$有
        $
            x^p = x_0^p (x/x_0)^p
        $当$x->x_0$时，$x/x_0 ->1$，于是就有
        $
            lim_(x->x_0) x^p = lim_(x->x_0) x_0^p (x/x_0)^p = lim_(x->x_0)x_0^p = x_0^p = f(x_0)
        $于是$f(x)$在$(0,oo)$上连续
]

#problem[证明@proposition:compose-conserve-continuity][]
#proof[
    任取序列$(x_n)_(n=0)^oo subset.eq X$，满足$n->oo, x_n->x_0$，由于$f$在$x = x_0$处连续，那么$x_n->x_0, f(x_n) -> f(x_0)$，取序列$(f(x_n))_(n=0)^oo$，易知该序列收敛到$f(x_0)$，由于$g$在$f(x_0)$处连续，那么序列$(g(f(x_n))_(n=0)^oo$收敛到$g(f(x_0))$，于是根据函数的复合可知序列$((g compose f)(x_n))_(n=0)^oo$在$x_n -> x_0$收敛到$(g compose f)(x_0)$，于是$g compose f$在$x = x_0$处连续
]

#problem[$X subset.eq RR, f: X->RR$是连续函数，$Y subset.eq X$，那么$f|_(Y):Y->RR$也是连续函数]
#proof[
    由于$f$在$X$上连续，那么
    $
        forall x_0 in X, lim_(x->x_0; x in X)f(x) = f(x_0)
    $由于$Y subset.eq X$，那么对于$f|_(Y):Y->RR$来说，$forall y in Y, y in X$，于是也有
    $
        forall y_0 in Y, lim_(y->y_0; y in Y)f|_(Y)(y) = f|_(Y)(y_0)
    $所以$f|_(Y)$在$Y$上也是连续的
]

#problem[$n in NN, forall 0<=i<=n, c_i in RR$，定义$P:RR->RR$为
    $
        P(x) := sum_(i=0)^n c_i x^i
    $证明$P$是连续的
]
#proof[
    易知函数$x|->x$是连续的，$x$的整数次幂相当于多次本身相乘，也是连续的，所以$forall 0<=i<=n, x|->x^i$都是连续的，连续函数与实数相乘也是连续的，于是$forall 0<=i<=n, x|->c_i x^i$也是连续的，有限个连续函数相加也是连续的，所以$P$连续
]

== 左极限与右极限

#definition[左右极限][
    $X subset.eq RR, f:X->RR$是一个函数，$x_0 in RR$，如果$x_0 in overline(X inter (x_0, oo))$，那么定义$f$在$x_0$处的右极限为
    $
        f(x_0+) := lim_(x->x_0+)f(x) = lim_(x->x_0; x in X inter (x_0,oo)) f(x)
    $

    类似的，如果$x_0 in overline(X inter (-oo, x_0))$，那么定义$f$在$x_0$处的左极限为
    $
        f(x_0-) := lim_(x->x_0-)f(x) = lim_(x->x_0; x in X inter (-oo, x_0)) f(x)
    $

    这个定义其实并不要求函数在$x_0$处有定义
]

#proposition[左右极限存在且相等则连续][
    $X subset.eq RR, x_0 in RR, f:X->RR$，如果$x_0 in overline(X inter (x_0, oo)) and x_0 in overline(X inter (-oo, x_0))$，如果$f(x_0+), f(x_0-)$都存在且$f(x_0+) = f(x_0-) = f(x_0)$，那么$f$在$x_0$处连续
]
#proof[
    令$L := f(x_0)$，由假设就有
    $
        lim_(x->x_0; x in X inter (x_0, oo)) f(x) = L\
        lim_(x->x_0; x in X inter (-oo, x_0)) f(x) = L\
    $
    任取$epsilon in RR^+$，由函数的极限可知
    $
        exists delta_+ in RR^+, forall x in {X inter (x_0, oo): 0< abs(x - x_0) < delta_+}, abs(f(x) - L) <= epsilon\
        exists delta_- in RR^+, forall x in {X inter (-oo, x_0): 0< abs(x - x_0) < delta_-}, abs(f(x) - L) <= epsilon\
    $取$delta = min(delta_+, delta_-)$，任取$x in {X: 0<abs(x - x_0) < delta}$
    - $x > x_0$时，$x in X inter (x_0, oo) and 0<abs(x - x_0) < delta <= delta_+$，就有$abs(f(x) - L) <= epsilon$
    - $x < x_0$时，$x in X inter (-oo, x_0) and 0 < abs(x - x_0) < delta <= delta_-$，就有$abs(f(x) - L) <= epsilon$
    - $x = x_0$时，$f(x) = f(x_0)$，于是$abs(f(x) - L) = 0 < epsilon$

    总之就有
    $
        forall x in {x in X: 0 < abs(x - x_0) < delta}, abs(f(x) - L) <= epsilon
    $于是$f$在$x_0$处连续
]

#tip-block[
    + 函数$f$在$x_0$处的左右极限都存在但不相等，则称$f$在$x_0$处有一个跳跃不连续点(jump discontinuity)
    + 函数$f$在$x_0$处的左右极限都存在且相等，但是不等于$f(x_0)$，则称$f$在$x_0$处有一个可去间断点(removable discontinuity)或可去奇点(removable singularity)
    + 函数$f:RR without {0} ->RR, x|->1/x$在$x = 0$处无定义，当$x$从左右逼近$0$时，$f(x)$分别逼近$-oo, +oo$，这种间断点称为无穷间断点(asymptotic discontinuities)
    + 函数$f:RR->RR$定义为
        $
            f(x) := cases(1\, x in QQ, 0\, x in.not QQ)
        $在任意$x_0 in RR$处，附近的函数值都在抖动，这种间断点称为振荡间断点(oscillatory discontinuities)
]

#problem[$E subset.eq RR, f:E->RR, x_0 in overline(E)$，尝试定义$lim_(x->x_0; x in E)f(x)$存在且等于$oo$或$-oo$；定义函数$f:RR without {0}->RR, f(x):=1/x$，用自己的定义描述$f(0+) = oo, f(0-) = -oo$]
#solution[
    $
        forall epsilon in RR^+, exists delta in RR^+, forall x in {x in E: 0<abs(x - x_0) < delta}, f(x) >= epsilon => lim_(x->x_0; x in E)f(x) = oo\
        forall epsilon in RR^-, exists delta in RR^+, forall x in {x in E: 0<abs(x - x_0) < delta}, f(x) <= epsilon => lim_(x->x_0; x in E)f(x) = -oo
    $

    对于$f(x) = 1/x$，任选$epsilon in RR^+$，取$delta = 1/epsilon$，于是
    $
        x in {x in E inter (0, oo): 0< abs(x-0) < delta} => 0 < x < 1/epsilon
    $由于$f(x) = 1/x$在$x>0$时单调递减，那么
    $
        f(x) = 1/x > epsilon
    $按照定义就有$f(0+) = oo$

    类似的，任选$epsilon in RR^-$，取$delta = -1/epsilon$，就有
    $
        x in {x in E inter (-oo,0): 0 < abs(x - 0) < delta} => 1/epsilon < x < 0
    $由于$f(x) = 1/x$在$x < 0$时单调递减，那么就有$f(x) < f(1/epsilon) < 0 => 1/x < epsilon < 0$，按照定义就有$f(0-) = -oo$
]


== 最大值原理

#definition[上下有界][
    $X subset.eq RR, f:X->RR$，称
    + $f$是上有界的 $<=> exists M in RR, forall x in X, f(x) <= M$
    + $f$是下有界的 $<=> exists -M in RR, forall x in X, f(x) >= -M$
    + $f$是有界的 $<=> exists M in RR, forall x in X, abs(f(x)) <= M$
]
#tip-block[
    $f$是有界的(函数语境)，那么集合$f(X)$是有界的(集合语境)
]

#lemma[闭区间连续函数是有界的][
    $a, b in RR, a < b, f: [a, b] -> RR$是$[a, b]$上的连续函数，那么$f$是有界的
]<lemma:closed-interval-continous-func-is-bounded>
#proof[
    使用反证法，假设$f$在$[a, b]$上不是有界的，那么$forall M in RR, exists x in [a, b], abs(f(x)) > M$

    对任意自然数，定义集合如下
    $
        X_n := {x in [a, b]: abs(f(x)) >= n}
    $由于$f$不是有界的，那么$forall n in NN, X_n != emptyset$，于是由选择公理可以得到序列$(x_n)_(n=0)^oo$满足
    $
        forall n in NN, x_n in X_n
    $易知$(x_n)_(n=0)^oo subset.eq [a, b]$，由@theorem:heine-borel-on-RR-line 可知存在一个子序列$(x_(n_j))_(j=0)^oo$收敛到$L in [a, b]$，由于$f$在$[a, b]$上连续，就有
    $
        lim_(j->oo)f(x_(n_j)) = f(L)
    $于是序列$(f(x_(n_j)))_(j=0)^oo$是有界的.

    另外一方面，由子序列的定义，一定有
    $
        n_0 < n_1 < ...< n_j < ...
    $
    现在先证明$forall j in NN, n_j >= j$，对$j$归纳，当$j = 0$时有$n_0 >= 0$显然成立，归纳性的假设$n_j >= j$，证明$j+1$的情况，有
    $
        n_(j+1) > n_j >= j => n_(j+1) >= n_j + 1 >= j+1 => n_(j+1) >= j+1
    $所以任意自然数$j$都有$n_j >= j$

    回顾$X_n$的构造，就有
    $
        forall j in NN, abs(f(x_(n_j))) >= n_j >= j
    $这说明序列$(f(x_(n_j)))_(j=0)^oo$不是有界的.
    矛盾，所以$f$一定是有界的
]

#definition[最大值与最小值][
    $X$是集合，$f:X->RR$是函数，$x_0 in X$，称
    + $f$在$x_0$处取得最大值，当且仅当$forall x in X, f(x_0) >= f(x)$
    + $f$在$x_0$处取得最小值，当且仅当$forall x in X, f(x_0) <= f(x)$
]

#proposition[最大值原理][
    $a, b in RR, a < b, f:[a, b] -> RR$是$[a, b]$上的连续函数，那么$f$在$x_max in [a, b]$处取得最大值，在$x_min in [a, b]$上取得最小值
]<proposition:maximum-principle>
#proof[
    由@lemma:closed-interval-continous-func-is-bounded 可知$f$是有界的，那么
    $
        exists M in RR^+, -M <= f(x) <= M
    $令$f$在$[a, b]$上的像是$E$，于是就有$E subset.eq [-M, M]$，这说明$E$的上确界一定是实数，令其为$m := sup(E) in RR$，于是有$forall x in [a, b], f(x) <= m$

    对于任意正整数，都有$m - 1/n < m = sup(E)$，于是对于任意正整数，存在$x_n in [a, b]$满足
    $
        m - 1/n < f(x_n) <= m
    $对于序列$(x_n)_(n=1)^oo subset.eq [a, b]$，由@theorem:heine-borel-on-RR-line 可知有子序列$(x_(n_j))_(j=0)^oo$满足$j->oo, x_(n_j) -> L in [a, b]$
    $
        m - 1/n_j < f(x_(n_j)) <= m
    $根据@cor:squeeze-test 就有$n_j -> oo, f(x_(n_j)) -> m$，由于$f$在$[a, b]$上连续，那么
    $
        lim_(n_j -> oo)f(x_(n_j)) = f(L)
    $由极限的唯一性就有
    $
        f(L) = m
    $于是确实有$L in [a, b]$且$forall x in [a,b], f(L) = m >= f(x)$，这个$L$就是$x_max$

    最小值的证明同理
]

#tip-block()[
    令$E := f([a, b])$，最大值原理相当于断言了
    $
        inf(E), sup(E) in E
    $
]

#problem[试举例：
    + $f: (1, 2)->RR$是连续有界的，可以取到最小值，但是取不到最大值
    + $f: [0, oo)->RR$是连续有界的，可以取到最大值，但是取不到最小值
    + $f:[-1, 1] ->RR$是有界的，但是哪里都取不到最大/最小值
    + $f:[-1, 1] ->RR$既没有上界也没有下界
]
#solution[
    + 取
        $
            f(x) = cases(1.5 &\, x in (1, 1.5), x &\, x in [1.5, 2))
        $易知在$f(1.5+) = f(1.5-) = 1.5$，所以确实是连续的，同时一个下确界是$1.5$且取到，一个上确界是$2$但取不到

    + 取
        $
            f(x) = cases(1 &\, x in (0, 1), 2^(1-x) &\, x in [1,oo))
        $易知$f(1+) = f(1-) = 1$所以是连续的，同时$f((0, oo)) subset.eq [0, 1]$所以是有界的，可以取到最大值$f(1) = 1$，但是下确界$0 in.not f((0, oo))$

    + 取
        $
            f(x) = cases(0 &\, x = plus.minus 1, x &\, x in (-1, 1))
        $易知有界，但是上下确界$1, -1$都无法被取到，所以哪里都没有最大/小值

    + 取
        $
            f(x) = cases(0 &\, x = 0, 1/x &\, x in [-1, 0) union (0, 1])
        $易知该函数不是有界的，上下确界都不在实数系中，也无法取到最大最小值
]

#problem[$f, g: X->RR$都是有界函数
    + 证明$f+g, f-g, f g$也都是有界函数
    + 额外要求$forall x in X, g(x) != 0$，那么$f\/g$也是有界函数吗
]
#proof[
    + 由于$f, g$都是有界函数，令界分别为$M, N$，取$B = max(M, N)$，于是就有
        $
            forall x in X, abs(f(x)) <= M <=B, abs(g(x)) <= N <=B
        $于是就有
        $
            forall x in X, abs(f(x) + g(x)) <= abs(f(x)) + abs(g(x)) <= 2B
        $所以$f+g$是有界的，类似的也有
        $
            forall x in X, abs(f(x) - g(x)) <= abs(f(x)) + abs(-g(x)) <= 2B
        $所以$f-g$也是有界的，类似的也有
        $
            forall x in X, abs(f(x) g(x)) = abs(f(x)) abs(g(x)) <= B^2
        $所以$f g$也是有界的

    + 取特例
        $
            X = (0, 1), f(x) = 1, g(x) = x
        $$f, g$在$(0, 1)$上都是有界的，且$g$满足$forall x in X, g(x) != 0$，但是
        $
            (f\/g)(x) = 1/x
        $可以看到$x->0^+, 1/x -> oo$，不是有界的
]

== 介值定理

#theorem[介值定理][
    $a, b in RR, a < b, f:[a, b]->RR$是闭区间$[a, b]$上的连续函数，$y in RR$，如果$f(a) <= y <= f(b)$或$f(b) <= y <= f(a)$，那么存在$c in [a, b]$使得$y = f(c)$
]<theorem:intermediate-value-theorem>
#proof[
    + 当$f(a) <= y <= f(b)$时，如果$y = f(a)$，那么$exists c = a$满足，$y = f(b)$同理，接下来考虑$f(a) < y < f(b)$的情况，定义集合
        $
            E := {x in [a, b]: f(x) < y}
        $易知$E subset.eq [a, b]$，且$y > f(a)$，那么$E$有界非空，那么存在上确界
        $
            c := sup(E) in RR
        $由于$a, b$分别是$E$的一个上下界，所以$a <= c <= b$，接下来需要证明$f(c) = y$

        对于任意正整数$n$，都有
        $
            c - 1/n < c
        $所以
        $
            exists x_n in E, c - 1/n <= x_n <= c
        $由@cor:squeeze-test 知$n->oo, x_n -> c$，由于$f$在$[a, b]$上连续，那么就有$lim_(n->oo)f(x_n) = f(c)$，由于
        $
            forall n in ZZ^+, x_n in E => f(x_n) < y
        $由@lem:comparison-lemma 就有$f(c) <= y$，由于$y < f(b)$，所以$f(c) < f(b)$，所以$c != b$，进一步的，由于$c in [a, b], c < b$，那么
        $
            exists N in ZZ^+, forall n >= N, a <= c < c + 1/n < b
        $所以$n->oo, c+1/n -> c$，由于$f$是连续的，就有
        $
            lim_(n->oo)f(c+1/n) = f(c)
        $由于$forall n in ZZ^+, c+1/n > c$，可知$forall n >= N, c + 1/n in.not E$，于是
        $
            forall n >= N, f(c+1/n) >= y
        $由@lem:comparison-lemma 就有$lim_(n->oo)f(c+1/n) >= y$，由极限的唯一性就有
        $
            f(c) >=y
        $综上就有$f(c) = y$，所以确实存在$c in [a, b]$，使得$f(c) = y$
    + $f(b) <= y <= f(a)$的情况同理
]

#corollary[连续函数的像][
    $a, b in RR, a < b, f:[a, b]->RR$是$[a, b]$上的连续函数，令$M := sup_(x in [a, b])f(x)$是$f$的最大值, $m := inf_(x in [a, b])f(x)$是$f$的最小值，那么
    $
        forall y in [m, M], exists c in [a, b], f(c) = y
    $进一步的有
    $
        f([a, b]) = [m, M]
    $
]<corollary:images-of-continuous-func>
#proof[
    令
    $
        I := {f(x) : x in [a, b]}
    $由@proposition:maximum-principle 可知
    $
        & sup(I) = M, inf(I) = m \
        & m, M in I
    $那么$forall y in [m, M]$，由@theorem:intermediate-value-theorem 可知一定存在$c in [a, b], f(c) = y$

    由于$forall y in I, m <= y <= M$，那么$I subset.eq [m, M]$，此外
    $
        forall y in [m, M], exists c in [a, b], f(c) = y => y in I
    $所以$[m, M] subset.eq I$，于是$I = [m, M]$
]

#problem[证明@corollary:images-of-continuous-func][见前]

#problem[
    $f:[0, 1] -> [0, 1]$是连续函数，证明存在$x in RR$，满足$f(x) = x$
]
#proof[
    定义函数$h:[0,1]->RR, h(x) = f(x) - x$，由于$f$和$x|-> -x$都是连续函数，那么$h$也是连续函数，由于$f:[0,1]->[0,1]$，那么
    $
        forall x in [0,1], 0 <= f(x) <= 1
    $所以有
    $
        & h(0) = f(0) - 0 = f(0) => 0 <= h(0) <=1 \
        & h(1) = f(1) - 1 =>-1<= h(1) <= 0
    $由@proposition:maximum-principle 可知$h$一定可以取到最大值和最小值，分别为$M, m$，于是有
    $
        m & <= M \
        m & <= h(1) <=0 \
        M & >= h(0) >= 0 \
    $所以有
    $
        m <= 0 <= M
    $这说明$0 in h([0, 1])$，由@theorem:intermediate-value-theorem 可知存在$x in [0, 1]$，使得$h(x) = 0$，于是有
    $
        h(x) = f(x) - x = 0 => f(x) = x
    $所以确实存在$x in [0, 1]$使得$f(x) = x$
]
#tip-block[
    这样的$x$称作$f$的不动点
]

== 单调函数
#definition[单调函数][
    $X subset.eq RR, f: X->RR$是函数，称
    + $f$是单调递增的，当且仅当$forall x, y in X, x > y => f(x) >= f(y)$
    + $f$是严格单调递增的，当且仅当$forall x, y in X, x > y => f(x) > f(y)$
    + $f$是单调递减的，当且仅当$forall x, y in X, x > y => f(x) <= f(y)$
    + $f$是严格单调递减的，当且仅当$forall x, y in X, x > y => f(x) < f(y)$

    - 函数单调，则包含了单调递增和单调递减两种情况
    - 函数严格单调，则包含了严格单调递增和严格单调递减两种情况
]

#proposition[严格单调函数是可逆的][
    $a, b in RR, a < b, f: [a, b] ->RR$是连续且严格单调递增的函数，那么$f$是一个$[a, b]$到$[f(a), f(b)]$的双射，且$f^(-1): [f(a), f(b)] -> [a, b]$也是连续且严格单调递增的
]<proposition:strictly-monotone-func-inversable>

#problem[最大值原理中的连续函数条件替换为单调/严格单调函数后，仍然是有效的吗？]
#solution[
    替换后的命题为：如果$f:[a, b] ->RR$是一个定义在闭区间上的单调函数，那么一定可以取到最大值和最小值

    如果$f$是一个单调递增函数，那么
    $
        forall x in [a, b], a <= x <= b, f(a) <= f(x) <= f(b)
    $这说明$f$在$[a, b]$上的像中有元素$f(a), f(b)$满足
    $
        forall x in [a, b], f(a) <= f(x)\
        forall x in [a, b], f(b) >= f(x)\
    $这正是最小值与最大值的定义，所以替换后仍然是成立的

    $f$是单调递减的函数同样推理也有最小值和最大值$f(b), f(a)$

    严格单调的情况下也是成立的
]

#problem[如果将介值定理中的连续函数条件替换为单调/严格单调函数，仍然成立吗？]
#solution[
    如果替换为单调递增函数，比如
    $
        f(x) = cases(1 &\, x in [1, 2], -1 &\, x in [-2, -1])
    $$f$是一个闭区间上的单调递增函数，且$-1 < 0 < 1$，但是无法找到$x in [-2, -1] union [1, 2]$，使得$f(x) = 0$

    如果替换为一个严格单调递增函数，比如
    $
        f:[-2, -1] union [1, 2] -> RR, f(x) = x
    $$f$是一个闭区间上的严格单调递增函数，有$-2 < 0 < 2$，但是无法找到$x in [-2, -1] union [1, 2]$使得$f(x) = 0$

    单调递减/严格单调递减的情况类似，将上述的$f$替换为$-f$即可
]

#problem[
    $a, b in RR, a < b, f:[a, b]->RR$是一个连续的双射，证明$f$是严格单调的
]
#proof[
    先证明一个引理，当$f:[a, b]->RR$是一个连续单射且$f(a) < f(b)$，则任意$a <= x < y <= b$，都有$f(x) < f(y)$
    - 当$f(x) = f(y)$时，与单射的条件矛盾
    - 当$f(x) > f(y)$时，进一步分类讨论
        - 当$f(a) < f(y) < f(x)$时，由@theorem:intermediate-value-theorem 可知，有$c in [a, x]$使得$f(c) = f(y)$，由于$f$是单射，那么$c = y$，但是$y > x >= c >= a => y > c$，矛盾
        - 当$f(a) = f(y)$时，由于$f$是单射，那么$a = y$，这和$y > a$矛盾
        - 当$f(b) > f(a) > f(y)$时，由@theorem:intermediate-value-theorem 可知，有$c in [y, b]$使得$f(c) = f(a)$，由于$f$是单射，那么$c = a$，但是$c = a < y$，矛盾

        综上$f(x) > f(y)$的所有分类讨论中都是矛盾的，所以该分类矛盾
    - 由实数的三歧性，只能是$f(x) < f(y)$

    将这个引理的$f(a) < f(b)$换为$f(a) > f(b)$就有$f(x) > f(y)$，证明同理

    现在回到原命题，对$f(a)$和$f(b)$的序关系做分类讨论
    - $f(a) = f(b)$时，显然与双射的条件矛盾
    - $f(a) < f(b)$时，由于$f$是双射，那么也是单射，所以$forall a <= x < y <= b$都有$f(x) < f(y)$，说明$f$是严格单调递增的
    - $f(a) > f(b)$时，同理有$f$是严格单调递减的

    综上$f$是严格单调的
]

#problem[
    + 证明@proposition:strictly-monotone-func-inversable
    + 如果条件中的连续性一条丢弃，那么还成立吗？
        如果不能，应该怎么修改
]
#proof[
    由于函数$f$是连续且严格单调递增的，所以
    $
        forall a <= x < y <= b, f(x) < f(y)
    $特别的，$forall a <= x <= b, f(b) >= f(x)$，并且$f(b)$可以被取到，所以$f(b)$是最大值，类似的有最小值$f(a)$，于是由@corollary:images-of-continuous-func 可知$f([a, b]) = [f(a), f(b)]$，所以$f:[a, b] -> [f(a), f(b)]$是满射

    接着证明$f$是单射，任取$f(x), f(y) in [f(a), f(b)]$且$f(x) = f(y)$
    - 如果$x > y$，由严格单调递增就有$f(x) > f(y)$，矛盾
    - 如果$x < y$，由严格单调递增就有$f(x) < f(y)$，矛盾
    - 由实数的三歧性，只能是$x = y$，因此$f$是单射

    综上$f$是双射，于是存在逆函数$f^(-1): [f(a), f(b)] -> [a, b]$，任取$f(a) <= f(x) < f(y) <= f(b)$
    - 如果$f^(-1)(f(x)) > f^(-1)(f(y))$，即$x > y$，由于$f$是严格单调递增的，那么$f(x) > f(y)$，矛盾
    - 如果$f^(-1)(f(x)) = f^(-1)(f(y))$，即$x = y$，于是$f(x) = f(y)$，矛盾
    - 由实数的三歧性，只能是$f^(-1)(f(x)) < f^(-1)(f(y))$，因此$f^(-1)$是严格单调递增的

    接下来证明逆函数也是连续的，由于$f$是连续的，那么
    $
        forall x_0 in [a, b], forall epsilon in RR^+, exists delta in RR^+, forall x in {x in [a, b]: 0 < abs(x - x_0) < delta}, abs(f(x) - f(x_0)) <= epsilon
    $利用恒等式$f^(-1)(f(x)) = x$进行代换易证连续

    如果连续性的条件丢掉，则不成立，考虑函数
    $
        f(x) = cases(x &\, a <= x <= (a+b)/2, x + (a+b)/2 &\, (a+b)/2 < x <= b)
    $该函数严格单调递增但是不连续，有最大值$f(b) = (a+3b)/2$和最小值$f(a) = a$，但是$f: [a, b] -> [f(a), f(b)]$不是满射，$f$在$[a, b]$下的像是$[a, (a+b)/2] union (a+b, (a+3b)/2]$，如果把$f$限制在像上就可以是满射了

    总而言之，严格单调保障了单射性，只需要限制值域为像就可以达到满射；连续性只是额外保障了像是一个闭区间$[f(a), f(b)]$，这会更加方便

    如果$f$是一个连续的严格单调递减函数，那么$f^(-1)$也是连续的严格单调递减函数
]

#problem[这里有一个在所有有理数点上都不连续，但是在所有无理数点上都连续的函数.
    由于有理数是可数的，便有双射$q:NN->QQ$，于是$QQ = {q(0),q(1),...}$
    ，定义一个函数$g:QQ->RR, g(q(n)) = 2^(-n)$，由于$sum_(n=0)^oo 2^(-n)$是绝对收敛的，那么$sum_(r in QQ)g(r)$也是绝对收敛的，现在定义一个函数$f:RR->RR$为
    $
        f(x) := sum_(r in QQ; q < x)g(r)
    $由于$sum_(r in QQ)g(r)$是绝对收敛的，那么$f$在$RR$上都是良定义的

    + 证明$f$是严格单调递增的
    + 证明对任意$r in QQ$，$f$在$r$上不连续
    + 证明对任意$x in RR without QQ$，$f$在$x$上连续
]
#proof[

    + 任选$x, y in RR$且$x < y$，判断单调性即判断下列式子与$0$的序
        $
            f(y) - f(x) = sum_(r in QQ: r < y) g(r) - sum_(r in QQ: r < x)g(r)
        $由于有理数的稠密性，存在$q_0 in QQ$且$x <= q_0 < y$那么集合${r in QQ: x<= r < y}$一定非空，所以就有
        $
            f(y) - f(x) = sum_(r in QQ: x <= r < y)g(r) != 0
        $由于$forall r in QQ, g(r) > 0$，所以
        $
            f(y) - f(x) > 0 => f(y) > f(x)
        $所以$f$是严格单调递增的
    + 任选$r in QQ$满足$r = q(n), n in NN$，对于任意$x > r$有
        $
            f(x) - f(r) = sum_(q(m) < x)2^(-m) - sum_(q(m) < r)2^(-m)
        $由于这两个级数都是收敛的，那么
        $
            f(x) - f(r) = sum_(q(n) <= q(m) < x)2^(-m)\
        $由于$q:NN->QQ$是单射，那么$q(n) = q(m) => n = m$，于是
        $
            f(x) - f(r) = 2^(-n) + sum_(q(n) < q(m) < x)2^(-m)
        $由于$f$单调递增，所以$f(x) - f(r) > 0$且$f$非负，那么就有
        $
            f(x) - f(r) >= 2^(-n)
        $接下来定义序列$(r + 1/t)_(t=1)^oo$，易知$t->oo, (r+1/t)->r$，那么对于序列$(f(r+1/t))_(t=1)^oo$来说，有
        $
            forall t in ZZ^+, f(r+1/t) > f(r) => f(r+1/t) - f(r) > 2^(-n)
        $这说明序列$(f(r+1/t))_(t=1)^oo$和常数序列$(f(r))_(t=1)^oo$总无法$epsilon$-接近，于是$lim_(t->oo)f(r+1/t) != lim_(t->oo)f(r)$，说明$f$在任意有理数上都不连续

    + 定义新函数
        $
            f_n (x) := sum_(r in QQ: r< x, g(r) >= 2^(-n)) g(r) = sum_(q(m) < x, 2^(-m) > 2^(-n)) 2^(-m)
        $由于$n,m in NN$且$2^(-n)$单调递减，那么${m in NN: 2^(-m) > 2^(-n)}$总是有限的，于是对于任意$n in NN, f_n$实际上是一个有限和，每一项是
        $
            h_m (x) = cases(2^(-m) &\, x > q(m), 0 &\, x <= q(m))
        $整个函数为
        $
            f_n (x) = sum_(m=0)^n h_m (x)
        $固定$m$，对于每一个函数$h_m$来说，在$x = q(m)$处发生跳跃，任选$x_0 in RR without QQ$，那么$x_0 != q(m)$，令距离为
        $
            d := abs(x_0 - q(m))
        $取$delta = d/2$，当$0 < abs(x - x_0) < delta$时，$x$与$x_0$总是在$q(m)$的同一侧，那么一定有
        $
            abs(h_m (x) - h_m (x_0)) = 0
        $于是任意$h_m$是连续的，$f_n$是$h_m$的有限和，因此$f_n$在无理数上是连续的

        接下来考查$f$与$f_n$的关系，对于任意$x in RR$，有
        $
            f(x) - f_n (x) = sum_(q(m) < x, g(q(m)) < 2^(-n)) 2^(-m) > 0
        $对于给定的$x$和$n$，小于$x$的$q(m)$有无穷多个，在此基础上大于给定$n$的$m$也是无穷多个，所以下列集合
        $
            {m in NN: q(m) < x, 2^(-m) < 2^(-n)}
        $是$NN$的无穷子集，于是
        $
            abs(f(x) - f_n (x)) <= sum_(m=n+1)^oo 2^(-m) = 2^(-n)
        $

        由于$n->oo, 2^(-n) -> 0$，那么任选$epsilon/3 in RR^+$，存在$N >= 0, forall n >= N, 2^(-n) <= epsilon /3$，于是
        $
            abs(f(x) - f_n (x)) <= 2^(-n) <= epsilon/3\
            abs(f(x_0) - f_n (x_0)) <= 2^(-n) <= epsilon/3\
        $

        任选$x_0 in RR without QQ$，由于$f_n$在无理数上连续，那么就有
        $
            exists delta in RR^+, forall x in {x in RR: 0< abs(x - x_0) < delta}, abs(f_n (x) - f_n (x_0)) <= epsilon/3
        $ 所以就有
        $
            abs(f(x) - f(x_0)) <= abs(f(x) - f_n (x)) + abs(f_n (x) - f_n (x_0)) + abs(f_n (x_0) - f(x_0)) <= epsilon
        $于是$f$在无理数上连续
]

== 一致连续性

#definition[一致连续][
    $X subset.eq RR, f:X->RR$是一个函数，称$f$是一致连续的，当且仅当
    $
        forall epsilon in RR^+, exists delta in RR^+, forall x, y in X, abs(x - y) <= delta, abs(f(x) - f(y)) <= epsilon
    $
]

#tip-block[
    一致连续说明函数值的连续性不会越来越“稀疏”
]

#definition[等价序列][
    $m in ZZ$，$(a_n)_(n=m)^oo, (b_n)_(n=m)^oo$是两个实数序列，称两个序列等价当且仅当
    $
        forall epsilon in RR^+, exists N >= m, forall n >= N, abs(a_n - b_n) <= epsilon
    $

    注意这个定义并不要求两个序列是柯西的
]

#lemma[等价序列之差的极限为$0$][
    $(a_n)_(n=1)^oo, (b_n)_(n=1)^oo$是两个实数序列，这两个序列等价当且仅当$lim_(n->oo)(a_n - b_n) = 0$
]<lemma:eq-seq-minus-0>
#proof[
    + $=>$\
        如果两个序列等价，那么有
        $
            forall epsilon in RR^+, exists N >= 1, forall n >= N, abs(a_n - b_n) <= epsilon
        $可以写为
        $
            forall epsilon in RR^+, exists N >= 1, forall n >= N, abs((a_n - b_n) - 0) <= epsilon
        $这说明序列$(a_n - b_n)_(n=1)^oo$收敛到$0$
    + $arrow.double.l$\
        如果$lim_(n->oo)a_n - b_n = 0$，那么有
        $
            forall epsilon in RR^+, exists N >= 1, forall n >= N, abs((a_n - b_n) - 0) <= epsilon => abs(a_n - b_n) <= epsilon
        $这说明$(a_n)_(n=1)^oo$和$(b_n)_(n=1)^oo$等价
]

#proposition[一致连续的序列表述][
    $X subset.eq RR, f:XX->RR$是一个函数，下列两个命题等价：
    + $f$在$X$上一致连续
    + $(x_n)_(n=0)^oo, (y_n)_(n=0)^oo subset.eq X$是一对等价序列，那么$(f(x_n))_(n=0)^oo, (f(y_n))_(n=0)^oo$也是一对等价序列
]<proposition:equivalent-formulation-for-uniform-continuous>
#proof[
    + 极限命题$=>$序列命题\
        如果$f$在$X$上一致连续，那么就有
        $
            forall epsilon in RR^+, exists delta in RR^+, forall x, y in X, abs(x - y) <= delta => abs(f(x) - f(y)) <= epsilon
        $序列命题中称这两个序列等价，那么对于给定的$delta$就有
        $
            exists N >=0, forall n >= N, abs(x_n - y_n) <= delta
        $由极限命题可知任意$x, y in X$满足$abs(x - y) <= delta$都满足$abs(f(x) - f(y)) <= epsilon$，特别的，对于$forall n >= N, x_n, y_n$也是成立的，那么就有
        $
            abs(f(x_n) - f(y_n)) <= epsilon
        $由于$epsilon$是任选的，这说明$(f(x_n))_(n=0)^oo, (f(y_n))_(n=0)^oo$是等价的
    + 序列命题$=>$极限命题\
        假设在序列命题成立的前提下，$f$在$X$上不一致连续，那么
        $
            exists epsilon in RR^+, forall delta in RR^+, forall x, y in X, abs(x - y) <= delta => abs(f(x) - f(y)) > epsilon
        $对任意正整数$n$，令$delta = 1/n, x_n, y_n in X$，使之满足
        $
            abs(x_n - y_n) <= 1/n
        $那么就有
        $
            abs(x_n - y_n) <= 1/n => abs(f(x_n) - f(y_n)) > epsilon
        $这和序列命题矛盾，所以$f$不可能是不一致连续的
]

#tip-block[
    一致连续的函数可以把一对等价序列映射为另一对等价序列
]

#proposition[一致连续函数把柯西序列映射为另一个柯西序列][
    $X subset.eq RR, f:X->RR$是一个一致连续的函数，$(x_n)_(n=0)^oo subset.eq X$是一个柯西序列，那么$(f(x_n))_(n=0)^oo$也是一个柯西序列
]<proposition:uniform-continuous-func-map-cauchy-to-cauchy>
#proof[
    由于$f$在$X$上一致连续，那么
    $
        forall epsilon in RR^+, exists delta in RR^+, forall x, y in X, abs(x - y) <= delta => abs(f(x) - f(y)) <= epsilon
    $由于$(x_n)_(n=0)^oo$是一个柯西序列，那么对于给定的正实数$delta$就有
    $
        exists N >= 0, forall j,k>=N, abs(x_j - x_k) <= delta
    $那么当$j,k >= N$时$abs(f(x_j) - f(x_k)) <= epsilon$
    $
        forall epsilon in RR^+, exists N >= 0, forall j, k >= N, abs(f(x_j) - f(x_k)) <= epsilon
    $这说明$(f(x_n))_(n=0)^oo$是柯西序列
]

#corollary[
    $X subset.eq RR, f:X->RR$是一致连续函数，$x_0 in overline(X)$，那么以下极限
    $
        lim_(x->x_0;x in X)f(x)
    $存在
]<corollary:from-map-cauchy-to-cauchy>
#proof[
    由于$x_0 in overline(X)$，那么根据@lemma:lim-lang-for-closure 可知存在序列$(x_n)_(n=0)^oo subset.eq X$收敛到$x_0$，那么$(x_n)_(n=0)^oo$是一个柯西序列，由@proposition:uniform-continuous-func-map-cauchy-to-cauchy 可知$(f(x_n))_(n=0)^oo$也是柯西序列，那么极限$lim_(x->x_0;x in X)f(x)$一定收敛
]

#proposition[一致连续函数将有界集映射为有界集][
    $X subset.eq RR, f:X->RR$是一致连续函数，$E subset.eq X$且是一个有界集，那么$f(E)$也是有界的
]<proposition:uniform-continuous-func-map-bounded-to-bounded>
#proof[
    假设$f(E)$不是有界的，那么
    $
        forall M in RR^+, exists x in E, abs(f(x)) >= M
    $
    对任意自然数$n$定义集合
    $
        A_n := {x in E: abs(f(x)) >= n}
    $由于$f(E)$不是有界的，那么任意$A_n$都是非空的，定义序列$(x_n)_(n=0)^oo$为
    $
        x_n in A_n
    $由@thm:bolzano-Weierstrass 可知$(x_n)_(n=0)^oo$一定存在一个子序列$(x_(n_j))_(n=0)^oo$收敛到$L in RR$，由于$f$是$X$上的一致连续函数，那么由@proposition:uniform-continuous-func-map-cauchy-to-cauchy 可知$(f(x_(n_j)))_(j=0)^oo$一定收敛

    然而根据$A_n$的定义，就有
    $
        forall j in NN, x_(n_j) in A_(n_j) => abs(f(n_j)) >= n_j >= j
    $这意味这序列$(f(x_(n_j)))_(j=0)^oo$发散，矛盾，所以$f(E)$也一定是有界集合
]

#theorem[闭区间上的连续函数是一致连续函数][
    $a, b in RR, a < b, f:[a, b]->RR$是$[a, b]$上的连续函数，那么$f$也是一致连续函数
]
#proof[
    假设$f$不是一致连续的，那么由@proposition:uniform-continuous-func-map-cauchy-to-cauchy 可知，存在一对等价的序列$(x_n)_(n=0)^oo, (y_n)_(n=0)^oo subset.eq [a, b]$使得$(f(x_n))_(n=0)^oo, (f(y_n))_(n=0)^oo$不是等价序列

    给定$epsilon in RR^+$，定义集合
    $
        E := {n in NN: abs(f(x_n) - f(y_n)) > epsilon}
    $由于$(f(x_n))_(n=0)^oo$和$(f(y_n))_(n=0)^oo$不是一对等价序列，那么
    $
        forall N >= 0, exists n >= N, abs(f(x_n) - f(y_n)) > epsilon
    $这说明$E$是一个无穷集合，进而$E$是自然数集的无穷子集，存在一个单调递增的双射$NN->E, j|->n_j$，于是
    $
        forall j in NN, abs(f(x_(n_j)) - f(y_(n_j))) > epsilon
    $同时，$(x_(n_j))_(j=0)^oo$是$[a, b]$上的序列，由@theorem:heine-borel-on-RR-line 可知存在一个子序列$(x_(n_(j_k)))_(k=0)^oo$收敛到$L in [a, b]$，由于$f$在$[a, b]$上连续，那么有
    $
        lim_(k->oo)f(x_(n_(j_k))) = f(L)
    $
    由于$(x_n)_(n=0)^oo, (y_n)_(n=0)^oo$是一对等价序列，那么由@lemma:eq-seq-minus-0 就有
    $
        lim_(n->oo)x_n - y_n = 0
    $
    注意到$(x_(n_(j_k)))_(k=0)^oo$是$(x_n)_(n=0)^oo$的一个子序列，$(y_(n_(j_k)))_(k=0)^oo$是$(y_n)_(n=0)^oo$的一个子序列，根据@lem:relation-lim-subseq 可知任意子序列也收敛到相同的值，那么就有
    $
        lim_(k->oo)x_(n_(j_k)) - y_(n_(j_k)) = 0
    $所以
    $
        lim_(k->oo)y_(n_(j_k)) = L
    $于是
    $
        lim_(k->oo)f(y_(n_(j_k))) = f(L)
    $那么就有
    $
        lim_(k->oo)f(x_(n_(j_k))) - f(y_(n_(j_k))) = 0
    $但是前面的结果说明$(f(x_(n_j)))_(j=0)$和$(f(y_(n_j)))_(j=0)^oo$不是等价序列，所以不会收敛到相同的值，那么它们的子序列也不可能收敛到相同的值，所以子序列不可能是等价序列，矛盾

    综上，$f$不可能不是一致连续的
]

#problem[证明@lemma:eq-seq-minus-0][见前]
#problem[证明@proposition:equivalent-formulation-for-uniform-continuous][见前]
#problem[证明@proposition:uniform-continuous-func-map-cauchy-to-cauchy][见前]
#problem[证明@corollary:from-map-cauchy-to-cauchy][见前]
#problem[证明@proposition:uniform-continuous-func-map-bounded-to-bounded][见前]
#problem[$X, Y, Z subset.eq RR$，令$f:X->Y, g:Y->Z$是个各自定义域上的一致连续函数，证明$g compose f: X->Z$是$X$上的一致连续函数]
#proof[
    函数$f:X->f(X)$仍然是一致连续的，函数$g:f(X) ->Z$也是一致连续的

    任取$X$中的一对等价序列$(x_n)_(n=0)^oo, (y_n)_(n=0)^oo$，由于$f:X->f(X)$是一致连续函数，那么序列$(f(x_n))_(n=0)^oo$和$(f(y_n))_(n=0)^oo$是一对$f(X)$中的等价序列

    由于函数$g|_(f(X)): f(X) -> Z$是一个一致连续函数，那么$(g(f(x_n)))_(n=0)^oo$和$(g(f(y_n)))_(n=0)^oo$也是一对等价序列，即$((g compose f)(x_n))_(n=0)^oo$和$((g compose f)(y_n))_(n=0)^oo$是等价序列

    所以$g compose f: X-> Z$是一致连续函数

]

== 无穷处的极限

#definition[无穷黏附点][
    $X subset.eq RR$，称
    + $+oo$黏附于$X$，当且仅当$forall M in RR, exists x in X, x > M$
    + $-oo$黏附于$X$，当且仅当$forall M in RR, exists x in X, x < M$

    或称
    + $+oo in overline(X) <=> sup(X) = +oo$
    + $-oo in overline(X) <=> inf(X) = -oo$
]

#definition[无穷处的极限][
    $X subset.eq RR, +oo in overline(X), f:X->RR$是一个函数，称$f(x)$在$X$中沿着$x->+oo$收敛到$L$，当且仅当
    $
        forall epsilon in RR^+, exists M in RR, forall x in {x in X: x > M}, abs(f(x) - L) <= epsilon
    $记作
    $
        lim_(x->oo;x in X)f(x) = L
    $
    在$-oo$处的收敛情况同理
]

#problem[
    $(a_n)_(n=0)^oo$是一个实数序列，$a_n$可以看作函数$a_n:NN->RR$，证明
    $
        lim_(n->+oo; n in NN)a_n = lim_(n->oo)a_n
    $也即无穷处的极限定义和无穷序列极限的定义是兼容的
]
#proof[
    + 无穷处的极限$=>$序列的极限\
        如果极限$lim_(n->+oo;n in NN)a_n$存在，令其为$L$，对于任意的$epsilon in RR^+$，就有
        $
            exists M in RR, forall n in {n in NN:n>M}, abs(a_n - L) <= epsilon
        $取$N = max(0, ceil(M))$，那么就有
        $
            forall n >= N, abs(a_n - L) <= epsilon
        $这说明序列$(a_n)_(n=0)^oo$收敛且极限为$L$，于是就有
        $
            lim_(n->oo)a_n = L
        $
    + 序列的极限$=>$无穷处的极限\
        如果极限$lim_(n->oo)a_n$存在，令其为$L$，那么对于任意的$epsilon in RR^+$就有
        $
            exists N >= 0, forall n >= N, abs(a_n - L) <= epsilon
        $取$M = N - 1$，那么$n > M => n > N - 1 => n >= N$，所以就有
        $
            forall n in {n in NN: n > M}, abs(a_n - L) <= epsilon
        $这说明无穷处的极限存在且
        $
            lim_(n->+oo; n in NN)a_n = L
        $
    于是，无穷处的极限的定义和序列的极限的定义是兼容的
]
#pagebreak()

#import "@preview/theorion:0.6.0": *
#import cosmos.fancy: *
#import "../../utils/symbols.typ": *
= 黎曼积分

== 分割

#definition[联通(Connected)][
    $X subset.eq RR$，称$X$是联通的，当且仅当
    + $X != emptyset$
    + $x, y in X, x < y => [x, y] subset.eq X$
]
#tip-block[
    + 多个分割的区间的并显然不联通了，如
        $
            X = [-2, 0] union [1, 3]
        $区间$[-1, 2]$不是$X$的子集，这个区间横跨了左右两个部分
    + $X = RR$是联通的
    + $X = {3}$总是联通的，因为无法找到$x, y in {3}, x < y$，空真
]

#lemma[有界区间的等价命题][
    $X subset.eq RR, X != emptyset$，下列两个命题逻辑等价
    + $X$是有界的，且是联通的
    + $X$是有界区间
]<lemma:bounded-interval-eq-proposition>
#proof[
    + $1=>2$\
        由于$X$是有界的、且$X != emptyset$，那么存在实数上下界
        $
            a := inf(X), b:= sup(X)
        $那么$X subset.eq [a, b]$，由于$X$是联通的，那么$X$是区间，进而是有界区间
    + $2=>1$\
        有界区间是有界的，又因为是区间，所以有
        $
            forall x, y in X, x < y => [x, y] subset.eq X
        $所以$X$是联通的
]

#corollary[有界区间对交封闭][
    $I, J$都是有界区间，那么$I inter J$也是有界区间
]<corollary:bounded-interval-closed-under-inter>
#proof[
    由于$I, J$都是有界区间，那么也都是有界的、联通的。
    取
    $
        inf(I) = a, sup(I) = b\
        inf(J) = a', sup(J) = b'
    $所以有
    $
        x in I inter J => x in I and x in J => max(a, a') <= x <= max(b, b')
    $所以$I inter J$也是有界的

    由于
    $
        forall x, y in I, x < y=> [x, y] subset.eq I\
        forall x, y in J, x < y=> [x, y] subset.eq J
    $那么
    $
        forall x, y in I inter J, x <y & => x,y in I and x, y in J \
                                       & => [x, y] subset.eq I and [x, y] subset.eq J \
                                       & => [x, y] subset.eq (I inter J)
    $所以$I inter J$是联通的，进而$I inter J$是有界区间
]

#definition[有界区间的长度][
    $I$是有界区间，定义$I$的长度为
    + $a, b in RR, a < b, I = [a, b], (a, b), [a, b), (a, b]$时，$abs(I) := b - a$
    + $a in RR, I = {a}, emptyset$时，$abs(I) := 0$

    注意这里没有定义$(a, +oo)$一类区间的长度，因为现在只考虑有界区间，而$(a, +oo)$一类的区间是无界的
]

#definition[分割][
    $I$是有界区间，$I$的分割被定义为$I$的幂集的有限子集，记作$parti$，满足
    + $forall J in parti, J$是有界区间
    + $forall x in I, exists! J in parti, x in J$

    直观看：将一个有界区间$I$分割为了有限个小区间，每个点恰属于一个小区间
]

#theorem[长度是有限可加的][
    $I$是有界区间，$n in NN$，令$parti$是$I$的分割且基数为$n$，那么有
    $
        abs(I) = sum_(J in parti) abs(J)
    $
]<theorem:length-finite-add>
#proof[
    对$n$进行归纳，当$n=0$时，$parti = emptyset$，说明$I = emptyset$，因为只有空集的分割为空集，自然成立；当$n=1$时，$parti = {I}$，分割的基数为$1$的话，唯一的分法是整个集合

    现在归纳性的假设在$n$时成立，接下俩证明$n+1$的情况，如果$I = emptyset$或$I$为单点集，那么总有$abs(I) = 0$，显然成立

    所以$I$是$(a, b), [a, b), (a, b], [a, b]$之一的形式，先考虑$b in I$的情况，也即$I = (a, b] or I = [a, b]$

    那么存在$K in parti$使得$b in K$，由于$K subset.eq I$，那么存在$c in [a, b]$使得$K$有着如下形式
    $
        K & = (c, b] \
        K & = [c, b] \
        c & = b => K = {b} \
        c & = a => K = {a} \
    $这说明集合$I without K$有着如下形式
    $
        I without K & = (a, c] \
        I without K & = (a, c) \
        I without K & = (a, b] \
        I without K & = (a, b] \
    $在各种对应的形式组合下总有
    $
        abs(I) = abs(K) + abs(I without K)
    $由于分割中，原区间的每一个点只属于一个小区间，那么有
    $
        abs(I without K) & = sum_(J in parti without {K}) abs(J) \
                         & = sum_(J in parti) abs(J) - abs(K)
    $所以有
    $
        sum_(J in parti) abs(J) & = abs(K) + abs(I without K) \
                                & = abs(K) + abs(I) - abs(K) \
                                & = abs(I)
    $成立

    如果$b != I$，那么$I = [a, b) or I = (a, b)$，类似的也能得到相同的结果
]

#definition[更细(Finer)的分割和更粗(Coarser)的分割][
    $I$是有界区间，令$parti, parti'$是$I$的两个分割，称$parti'$比$parti$更细，当且仅当
    $
        forall J' in parti', exists J in parti, J' subset.eq J
    $

    注意这里的两个分割是针对同一个有界区间
]

#definition[公共加细(Common refinement)][
    $I$是一个有界区间，令$parti, parti'$是$I$的两个分割，定义$parti$和$parti'$的共同加细为集合
    $
        parti common parti' := {J inter J': J in parti, J' in parti'}
    $
]

#lemma[公共加细比原来更细][
    $I$是一个有界区间，令$parti, parti'$是$I$的两个分割，那么$parti common parti'$也是一个分割，且比$parti, parti'$更细
]<lemma:common-finer>
#proof[

    令公共加细为集合
    $
        P := parti common parti' = {K: J in parti, J' in parti', K = J inter J'}
    $由@corollary:bounded-interval-closed-under-inter 可知$P$中的任意元素也都是有界区间

    任取$x in I$，那么
    $
        & exists! J in parti, x in J \
        & exists! J' in parti', x in J' \
        & => x in J inter J'
    $由于$J inter J' in P$，那么$exists K in P, x in K$，现在证明这样的$K$是唯一的，假设存在$K_1, K_2 in P, K_1 != K_2, x in K_1 and x in K_2$，那么有
    $
        & x in K_1 inter K_2 \
        & exists J_1 in parti, J'_1 in parti', K_1 = J_1 inter J'_1 \
        & exists J_2 in parti, J'_2 in parti', K_2 = J_2 inter J'_2
    $于是
    $
        x in J_1 inter J'_1 inter J_2 inter J'_2
    $这说明$x$同时属于$parti$中的两个不同元素中，矛盾，所以这样的$K$是唯一的，也因此，$P = parti common parti'$也是一个分割

    接下来证明分割$P$比$parti, parti'$都更细，任选$K in P$，那么
    $
        exists J in parti, J' in parti', K = J inter J' => K subset.eq J and K subset.eq J'
    $所以$P$是比$parti, parti'$都更细的分割
]

#problem[证明@lemma:bounded-interval-eq-proposition][见前]
#problem[证明@corollary:bounded-interval-closed-under-inter][见前]
#problem[$I$是有界区间，形式为$I = (a, b)$或$I = [a, b)$，其中$a, b in RR, a < b$，令$I_1,...,I_n$是$I$的分割，证明该分割内存在一个区间$I_j$是$(c, b)$或$[c, b)$的形式，其中$a <= c <= b$]
#proof[
    假设$I_j$不是上述形式，那么$I_j$为$(c, b]$或$[c, b]$，那么$b in I_j$，但是$b in.not I$，这和分割的定义矛盾，所以$I_j$一定是$(c, b)$或$[c, b)$的形式
]
#problem[证明@lemma:common-finer][见前]

== 分段常数函数

#definition[常数函数][
    $X subset.eq RR, E subset.eq X, f:X->RR$是函数，称
    + $f$为常数函数，当且仅当$exists c in RR, forall x in X, f(x) = c$
    + $f$在$E$上的限制$f|_E$为常数函数，当且仅当$exists c in RR, forall x in E, f(x) = E$，记$f$在$E$上的常数值为$E$

    $E = emptyset$时，任意实数都是$f$在$E$上的常数值
]

#definition[分段常数函数I][
    $I$是有界区间，$f:I->RR$是函数，$parti$是$I$的分割，称$f$是相对于$parti$的分段常数函数，当且仅当$forall J in parti, f$在$J$上是常数函数
]

#definition[分段常数函数II][
    $I$是有界区间，$f:I->RR$是函数，称$f$是$I$上的分段常数函数，当且仅当存在$I$的分割$parti$使得$f$是相对于$parti$的分段函数
]

#lemma[更细的分割上也是分段常数函数][
    $I$是有界区间，$parti, parti'$是$I$的两个不同分割，且$parti'$比$parti$更细，如果$f$是相对于$parti$的分段常数函数，那么$f$也是相对于$parti'$的分段常数函数
]<lemma:finer-part-also-constant>
#proof[

    由于$parti$是$I$的一个分割，那么任意$J in parti$都不是空集，另外由于$f$是相对于$parti$的分段常数函数，那么就有
    $
        forall J in parti, f(J) = {c_J}, c_J in RR
    $由于$parti'$是比$parti$更细的分割，那么
    $
        forall J' in parti', exists J in parti, J' subset.eq J
    $由于$parti'$也是$I$的分割，那么所有$J' in parti'$都不是空集，于是
    $
        f(J') subset.eq f(J) = {c_J} and f(J') != emptyset => f(J') = {c_J}
    $所以$f$也是相对于$parti'$的分段常数函数
]

#lemma[分段常数函数对代数操作封闭][
    $I$是有界区间，$f:I->RR, g:I->RR$是$I$上的分段常数函数，那么函数
    - $f + g, f - g, max(f, g), f g$都是分段常数函数
    - 如果$g$在$I$上非零，那么$f\/g$也是分段常数函数
]<lemma:piece-const-func-alg>
#proof[
    由于$f, g$是$I$上的分段常数函数，那么分别存在分割$parti, parti'$使得$f, g$在$J in parti, J' in parti'$上是常数函数，取公共加细
    $
        parti_c = parti common parti'
    $由@lemma:common-finer 可知$parti_c$比$parti, parti'$更细，再由@lemma:finer-part-also-constant 可知$f, g$在同一个$parti_c$上都是分段常数函数，那么就有
    $
        forall J in parti_c, f(J) = {c}, g(J) = {b}, c, b in RR
    $

    对于函数$f+g$就有
    $
        forall J in parti_c, forall j in J, (f+g)(j) = f(j) + g(j) = c + b => (f+g)(J) = {c + b}
    $所以$f+g$是相对于$parti_c$的分段常数函数

    对于函数$f-g$就有
    $
        forall J in parti_c, forall j in J, (f-g)(j) = f(j) - g(j) = c - b => (f-g)(J) = {c - b}
    $所以$f - g$是相对于$parti_c$的分段常数函数

    对于函数$max(f, g)$就有
    $
        forall J in parti_c, forall j in J, max(f, g)(j) = max(f(j), g(j)) = max(c, b) => max(f, g)(J) = {max(c, b)}
    $所以$max(f, g)$是相对于$parti_c$的分段常数函数

    对于函数$f g$就有
    $
        forall J in parti_c, forall j in J, (f g)(j) = f(j)g(j) = c b => (f g)(J) = {c b}
    $所以$f g$是相对于$parti_c$的分段常数函数

    如果$g$在$I$上非零，那么$b != 0$，就有
    $
        forall J in parti_c forall j in J, (f/g)(j) = f(j)/g(j) = c/b => (f/g)(J) = {c/b}
    $所以$f\/g$是相对于$parti_c$的分段常数函数
]

#definition[分段常数积分I][
    $I$是有界区间，$parti$是$I$的分割，$f:I->RR$是相对于$parti$的分段常数函数，定义$f$相对于$parti$的分段常数积分为
    $
        p.c. integral_([parti]) f := sum_(J in parti) c_j abs(J)
    $其中$c_j$为$f$在$J$上的常数值
]

#tip-block[
    这个定义是一个暂时定义，类似于之前的形式极限$"LIM"$一样，不久后就会抛弃

    另外这个定义看起来有些危险，但还是安全的，比如
    - 万一是无穷级数，它收敛吗？
        一定收敛，因为分割本身是有一个有限集合，有限求和总收敛
    - 如果$J = emptyset$的话，$c_j$可以是任何值，这会导致不良定义吗？
        不会，因为区间的长度定义中，$abs(emptyset) = 0$，所以任何空集上的求和项直接变零
]

#proposition[分段常数函数积分是分割无关的][
    $I$是有界区间，$f:I->RR$是函数，$parti, parti'$是$I$的分割，且满足$f$相对于$parti, parti'$都是分段常数函数，那么有
    $
        p.c. integral_([parti]) f = p.c. integral_([parti']) f
    $
]<proposition:piece-const-indep-parti>
#proof[
    取$parti, parti'$的公共加细
    $
        parti_c := parti common parti'
    $由@lemma:common-finer 和 @lemma:finer-part-also-constant 可知$f$在$parti_c$上也是分段连续函数，而且$parti_c$比$parti$更细，那么
    $
        forall J in parti, J = union.big_(J_c in parti_c and J_c subset.eq J) J_c
    $由@theorem:length-finite-add 就有
    $
        abs(J) = sum_(J_c in parti_c and J_c subset.eq J) abs(J_c)
    $由于$J_c subset.eq J$，那么$f(J_c) = f(J) = {c_J} => c_J_c = c_J$，所以就有
    $
        p.c. integral_([parti]) f & = sum_(J in parti) c_J abs(J) \
        & = sum_(J in parti) c_J sum_(J_c in parti_c and J_c subset.eq J) abs(J_c) = sum_(J_c in parti_c) c_J_c abs(J_c)\
        & = p.c integral_([parti_c]) f
    $同样的，对于$parti'$就有
    $
        p.c. integral_([parti']) f = p.c integral_([parti_c]) f
    $综上就有
    $
        p.c. integral_([parti']) f = p.c integral_([parti]) f
    $
]

#definition[分段常数积分II][
    $I$是有界区间，$f:I->RR$是分段常数函数，定义分段常数积分为
    $
        p.c. integral_I f := p.c. integral_([parti]) f
    $其中$parti$是$I$的一个分割，使得$f$在其上为分段常数函数
]

#theorem[分段常数积分法则][
    $I$是有界区间，$f:I->RR$和$g:I->RR$是分段常数函数
    + $p.c. integral_I (f+g) = p.c. integral_I f + p.c. integral_I g$
    + $forall c in RR, p.c. integral_I c f = c(p.c. integral_I f)$
    + $p.c. integral_I (f-g) = p.c. integral_I f - p.c. integral_I g$
    + $forall x in I, f(x) >= 0 => p.c. integral_I f >= 0$
    + $forall x in I, f(x) >= g(x) => p.c. integral_I f >= p.c. integral_I g$
    + $forall x in I, f(x) = c, c in RR => p.c. integral_I f = c abs(I)$
    + $I subset.eq J, F:J->RR$被定义为
        $
            F(x) = cases(f(x) &\, x in I, 0 &\, x in.not I)
        $那么$F$是$J$上的分段常数函数，且有$p.c. integral_J F = p.c. integral_I f$
    + ${J, K}$是$I$的分割，那么函数$f|_J:J->RR, f|_K:K->RR$分别是$J,K$上的分段常数函数，且有
        $
            p.c. integral_I f = p.c. integral_J f|_J + p.c. integral_K f|_K
        $
]<theorem:piece-const-func-integral>

#problem[证明@lemma:finer-part-also-constant][见前]
#problem[证明@lemma:piece-const-func-alg][见前]
#problem[证明@proposition:piece-const-indep-parti][见前]
#problem[证明@theorem:piece-const-func-integral]
#proof[
    由于$f, g$都是$I$上的分段常数函数，那么存在分割$parti, parti'$使得$f, g$是相对于$parti, parti'$的分段常数函数，令公共加细为$parti_c = parti common parti'$，那么就有
    $
        p.c. integral_I f = p.c. integral_([parti_c]) f \
        p.c. integral_I g = p.c. integral_([parti_c]) g \
    $而且有
    $
        forall J in parti_c, f(J) = {c_J}, g(J) = {b_J}, c_J, b_J in RR
    $

    #note-block[上面定义的记号是1\~6个命题公用的]

    + 对于函数$f+g:I->RR$有
        $
            p.c. integral_I (f+g) & = p.c. integral_([parti_c]) (f+g) \
            & = sum_(J in parti_c) (c_J + b_J)abs(J) = sum_(J in parti_c) c_J abs(J) + sum_(J in parti_c) b_J abs(J)\
            & = p.c. integral_([parti_c]) f + p.c. integral_([parti_c]) g\
            & = p.c. integral_I f + p.c. integral_I g
        $
    + 对于函数$c f$就有
        $
            p.c. integral_I c f & = p.c. integral_([parti_c]) c f \
            & = sum_(J in parti_c) c c_J abs(J) = c sum_(J in parti_c) c_J abs(J)\
            & = c (p.c. integral_I f)
        $
    + 由于$f - g = f + (-1)g$，那么由(1),(2)就有
        $
            p.c. integral_I (f - g) = p.c. integral_I f - p.c. integral_I g
        $
    + 由于$forall x in I, f(x) >= 0$，那么$forall J in parti_c, c_J >= 0$，此外有$abs(J) >= 0$，那么$c_J abs(J) >= 0$，于是有
        $
            p.c. integral_I f = sum_(J in parti_c) c_J abs(J) >= 0
        $
    + 由于$forall x in I, f(x) >= g(x) => f(x) - g(x) >=0$，那么由(3),(4)就有
        $
            p.c. integral_I (f - g) & = p.c. integral_I f - p.c. integral_I g >=0 \
                                    & => p.c. integral_I f >= p.c. integral_I g
        $
    + 由于$forall x in I, f(x) = c$，取$I$的分割$parti = {I}$，就有
        $
            p.c. integral_I f = sum_(J in parti) c_J abs(J) = c abs(I)
        $
    + 由函数$F$的定义，取$I$的分割$parti$，取$J$的分割为$parti' = parti union (J without I)$，$F$在$I$的限制上是一个相对于分割$parti$的分段常数函数，$F$在$J without I$的限制上是一个恒为$0$的常数函数，所以$F$是一个相对于$parti'$的分段常数函数，于是
        $
            p.c. integral_J F & = sum_(J in parti') c_J abs(J) \
                              & = sum_(J in parti) c_J abs(J) + 0 times abs(J without I) \
                              & = sum_(J in parti) c_J abs(J) = p.c. integral_I f
        $
    + 取$I$的分割$parti$，定义集合
        $
            & parti_J = {J inter T: forall T in parti} \
            & parti_K = {K inter T: forall T in parti} \
        $

        易知$f$在$J, K$上的限制分别是相对于$parti_J$和$parti_K$的分段常数函数，由于${J, K}$是$I$的一个分割，那么$parti_J union parti_K$也是$I$的一个分割，就有
        $
            p.c. integral_I f & = sum_(P in parti_J union parti_K) c_P abs(P) \
            & = sum_(P in parti_J) c_P abs(P) + sum_(P in parti_K) c_P abs(P)\
            & = p.c. integral_J f|_J + p.c. integral_K f|_K
        $
]

== 上黎曼积分与下黎曼积分

#definition[函数的主控][
    $f:I->RR, g:I->RR$，称
    + $f$是$g$的主控(Majorization)，当且仅当$forall x in I, f(x) >= g(x)$
    + $g$是$f$的次控(Minorizes)，当且仅当$forall x in I, g(x) <= f(x)$
]

#definition[上下黎曼积分][
    $f:I->RR$是有界区间$I$上的有界函数，定义
    + 上黎曼积分为
        $
            overline(integral)_I f := inf{ p.c. integral_I g : g "majorizes" f}
        $其中$g$是$I$上的分段常数函数
    + 下黎曼积分为
        $
            underline(integral)_I f := sup{p.c. integral_I g: g "minorizes" f}
        $其中$g$是$I$上的分段常数函数
]

#tip-block[
    这个定义形似上下极限点，上极限点是无穷个子序列上确界的下确界，上黎曼积分是主控于原函数的分段常数积分的下确界
]

#lemma[有界函数在有界区间上的上下黎曼积分是实数][
    $f:I->RR$是有界区间$I$上的有界函数，以$M in RR^+$为界，那么有
    $
        -M abs(I) <= underline(integral)_I f <= overline(integral)_I f <= M abs(I)
    $
]
#proof[
    取$g:I->RR, g(x) = M$，这是一个常数函数，也是$I$上的一个分段常数函数，且有
    $
        forall x in I, g(x) = M >= f(x)
    $所以$g$是$f$的主控，那么就有
    $
        overline(integral)_I f <= p.c. integral_I g = M abs(I)
    $类似的，取$g(x) = -M$会有
    $
        underline(integral)_I f >= p.c. integral_I g = -M abs(I)
    $任取分段连续函数$g, h$分别是$f$的主控和次控，那么就有
    $
        forall x in I, g(x) >= f(x) >= h(x)
    $所以
    $
        p.c. integral_I g >= p.c. integral_I h
    $在$h$上取上确界就有
    $
        p.c. integral_I g >= underline(integral)_I f
    $在$g$上取下确界就有
    $
        overline(integral)_I f >= underline(integral)_I f
    $
]

#definition[黎曼积分][
    $f:I->RR$是有界区间$I$上的有界函数，如果$underline(integral)_I f = overline(integral)_I f$，那么称$f$在$I$上是黎曼可积的，定义黎曼积分为
    $
        integral_I f := underline(integral)_I f = overline(integral)_I f
    $
]

#lemma[黎曼积分和分段常数积分一致(且更牛逼)][
    $f:I->RR$是有界区间$I$上的分段常数函数，那么$f$是黎曼可积的，且有
    $
        integral_I f = p.c. integral_I f
    $
]<lemma:riemann-consist-pc-func>
#proof[
    任选$f$的分段常数函数主控$g$，总有$forall x in I, g(x) >= f(x)$，所以
    $
        p.c. integral_I f <= p.c. integral_I g => overline(integral)_I f = p.c. integral_I f
    $类似的取$f$的分段常数函数次控，可得
    $
        underline(integral)_I f = p.c. integral_I f
    $所以$f$是黎曼可积的，且有
    $
        integral_I f = p.c. integral_I f
    $
]
#tip-block[
    + 这个引理说明黎曼积分和之前的分段常数积分是一致的，且泛用性更好，那么分段连续积分可以被抛弃了
    + 同时可以看到如果$I$为单元素集合或空集，$integral_I f = 0$
]

#definition[黎曼和][
    $f:I->RR$是有界区间$I$上的有界函数，令$parti$是$I$的分割，定义
    + 上黎曼和为
        $
            U(f, parti) := sum_(J in parti: J != emptyset) (sup_(x in J) f(x)) abs(J)
        $
    + 下黎曼和为
        $
            L(f, parti) := sum_(J in parti: J != emptyset) (inf_(x in J) f(x)) abs(J)
        $
]

#lemma[分段常数积分和上下黎曼和的关系][
    $f:I->RR$是有界区间$I$上的有界函数，$parti$是$I$的分割，$g$是$f$的主控且是相对于$parti$的分段常数函数，那么有
    $
        p.c. integral_I g >= U(f, parti)
    $$h$是$f$的次控且是相对于$parti$的分段常数函数，那么有
    $
        p.c. integral_I h <= L(f, parti)
    $
]<lemma:pc-func-relation-riemann-sum>
#proof[
    由于$g$是$f$的主控函数，且在$parti$上是分段常数函数，那么就有
    $
        forall J in parti, forall x in J, g(x) >= f(x)
    $令$g$在每个$J$上的常数值为$c_g_J$
    $
        forall x in J, c_g_J >= f(x) => c_g_J >= sup_(x in J)f(x)
    $所以
    $
        p.c. integral_I g = sum_(J in parti:J != emptyset) c_g_J abs(J) >= sum_(J in parti: J != emptyset) (sup_(x in J)f(x)) abs(J) = U(f, parti)
    $类似的也有
    $
        p.c. integral_I h <= L(f, parti)
    $
]

#proposition[上下黎曼积分和上下黎曼和的关系][
    $f:I->RR$是有界区间$I$上的有界函数，那么有
    $
        overline(integral)_I f = inf{U(f, parti): parti "is partition of I"}\
        underline(integral)_I f = sup{L(f, parti): parti "is partition of I"}
    $
]<proposition:riemann-integral-relation-riemann-sum>
#proof[
    任取$I$的分割$parti$，以及相对于$parti$的分段常数函数$g$，$g$是$f$的主控

    由@lemma:pc-func-relation-riemann-sum 可知
    $
        p.c. integral_I g >= U(f, parti)\
    $同时取下确界就有
    $
        overline(integral)_I f = inf{p.c. integral_I g: g "majorizes" f} >= inf{U(f, parti): parti "is partition of I"}
    $假设
    $
        overline(integral)_I f > inf{U(f, parti): parti "is partition of" I}
    $那么存在$parti'$使得
    $
        overline(integral)_I f > U(f, parti')
    $由于
    $
        U(f, parti') = sum_(J in parti')sup_(x in J)(f(x)) abs(J)
    $对任意$J in parti'$，令$M_J = sup_(x in J)(f(x))$，所以就有
    $
        overline(integral)_I f > sum_(J in parti')M_J abs(J)
    $令$m:I->RR$是相对于$parti'$的分段常数函数，定义为$forall J in parti', forall x in J, m(x) = M_J$，那么$m$是$f$的一个主控函数，于是就有
    $
        overline(integral)_I f > p.c. integral_I m
    $但是
    $
        overline(integral)_I f = inf{p.c. integral_I g: g "majorizes" f} <= integral_I m
    $矛盾，所以
    $
        overline(integral)_I f = inf{U(f, parti): parti "is partition of" I}
    $

    类似的，对于下黎曼积分有
    $
        underline(integral)_I f = sup{L(f, parti): parti "is partition of" I}
    $
]

#problem[$f:I->RR, g:I->RR, h:I->RR$，证明如果$f$是$g$的主控，$g$是$h$的主控，那么$f$也是$h$的主控；如果$f$和$g$互为主控，那么$f = g$]
#proof[
    + 由于$f$是$g$的主控，$g$是$h$的主控，那么有
        $
            forall x in I, f(x) >= g(x), g(x) >= h(x) => f(x) >= h(x)
        $那么$f$也是$h$的主控
    + 由于$f$和$g$互为主控，那么
        $
            forall x in I, f(x) >= g(x), f(x) <= g(x) => f(x) = g(x)
        $所以$f = g$
]

#problem[$f:I->RR, g:I->RR, h:I->RR$是函数，如果$f$是$g$的主控，那么$f+h$是否是$g+h$的主控，$f h$是否$g h$的主控；如果$c in RR$，那么$c f$是否是$c g$的主控]
#proof[
    由于$f$是$g$的主控，那么有
    $
        forall x in I, f(x) >= g(x)
    $
    + 对于$f+h$和$g+h$就有
        $
            forall x in I, f(x) >= g(x) => f(x) + h(x) >= g(x) + h(x) => (f+h)(x) >= (g+h)(x)
        $于是$f+h$是$g+h$的主控
    + 对于$f h$和$g h$，如果$forall x in I, h(x) >= 0$，那么有
        $
            forall x in I, f(x)h(x) >= g(x)h(x) => (f h)(x) >= (g h)(x)
        $此时$f h$是$g h$的主控，但是如果$exists x_0 in I, h(x) < 0$，就有
        $
            f(x_0) h(x_0) < g(x_0) h(x_0)
        $所以$f h$不总是$g h$的主控
    + 不妨将实数$c$看作常数函数$forall x in I, t(x) = c$，由(2)的结果可知，只有$c >= 0$时，$c f$才是$c g$的主控
]

#problem[证明@lemma:riemann-consist-pc-func][见前]

#problem[证明@lemma:pc-func-relation-riemann-sum][见前]

#problem[证明@proposition:riemann-integral-relation-riemann-sum][见前]

== 黎曼积分的性质

#theorem[黎曼积分定律][
    $I$是有界区间，$f:I->RR, g:I->RR$是$I$上的有界函数，$f, g$在$I$上是黎曼可积的，那么
    + $f+g$是黎曼可积的，且
        $
            integral_I (f + g) = integral_I f + integral_I g
        $
    + $c in RR$，$c f$也是黎曼可积的，且
        $
            integral_I (c f) = c integral_I f
        $
    + $f-g$是黎曼可积的，且
        $
            integral_I (f - g) = integral_I f - integral_I g
        $
    + 如果$forall x in I, f(x) >= 0$，那么
        $
            integral_I f >= 0
        $
    + 如果$forall x in I, f(x) >= g(x)$，那么
        $
            integral_I f >= integral_I g
        $
    + 如果$forall x in I, f(x) = c, c in RR$，那么$f$是黎曼可积的
        $
            integral_I f = c abs(I)
        $
    + 如果$I subset.eq J$且$J$是一个有界区间，函数$F:J->RR$被定义为
        $
            F(x) := cases(f(x)&\, x in I, 0 &\, x in.not I)
        $那么$F$也是黎曼可积的
        $
            integral_J F = integral_I f
        $
    + 如果${J, K}$是$I$的一个分割，$f|_J :J->RR$是$J$上的黎曼可积函数，$f|_K:K->RR$是$K$上的黎曼可积函数，那么
        $
            integral_I f = integral_J f|_J + integral_K f|_K
        $
]<theorem:riemann-integral-law>
#proof[
    + 取$I$的分割$parti$，那么对任意$J in parti$
        $
            inf_(x in J)f(x) + inf_(x in J)g(x)<= inf_(x in J)(f(x) + g(x)) <= sup_(x in J)(f(x) + g(x)) <= sup_(x in J)f(x) + sup_(x in J)g(x)
        $所以有
        $
            L(f, parti) + L(g parti) <= L(f+g, parti) <= U(f+g, parti) <= U(f, parti) + U(g, parti)
        $对左边取上确界，对右边取下确界
        $
            underline(integral)_I f + underline(integral)_I g <= underline(integral_I) (f+g)\
            overline(integral)_I f + overline(integral)_I g >= overline(integral_I) (f+g)\
        $由于$f, g$是黎曼可积的，那么
        $
            underline(integral)_I f = overline(integral)_I f = integral_I f\
            underline(integral)_I g = overline(integral)_I g = integral_I g
        $所以
        $
            integral_I f + integral_I g <= underline(integral_I) (f+g) <= overline(integral_I) (f+g) <= integral_I f + integral_I g
        $于是$f+g$的上下黎曼积分相等，所以也是黎曼可积的，有
        $
            integral_I (f+g) = integral_I f + integral_I g
        $
    + $c in RR$，$parti$是$I$的分割，
        - $c > 0$时
            $
                forall J in parti, c inf_(x in J)f(x) = inf_(x in J)(c f(x)) <= sup_(x in J)(c f(x)) = c sup_(x in J)f(x)
            $因此有
            $
                c L(f, parti) = L(c f, parti) <= U(c f, parti) = c U(f, parti)
            $对左边取上确界，对右边取下确界就有
            $
                c underline(integral)_I f = underline(integral)_I c f\
                c overline(integral)_I f = overline(integral)_I c f\
            $由于$f$是黎曼可积的，那么上下黎曼积分相等，就有
            $
                underline(integral)_I c f = overline(integral)_I c f
            $那么$c f$也是黎曼可积的，进而有
            $
                integral_I c f = c integral_I f
            $
        - $c = 0$时，$c f$为$I$上的常数函数，常数值为$0$，有
            $
                integral_I c f & = 0 times abs(J) = 0 \
                c integral_I f & = 0 times integral_I f = 0
            $
        - $c = -1$时，$c f = -f$，易知有$f + (-f)$为$I$上的常数函数，函数值为$0$，再由(1)
            $
                integral_I (-f + f) & = integral_I (-f) + integral_I f = 0 \
                                    & => integral_I (-f) = -integral_I f
            $
        - 任取$-c in RR^-$，那么$-c f = c (-f), c in RR^+$，由前面的证明易得结果
    + $f - g$可以看作$f + (-1)g$，由(1),(2)可知$f - g$黎曼可积，且有
        $
            integral_I (f - g) = integral_I f - integral_I g
        $
    + 由于$forall x in I, f(x) >= 0$，任取$I$的分割$parti$有
        $
            forall J in parti, 0 <= inf_(x in J)f(x) <= sup_(x in J)f(x)
        $由于$f$是黎曼可积的，于是有
        $
            0 <= L(f, parti) <= U(f, parti) => overline(integral)_I f = underline(integral)_I f = integral_I f >= 0
        $
    + 由于$forall x in I, f(x) >= g(x)$，那么$f(x) - g(x) >= 0$，由(3),(4)有
        $
            integral_I (f - g) = integral_I f - integral_I g >= 0 => integral_I f >= integral_I g
        $
    + $f$是$I$上的常数函数$forall x in I, f(x) = c, c in RR$，那么对$I$的分割$parti$，就有
        $
            forall J in parti, sup_(x in J)f(x) = inf_(x in J)f(x) = c
        $所以
        $
            sum_(J in parti) sup_(x in J)f(x) abs(J) = sum_(J in parti) inf_(x in J)f(x) abs(J) = c abs(I)
        $对任意分割均有这个结果，那么
        $
            overline(integral)_I f = underline(integral)_I f = integral_I f = c abs(I)
        $
    + 取$I$的分割$parti$，取$J without I$的分割$parti'$，令公共加细为$parti_c = parti common parti'$，由于$F$在$J without I$上恒为$0$，那么
        $
            U(F, parti_c) = U(f, parti)\
            L(F, parti_c) = L(f, parti)\
        $由于$f$是黎曼可积的，那么就有
        $
            U(F, parti_c) = U(f, parti) = L(F, parti_c) = L(f, parti)
        $所以就有
        $
            overline(integral)_J F = underline(integral)_J F
        $所以$F$也是黎曼可积的，进而有
        $
            integral_J F = integral_I f
        $
    + 由于${J, K}$是$I$的一个分割，那么函数$f:I->RR$可以写为
        $
            f(x) = cases(f|_J (x) &\, x in J, f|_K (x) &\, x in K)
        $定义函数
        $
            F_K (x) = cases(0 &\, x in J, f|_K (x) &\, x in K)\
            F_J (x) = cases(0 &\, x in K, f|_J (x) &\, x in J)\
        $易知$f = F_K + F_J$，由于$f$是黎曼可积的，那么$f$在$K, J$上的限制也是黎曼可积的，由(7)可知$F_K$和$F_J$也是黎曼可积的，再由(1)就有
        $
            integral_I f = integral_I (F_K + F_J) = integral_K f|_K + integral_J f|_J
        $
]

#theorem[最大最小操作保持黎曼可积性][
    $I$是有界区间，$f:I->RR, g:I->RR$是黎曼可积函数，那么$max(f, g), min(f, g)$也是黎曼可积函数
]<theorem:min-max-preserve-riemann-integral>
#proof[
    由于$f, g$都是黎曼可积函数，那么它们是有界的，进而函数$max(f, g)$也是有界的

    任取$epsilon in RR^+$，取$underline(f)$为$f$的次控函数且是分段常数函数，由下黎曼积分的定义就有
    $
        integral_I underline(f) >= underline(integral)_I f - epsilon = integral_I f - epsilon
    $类似的，取$underline(g)$为$g$的次控函数且是分段常数函数，也有
    $
        integral_I underline(g) >= underline(integral)_I g - epsilon = integral_I g - epsilon
    $接着取$overline(f)$为$f$的主控函数且是分段常数函数，由黎曼上积分的定义就有
    $
        integral_I overline(f) <= overline(integral)_I f + epsilon <= integral_I f + epsilon
    $类似的，取$overline(g)$为$g$的主控函数且是分段常数函数，也有
    $
        integral_I overline(g) <= overline(integral)_I g + epsilon <= integral_I g + epsilon
    $定义函数$h:I->RR$为
    $
        h(x) := (overline(f) - underline(f))(x) + (overline(g) - underline(g))(x)
    $那么就有
    $
        integral_I h &= integral_I overline(f) - underline(f) + overline(g) - underline(g) = integral_I overline(f) - f + f - underline(f) + overline(g) - g + g - underline(g)\
        &= integral_I overline(f) - f + integral_I f - underline(f) + integral_I overline(g) - g + integral_I g - underline(g) <= 4 epsilon
    $

    接下来证明$max(underline(f), underline(g))$是分段常数函数，$underline(f), underline(g)$分别是相对于$parti, parti'$的分段常数函数，取公共加细$parti_c = parti common parti'$，那么易知$max(underline(f), underline(g))$是相对于$parti_c$的分段常数函数，易知$max(underline(f), underline(g))$是$max(f, g)$的次控函数

    类似的，$max(overline(f), overline(g))$是分段常数函数，且是$max(f, g)$的主控函数，那么就有
    $
        integral_I max(underline(f), underline(g)) <= underline(integral)_I max(f, g) <= overline(integral)_I max(f, g) <= integral_I max(overline(f), overline(g))
    $于是就有
    $
        0 <= overline(integral)_I max(f, g) - underline(integral)_I max(f, g) <= integral_I max(overline(f), overline(g)) - max(underline(f), underline(g))
    $由于
    $
        overline(f)(x) = underline(f)(x) + (overline(f) - f)(x) <= underline(f)(x) + h(x)\
        overline(g)(x) = underline(g)(x) + (overline(g) - g)(x) <= underline(g)(x) + h(x)\
    $所以
    $
        max(overline(f)(x), overline(g)(x)) <= max(underline(f)(x), underline(g)(x)) + h(x)
    $于是就有
    $
        0<= overline(integral)_I max(f, g) - underline(integral)_I max(f, g) <= integral_I h(x) <= 4 epsilon
    $由于$epsilon$是任取的，这说明
    $
        overline(integral)_I max(f, g) - underline(integral)_I max(f, g) = 0=> overline(integral)_I max(f, g) = underline(integral)_I max(f, g)
    $这说明$max(f, g)$是黎曼可积函数，相似可证$min(f, g)$也是黎曼可积函数
]

#corollary[绝对值保持黎曼可积性][
    $I$是有界区间，$f:I->RR$是有界函数，$f$是黎曼可积的，那么正部$f_+ := max(f, 0)$和负部$f_- := min(f, 0)$也是黎曼可积的，$abs(f)$也是黎曼可积的
]<corollary:abs-preserve-riemann-integral>
#proof[
    由@theorem:min-max-preserve-riemann-integral 可知$f_+$和$f_-$是黎曼可积的，由@theorem:riemann-integral-law 可知黎曼可积函数对加法封闭，那么
    $
        abs(f) = f_+ - f_-
    $也是黎曼可积的
]

#theorem[乘法保持黎曼可积性][
    $I$是有界区间，$f:I->RR, g:I->RR$是黎曼可积的，$f g:I->RR$也是黎曼可积的
]<theorem:product-preserve-riemann-integral>
#proof[
    将$f, g$分为其正负部
    $
        f = f_+ + f_-\
        g = g_+ + g_-\
    $由@corollary:abs-preserve-riemann-integral 可知$f_+, f_-, g_+, g_-$都是黎曼可积的，那么
    $
        f g = f_+ g_+ + f_+ g_- + f_- g_+ + f_- g_-
    $现在需要证明每一个部分都是黎曼可积的，对于$f_+ g_+$一项来说，由于$f, g$都是有界的，那么存在$M_1, M_2 in RR^+$使得
    $
        0 <= f_+ (x) <= M_1 and 0 <= g_+ (x) <= M_2
    $对于任意的$epsilon in RR^+$，存在分段常数函数$underline(f_+), overline(f_+)$分别是$f_+$的次控和主控，但是$underline(f_+)$可能小于$0$，那么重新赋值$underline(f_+)$为$max(underline(f_+), 0)$

    不妨令$underline(f_+)$在分割$parti$上是分段常数函数，$parti$和另一个分割${{x in I: underline(f_+)(x) < 0}, {x in I: underline(f_+)(x) = 0}}$公共加细下$max(underline(f), 0)$也是一个分段常数函数，且也是$f$的次控函数，所以接下来使用的$underline(f_+)$总是大于等于零的；类似的，如果主控函数$overline(f_+)$大于$M_1$，可以重新赋值为$max(overline(f_+), M_1)$，总而言之就有
    $
        0 <= underline(f_+)(x) <= f_+ (x) <= overline(f_+)(x) <= M_1, forall x in I
    $所以有
    $
        integral_I overline(f_+) <= integral_I f_+ + epsilon\
        integral_I underline(f_+) >= integral_I f_+ - epsilon\
    $

    对$g_+$也进行类似操作，就有
    $
        integral_I overline(g_+) <= integral_I g_+ + epsilon\
        integral_I underline(g_+) >= integral_I g_+ - epsilon\
    $也有
    $
        0 <= underline(g_+)(x) <= g_+ (x) <= overline(g_+)(x) <= M_2, forall x in I
    $由于$overline(f_+ g_+)$是分段常数函数且是$f_+ g_+$的主控函数；$underline(f_+ g_+)$是分段常数函数且是$f_+ g_+$的次控函数，于是就有
    $
        0 <= overline(integral)_I f_+ g_+ - underline(integral)_I f_+ g_+<= integral_I overline(f_+ g_+) - underline(f_+ g_+)
    $由于
    $
        overline(f_+ g_+) - underline(f_+ g_+) &= overline(f_+ g_+) - underline(f_+ g_+) + overline(f_+) underline(g_+) - overline(f_+) underline(g_+)\
        &= overline(f_+)(overline(g_+) - underline(g_+)) + underline(g_+)(overline(f_+) - underline(f_+))
    $那么
    $
        (overline(f_+ g_+) - underline(f_+ g_+))(x) <= M_1 (overline(g_+) - underline(g_+))(x) + M_2 (overline(f_+) - underline(f_+))(x)
    $由于
    $
        overline(f_+) - underline(f_+) = overline(f_+) - f_+ + f_+ - underline(f_+)\
        overline(g_+) - underline(g_+) = overline(g_+) - g_+ + g_+ - underline(g_+)\
    $那么
    $
        integral_I overline(f_+) - underline(f_+) = integral_I (overline(f_+) - f_+) + integral_I ( f_+ - underline(f_+)) <= 2epsilon\
        integral_I overline(g_+) - underline(g_+) = integral_I (overline(g_+) - g_+) + integral_I ( g_+ - underline(g_+)) <= 2epsilon\
    $所以就有
    $
        integral_I (overline(f_+ g_+) - underline(f_+ g_+)) <= M_1 integral_I (overline(g_+) - underline(g_+)) + M_2 integral_I (overline(f_+) - underline(f_+)) <= 2 M_1 epsilon + 2 M_2 epsilon
    $由于$epsilon$是任取的，那么
    $
        overline(integral)_I f_+ g_+ - underline(integral)_I f_+ g_+ = 0 => overline(integral)_I f_+ g_+ = underline(integral)_I f_+ g_+
    $所以$f_+ g_+$是黎曼可积的，类似的，其他几个组分也是黎曼可积的，那么$f g$也是黎曼可积的
]

#problem[证明@theorem:riemann-integral-law][见前]
#problem[$I$是有界区间，$f:I->RR$是黎曼可积函数，$parti$是$I$的分割，证明
    $
        integral_I f = sum_(J in parti) integral_J f
    $
]
#proof[
    由于$parti$是$I$的分割，那么$parti$是有限的，对其基数进行归纳证明，当$\#(parti) = 1$时，$parti = {I}$，所以有
    $
        sum_(J in parti) integral_J f = integral_I f
    $成立，现在归纳性的假设$\#(parti) = n-1$时成立，也即
    $
        integral_I f= sum_(J in parti) integral_J f
    $在$\#(parti) = n- 1$时成立，现在证明$\#(parti) = n$的情况，令$I' = union.big_(m=2)^(n) J_m$，所以有
    $
        I = J_1 union I'
    $易知${J_1, I'}$是一个分割，由归纳假设
    $
        integral_I' f = sum_(J in {J_2, ..., J_n}) integral_J f = sum_(m=2)^n integral_J_m f
    $所以
    $
        integral_I f = sum_(J in J_1 union I') = integral_J_1 f + sum_(m=2)^n integral_J_m f = sum_(J in parti) integral_J f
    $归纳结束
]

#problem[@theorem:min-max-preserve-riemann-integral 和@theorem:product-preserve-riemann-integral 的其他部分证明可以简单的说说]
#proof[
    + @theorem:min-max-preserve-riemann-integral 中，只证明了$max(f, g)$是黎曼可积的，对于$min(f, g)$的情况，可以这样考虑，令新函数为$-max(-f, -g)$，根据@theorem:riemann-integral-law 可知$-f, -g$是黎曼可积的，那么$max(-f, -g)$也是黎曼可积的，那么$-max(-f, -g)$也是黎曼可积的
    + @theorem:product-preserve-riemann-integral 中，只证明了$f_+ g_+$是黎曼可积的，对于其他组分，有
    $
        f_- = min(f, 0) = -max(-f, 0)\
        g_- = min(g, 0) = -max(-g, 0)\
    $由于$f, g$都是黎曼可积的，那么$-f, -g$也是黎曼可积的，那么$max(-f, 0)$和$max(-g, 0)$也是黎曼可积的，由于已经证明了$f_+ g_-$是黎曼可积的，那么$max(-f, 0) max(-g, 0)$是黎曼可积的，于是$f_- g_-$是黎曼可积的，类似的$f_- g_+$和$f_+ g_-$也是黎曼可积的
]

== 连续函数的黎曼可积性

#theorem[有界区间一致连续函数黎曼可积][$I$是有界区间，$f$是$I$上的一致连续函数，那么$f$是黎曼可积的]<theorem:bound-uniform-continous-func-riemann-integral>
#proof[
    由于$I$是有界区间，且$f$是$I$上的一致连续函数，那么$f(I)$是有界的，如果$I = emptyset$或$I$为单点集，$f$显然是黎曼可积的

    现在考虑$I$是$[a, b], (a, b], [a, b), (a, b)$其一的形式，其中$a, b in RR, a < b$

    任取$epsilon in RR^+$，存在$delta in RR^+$，使得
    $
        forall x, y in I, abs(x - y) <= delta => abs(f(x) - f(y)) <= epsilon
    $由阿基米德原理，存在正整数$N$使得
    $
        (b - a)/N < delta
    $对$I$进行分割，每个区间的长度为$(b-a)/N$，虽然$I$有不同的端点包含形式，只需要规定左右端点的包含情况，这样的划分是可以存在的，于是就有
    $
        overline(integral)_I f <= sum_(k=1)^N (sup_(x in J_k) f(x)) abs(J_k) = sum_(k=1)^N (sup_(x in J_k) f(x)) (b-a)/N\
        underline(integral)_I f >= sum_(k=1)^N (inf_(x in J_k) f(x)) abs(J_k) = sum_(k=1)^N (inf_(x in J_k) f(x)) (b-a)/N\
    $于是就有
    $
        0<= overline(integral)_I f - underline(integral)_I f <= sum_(k=1)^N (sup_(x in J_k)f(x) - inf_(x in J_k)f(x)) (b-a)/N
    $于是任意$J_k$，就有$forall x, y in abs(x - y) <= abs(J_k) < delta$，就有
    $
        abs(f(x) - f(y)) < epsilon => f(x) < f(y) + epsilon
    $于是
    $
        sup_(x in J_k) <= f(y) + epsilon
    $进而也有
    $
        sup_(x in J_k)f(x) <= inf_(x in J_k)f(x) + epsilon => sup_(x in J_k)f(x) - inf_(x in J_k)f(x)<= epsilon
    $于是
    $
        0<= overline(integral)_I f - underline(integral)_I f <= sum_(k=1)^N epsilon (b-a)/N = epsilon (b-a)
    $由于$epsilon$是任选的，那么
    $
        overline(integral)_I f = underline(integral)_I f
    $所以有界区间上的一致连续函数是黎曼可积的
]

#corollary[闭区间连续函数黎曼可积][
    $a,b in RR, f:[a, b]->RR$是连续函数，那么$f$是黎曼可积的
]<corollary:colsed-interval-continous-riemann-integral>
#proof[
    闭区间上的连续函数是一致连续的，由@theorem:bound-uniform-continous-func-riemann-integral 可知$f$是黎曼可积的
]

#proposition[有界区间上的有界连续函数是黎曼可积的][$I$是有界区间，$f:I->RR$是连续且有界的，那么$f$是黎曼可积的]<proposition:bound-interval-bound-func-riemann-integral>
#proof[
    $I = emptyset$或$I$为单点集时，显然成立；考虑$I$是$[a, b], (a, b], [a, b), (a, b)$的形式，其中$a, b in RR, a < b$，$I = [a, b]$时由@corollary:colsed-interval-continous-riemann-integral 可知是黎曼可积的，证明其他情况

    由于$f$是有界的，那么$exists M in RR^+, forall x in I, abs(f(x)) <= M$，取$epsilon in (0, (b-a)/2)$，将$f$限制在闭区间$[a + epsilon, b - epsilon]$上，由@corollary:colsed-interval-continous-riemann-integral 可知在这个闭区间上$f$的限制是黎曼可积的，取$f$的分段常数主控函数$h:[a+epsilon, b - epsilon]->RR$，满足
    $
        integral_([a + epsilon, b - epsilon]) h <= integral_([a + epsilon, b - epsilon]) f + epsilon
    $接着定义函数
    $
        tilde(h)(x) := cases(h(x) &\, x in [a + epsilon, b - epsilon], M &\, x in I without [a + epsilon, b - epsilon])
    $$tilde(h)$是一个分段常数函数，那么
    $
        integral_I tilde(h) = 2epsilon M + integral_([a + epsilon, b - epsilon]) h <= 2epsilon M + epsilon + integral_([a + epsilon, b - epsilon]) f
    $由于$tilde(h)$也是$f$的主控函数，那么
    $
        overline(integral)_I f <= integral_I tilde(h) <= integral_([a + epsilon, b - epsilon]) f + (2M + 1)epsilon
    $同样的，在$[a + epsilon, b - epsilon]$上取$f$的次控函数有
    $
        underline(integral)_I f >= integral_([a + epsilon, b - epsilon]) f - (2M + 1)epsilon
    $于是有
    $
        0 <= overline(integral)_I f - underline(integral)_I f <= (4M + 2)epsilon
    $由于$epsilon$是任取的，那么有
    $
        overline(integral)_I f = underline(integral)_I f
    $于是$f$是黎曼可积的
]

#definition[
    $I$是有界区间，称函数$f:I->RR$是分段连续的，当且仅当存在一个$I$的分割$parti$，使得任意$J in parti$，$f|_J$都是连续的
]

#proposition[分段连续有界函数是黎曼可积的][
    $I$是有界区间，$f:I->RR$是分段连续且分段有界的，那么$f$是黎曼可积的
]<proposition:pc-continous-bound-func-riemann-integral>
#proof[
    由于$f$是分段连续且分段有界的，那么存在$I$的分割$parti$，使得任意$J in parti$都是有界区间，且$f|_J$是有界函数，由@proposition:bound-interval-bound-func-riemann-integral 可知$f|_J$是黎曼可积的

    对于$J$，定义函数
    $
        h_J (x) = cases(f|_J (x) &\, x in J, 0 &\, x in I without J)
    $所以
    $
        f = sum_(J in parti) h_J
    $由于黎曼可积函数的和也是黎曼可积的，所以$f$是黎曼可积的

    对于$h_J$来说有
    $
        integral_I h_J = integral_J f|_J
    $所以
    $
        integral_I f = sum_(J in parti) integral_I h_J = sum_(J in parti) integral_J f|_J
    $
]

#problem[证明@proposition:pc-continous-bound-func-riemann-integral][见前]
#problem[
    $a, b in RR, f:[a, b]->RR$是连续非负函数，如果$integral_([a, b])f = 0$，那么$forall x in [a, b], f(x) = 0$
]
#proof[
    由于$f$是闭区间上的连续函数，由@corollary:colsed-interval-continous-riemann-integral 可知$f$是黎曼可积的，由于$f$是非负的，那么
    $
        forall x in [a, b], f(x) >= 0
    $那么
    $
        integral_([a, b]) f >= 0
    $现在假设$integral_([a, b]) f = 0$时，存在$x_0 in [a, b], f(x_0) > 0$，由于$f$是连续的，取$c = f(x_0)/2$，存在$delta in RR^+$，使得
    $
        abs(x - x_0) < delta => abs(f(x) - 2c) < c => f(x) > c > 0
    $由于$f$是非负的，取$J = [a, b] inter (x_0 - delta, x_0 + delta)$，那么$abs(J) > 0$，取$I$的分割$parti = {J, [a, b] without J}$
    $
        integral_I f = sum_(K in parti) integral_K f = integral_J f + integral_([a, b] without J)f >= integral_J f > c abs(J)
    $矛盾，所以$f$在$[a, b]$上恒为$0$
]

== 单调函数的黎曼可积性

#proposition[$I = [a, b]$是有界闭区间，$f:[a, b]->RR$是单调函数，那么$f$是黎曼可积的]<proposition:closed-interval-monotone-func-riemann-integrable>
#proof[
    不妨令$f$为单调递增函数，由于$f$定义在有界闭区间上，那么$f$一定是有界的

    取$N in ZZ^+$，将$[a, b]$分割为$N$个区间
    $
        P = {[a + (b-a)/N j, a + (b-a)/N (j+1)) : j in NN, 0 <= j < N - 1}
    $易知$P union {{b}}$是一个分割，由于${b}$是一个单点集合，对积分的贡献为$0$，所以只需要考虑$P$就可以了

    那么有
    $
        overline(integral)_I f <= sum_(j=0)^(N-1) (sup_(x in [a + (b-a)/N j, a + (b-a)/N (j+1))) f(x)) (b-a)/N
    $由于$f$是单调递增的，那么就有
    $
        overline(integral)_I f <= sum_(j=0)^(N-1) f(a + (b-a)/N (j+1)) (b-a)/N
    $类似的有
    $
        underline(integral)_I f >= sum_(j=0)^(N-1) f(a + (b-a)/N j) (b-a)/N
    $于是
    $
        0<= overline(integral)_I f - underline(integral)_I f <= sum_(j=0)^(N-1) (f(a + (b-a)/N (j+1)) - f(a + (b-a)/N j)) (b-a)/N
    $注意到求和项两两相消，于是就有
    $
        0<= overline(integral)_I f - underline(integral)_I f <= (f(a + (b-a)/N N) - f(a + (b-a)/N 0)) (b-a)/N = (f(b) - f(a)) (b-a)/N
    $由于$N$是任取的，那么就有
    $
        overline(integral)_I f = underline(integral)_I f
    $所以$f$是黎曼可积的

    $f$单调递减时同理
]

#corollary[$I$是有界区间，$f:I->RR$是单调有界函数，那么$f$在$I$上是黎曼可积的]<corollary:bound-interval-bound-monotone-func-riemann-integralbe>
#proof[
    如果$I$是空集或单点集，易知是黎曼可积的

    由于$f$是有界的，令界为$M in RR^+$

    现在考虑$I$是$[a, b], [a, b), (a, b], (a, b)$之一的形式，其中$a, b in RR, a < b$，取$epsilon in (0, (b-a)/2)$，考查闭区间$[a + epsilon, b - epsilon]$，那么由@proposition:closed-interval-monotone-func-riemann-integrable 可知$integral_([a + epsilon, b - epsilon]) f$是黎曼可积的

    那么有分段常数函数$h:[a+epsilon, b - epsilon] ->RR$是$f$的主控函数，且满足
    $
        integral_([a + epsilon, b - epsilon])h <= integral_([a + epsilon, b - epsilon]) f + epsilon
    $取函数$tilde(h): I->RR$为
    $
        tilde(h) := cases(h(x) &\, x in [a + epsilon, b - epsilon], M &\, x in I without [a + epsilon, b - epsilon])
    $易知$tilde(h)$依然是$f$的主控函数

    于是有
    $
        overline(integral)_I f <= integral_I tilde(h) = 2 epsilon M + integral_([a + epsilon, b - epsilon]) h <= (2M + 1)epsilon + integral_([a+epsilon, b - epsilon]) f
    $类似的，同样对于$epsilon$取次控函数就有
    $
        underline(integral)_I f >= -(2M + 1)epsilon + integral_([a+epsilon, b - epsilon]) f
    $于是就有
    $
        overline(integral)_I f - underline(integral)_I f <= (4M + 2)epsilon
    $由于$epsilon$是任取的，那么
    $
        overline(integral)_I f = underline(integral)_I f
    $所以$f$是黎曼可积的
]

#proposition[积分判别法][
    $f: [0, oo) ->RR$是非负的单调递减函数，那么$sum_(n=0)^oo f(n)$收敛当且仅当$sup_(N > 0) integral_([0, N])f$是有限的
]<proposition:integral-test>

#corollary[
    $p in RR$，那么$sum_(n=1)^oo 1/(n^p)$在$p > 1$时绝对收敛，当$p <= 1$时发散
]<corollary:p-series-convergent>

#problem[证明@corollary:bound-interval-bound-monotone-func-riemann-integralbe][见前]

#problem[给出一个分段单调函数的定义，证明所有有界的分段单调函数是黎曼可积的]
#proof[
    + 定义分段单调函数，$I$是有界区间，称$f:I->RR$是分段单调函数，当且仅当存在$I$的一个分割$parti$，使得任意$J in parti$，函数$f|_J$都是单调函数
    + 由于$f$是分段单调函数，那么存在$I$的分割$parti$使得，对于任意$J in parti$，$f|_J$都是单调的，对于任意$J in parti$定义函数
        $
            h_J := cases(f|_J &\, x in J, 0 &\, x in I without J)
        $由于$f$是有界的，那么任意$h_J$也是有界的，那么由@corollary:bound-interval-bound-monotone-func-riemann-integralbe 可知，$h_J$都是黎曼可积的，由于
        $
            f = sum_(J in parti) h_J
        $于是$f$也是黎曼可积的，且有
        $
            integral_I f = sum_(J in parti) integral_J f|_J
        $
]

#problem[证明@proposition:integral-test]
#proof[
    + $=>$\
        对于任意$n in NN$，在闭区间$[n, n+1]$上，由于$f$是非负的单调递减函数，那么有
        $
            f(n+1) <= f(x) <= f(n)
        $于是
        $
            f(n+1) <= integral_([n,n+1]) f <= f(n)
        $任取$N > 0$，令$M = floor(N)$
        $
            sum_(n=0)^(M-1) integral_([n, n+1]) f = integral_([0, M]) f <= sum_(n=0)^(M-1) f(n)
        $由于$sum_(n=0)^N f(n)$收敛，那么
        $
            integral_([0, N])f <= integral_([0, M]) f <= sum_(n=0)^(M-1) f(n) <= sum_(n=0)^oo f(n) < oo
        $由于$N$是任取的，那么
        $
            sup_(N > 0) integral_([0, N]) f <= oo
        $
    + $arrow.double.l$\
        由于$sup_(N>0)integral_([0, N])f < oo$，对任意$M in NN$，都有
        $
            sum_(n=0)^M f(n) <= integral_([0, M]) f <= sup_(N>0)integral_([0, N])f < oo
        $所以$sum_(n=0)^M f(n)$是有上界的，由于$f$非负，那么$sum_(n=0)^M f(x)$单调递增，那么$sum_(n=0)^oo f(n)$收敛
]

#problem[
    @proposition:integral-test 中，如果$f$不是单调递减，那么该判别法的两个方向都会失败，试举例说明
]
#solution[
    取函数
    $
        h(x) = cases(0 &\,x in NN, 1 &\, x in (n, n+1)), n in NN
    $该函数不是单调递减的，但是级数收敛
    $
        sum_(n=0)^oo h(n) = 0
    $但是积分发散，对任意$N > 0$都有
    $
        integral_([0, N]) f = N => sup_(N>0)integral_([0, N]) f = oo
    $

    互换$0$和$1$
    $
        h(x) = cases(1 &\,x in NN, 0 &\, x in (n, n+1)), n in NN
    $该函数非单调递减，积分有上确界，但是级数发散
]

#problem[证明@corollary:p-series-convergent]
#proof[
    当$p > 1$时，$f(n) = 1/(n^p)$是非负的单调递减函数，@proposition:integral-test 可知只需证明
    $
        sup_(N > 1) integral_([1, N]) 1/(n^p)
    $是有限的即可，任取$N > 1$，有
    $
        integral_([1, N]) 1/(n^p) = 1/(1-p) n^(1-p) |^N_1 = N^(1-p) / (1-p) - 1/(1-p)
    $易知$N^(1-p) / (1-p) - 1/(1-p)$在$p > 1$时单调递减，所以
    $
        forall N > 1, integral_([1, N]) 1/(n^p) < 1/(p-1) => sup_(N > 1) integral_([1, N]) 1/(n^p) < oo
    $于是级数$sum_(n=0)^oo 1/(n^p)$收敛

    在$p < 1$时，$sup_(N>1) integral_([1, N])1/(n^p)$不再有限，故级数不收敛
]

== 非黎曼可积函数

#proposition[
    $f:[0, 1]->RR$是一个不连续函数
    $
        f(x) := cases(0 &\, x in QQ, 1 &\, x in.not QQ)
    $该函数有界但不是黎曼可积的
]
#proof[
    任取$[0, 1]$的分割$parti$，任取$J in parti$，那么有
    $
        sup_(x in J)f(x) = 1 => sup_(x in J)f(x) abs(J)= abs(J)
    $于是
    $
        U(f, parti) = sum_(J in parti) sup_(x in J)f(x) abs(J)= abs([0, 1]) = 1
    $类似的有
    $
        inf_(x in J)f(x) = 0 => inf_(x in J)f(x) abs(J) = 0
    $于是
    $
        L(f, parti) = sum_(J in parti) inf_(x in J)f(x) abs(J) = 0
    $最后有
    $
        overline(integral)_([0, 1]) f = 1 != underline(integral)_([0, 1])f = 0
    $所以$f$不是黎曼可积的
]

== 黎曼－斯蒂尔杰斯积分(Riemann–Stieltjes Integral)

#definition[$alpha$-长度][
    $I$是有界区间，闭区间$X supset.eq I$，函数$alpha:X->RR$是单调递增函数，定义区间$I$的$alpha$-长度为$alpha[I]$，满足
    + $I = emptyset => alpha[I] = 0$
    + 如果$I = {a}$，那么
        $
            alpha[I] := lim_(x->a^+;x in X) alpha(x) - lim_(x->a^-; x in X)alpha(x)
        $如果$a$是$X$的右端点，那么约定
        $
            lim_(x -> a^+; x in X)alpha(x) = alpha(a)
        $如果$a$是$X$的左端点，那么约定
        $
            lim_(x -> a^-; x in X)alpha(x) = alpha(a)
        $
    + 如果$I = (a, b)$，那么
        $
            alpha[I] = lim_(x->b^-; x in X) alpha(x) - lim_(x->a^+; x in X)alpha(x)
        $
    + 如果$I = [a, b], [a, b), (a, b]$之一的形式，那么
        $
            alpha[[a, b]] & = alpha[{a}] + alpha[(a, b)] + alpha[{b}] \
            alpha[[a, b)] & = alpha[{a}] + alpha[(a, b)] \
            alpha[(a, b]] & = alpha[(a, b)] + alpha[{b}] \
        $

    另外，如果$alpha$是连续函数，那么$alpha$-长度就可以简化为
    $
        alpha[I] = alpha(b) - alpha(a)
    $此时$alpha$不是单调递增的也可以

    最后，$alpha[[a, b]]$有时也记作
    $
        alpha|_a^b "或" alpha|_(x=a)^(x=b)
    $
]

#tip-block[
    $alpha(x) = x$时，$alpha$-长度就是黎曼积分中区间的长度
]

#lemma[
    $I$是有界区间，$X supset.eq I$是闭区间，$alpha:X->RR$是单调递增或连续函数，$parti$是$I$的分割，那么
    $
        alpha[I] = sum_(J in parti) alpha[J]
    $
]<lemma:alpha-length-additive>
#proof[
    如果$I$为单点集或空集，结论显然

    对$parti$的基数进行归纳证明，当$\#(parti) = 0$时，$I$为空集，结论显然，当$\#(parti) = 1$时，$parti = {I}$，结论显然，现在归纳性的证明$\#(parti) = n$时成立

    证明$\#(parti) = n+1$时的情况， 取$K in parti$，令$parti' = parti without {K}$，那么$\#(parti') = n$，由于$parti$是$I$的一个分割，那么$parti'$是$I without K$的一个分割，由归纳假设有
    $
        alpha[I without K] = sum_(J in parti without {K}) alpha[J]
    $

    另外需要证明$alpha[I without K] = alpha[I] - alpha[K]$，由于$I$是有界区间，那么$I$是$[a, b], (a, b], [a, b), (a, b)$的形式之一，取$c in [a, b]$，$K$的形式为$(a, c), [a, c], (a, c], [a, c), (c, b], (c, b), [c, b], [c, b)$在所有形式的组合下都有
    $
        alpha[I without K] = alpha[I] - alpha[K]
    $那么有
    $
        alpha[I] - alpha[K] = sum_(J in parti without {K}) alpha[J] => alpha[I] = sum_(J in parti) alpha[J]
    $
]

#definition[分段常数黎曼－斯蒂尔杰斯积分][
    $I$是有界区间，$X supset.eq I$是闭区间，$parti$是$I$的一个分割，$alpha:X->RR$是单调递增或连续函数，函数$f:I->RR$是相对于$parti$的分段常数函数，定义
    $
        p.c. integral_([parti]) f da := sum_(J in parti)c_J alpha[J]
    $其中$c_J$是$f$在$J$上的常数值

    当$alpha(x) = x$时，即为分段常数黎曼积分

    类似的，有界区间上的分段黎曼－斯蒂尔杰斯积分定义为
    $
        p.c. integral_I f da := p.c. integral_([parti]) f da
    $其中$parti$为$I$的任意分割
]

#definition[上/下黎曼－斯蒂尔杰斯积分][
    $I$是有界区间，$X supset.eq I$是闭区间，$alpha:X->RR$是单调递增或连续函数，函数$f:I->RR$是有界函数，定义上/下黎曼－斯蒂尔杰斯积分为
    $
        overline(integral)_I f da := inf{p.c. integral_I g da: g "majorizes" f}\
        underline(integral)_I f da := inf{p.c. integral_I g da: g "minorizes" f}\
    $其中$g$是$I$上的分段常数函数

    称$f$在$I$上是黎曼－斯蒂尔杰斯可积的，当且仅当
    $
        overline(integral)_I f da = underline(integral)_I f da
    $此时，$f$在$I$上的黎曼－斯蒂尔杰斯积分为
    $
        integral_I f da = overline(integral)_I f da = underline(integral)_I f da
    $
]

#tip-block[
    当$alpha(x) = x$时，$f$在$I$上的黎曼－斯蒂尔杰斯积分即为
    $
        integral_I f d x
    $这正是我们熟悉的积分记号，实际上黎曼积分是黎曼－斯蒂尔杰斯积分的特例
]

#problem[证明@lemma:alpha-length-additive][见前]

#problem[证明分段常数黎曼－斯蒂尔杰斯积分独立于分割的选取]
#proof[
    $I$是有界区间，$f:I->RR$是$I$上的分段常数函数，$f$相对于$parti, parti'$都是分段常数函数，取公共加细$parti_c = parti common parti'$，那么$f$在$parti_c$上也是分段常数函数，且$parti_c$比$parti$更细，那么
    $
        forall J in parti, H = union.big_(J_c in parti_c and J_c subset.eq J) J_c
    $由@lemma:alpha-length-additive 就有
    $
        alpha[J] = sum_(J_c in parti_c and J_c subset.eq J) alpha[J]
    $由于$J_c subset.eq J$，那么$f(J_c) = f(J) = c_J = c_J_c$，$c_J, c_J_c$分别为$f$在$J$和$J_c$上的常数值，所以就有
    $
        p.c. integral_([parti]) f da & = sum_(J in parti)c_J alpha[J] \
        & = sum_(J in parti)c_J sum_(J_c in parti and J_c subset.eq J) alpha[J_c]\
        &= sum_(J_c in parti_c) c_J_c alpha[J_c] = p.c. integral_([parti_c]) f da
    $类似的有
    $
        p.c. integral_([parti']) f da = p.c. integral_([parti_c]) f da
    $于是
    $
        p.c. integral_([parti']) f da = p.c. integral_([parti]) f da
    $
]

#problem[证明黎曼-斯蒂尔杰斯积分版本的积分法则]
#proof[
    $I$为有界区间，$f:I->RR, g:I->RR$为分段常数函数，那么存在分割使得$f, g$均为分段常数函数，令该分割为$parti$，$f, g$在$J in parti$上的常数值分别为$u_J, v_J$，$X supset.eq I$是一个闭区间，$alpha:X->RR$是单调递增函数

    + 对于函数$f+g$有
        $
            integral_(I) (f+g) da &= p.c. integral_([parti]) (f+g) da \
            &= sum_(J in parti) (u_J + v_J) alpha[J] = sum_(J in parti)u_J alpha[J] + sum_(J in parti)v_j alpha[J]\
            &= p.c. integral_([parti]) f da + p.c. integral_([parti]) g da\
            &= integral_I f da + integral_I g da
        $
    + $c in RR$，对于函数$c f$有
        $
            integral_I c f da & = p.c. integral_([parti]) c f da \
            & = sum_(J in parti) c u_J alpha[J] = c sum_(J in parti)u_J alpha[J] \
            & = c (p.c. integral_([parti]) f da) = c integral_I f da
        $
    + 函数$f - g$即为$f + (-1)g$，易有
        $
            integral_I (f - g) da = integral_I f da - integral_I g da
        $
    + 如果$forall x in I, f(x) >= 0$，那么$forall J in parti, u_J >= 0$，由于$alpha$是单调递增函数，那么$alpha[J] >= 0$，于是
        $
            integral_I f da = p.c. integral_([parti]) f da = sum_(J in parti)u_J alpha[J] >= 0
        $
    + 如果$forall x in I, f(x) >= g(x)$，那么$forall x in I, f(x) - g(x) >= 0$于是
        $
            integral_I f - g da &= p.c. integral_([parti]) (f-g) da = p.c. integral_([parti])f da - p.c. integral_([parti]) g da >= 0\
            &=> p.c. integral_([parti])f da >= p.c. integral_([parti]) g da => integral_I f da >= integral_I g da
        $
    + $f$是常数函数，$forall x in I, f(x) = c in RR$，那么
        $
            integral_I c da &= p.c. integral_([parti]) c da = c p.c. integral_([parti]) 1 da \
            & = c sum_(J in parti) alpha[J] = c alpha[I]
        $
    + $J$是有界区间，且包含$I$，函数$F:J->RR$定义为
        $
            F(x) := cases(f(x) &\, x in I, 0 &\, x in J without I)
        $那么取$J$的分割为$parti' = parti union {J without I}$于是，$F$在$J in parti'$上的常数值为$U_J$
        $
            integral_J F da &= p.c. integral_([parti'])F da = sum_(J in (parti union {J without I})) U_J alpha[J] \
            &= sum_(J in parti) U_J alpha[J] + 0= sum_(J in parti) u_j alpha[J] \
            &= p.c. integral_([parti]) f da = integral_I f da
        $
    + ${J, K}$是$I$的分割，那么$f|_J:J->RR$和$f|_K:K->RR$分别是$J, K$上的分段常数函数，定义
        $
            F_J (x) := cases(f|_J (x) &\, x in J, 0 &\, x in I without J)\
            F_K (x) := cases(f|_K (x) &\, x in K, 0 &\, x in I without K)\
        $那么$f = F_J + F_K$于是
        $
            integral_I f da = integral_I F_J + F_K da = integral_J f|_J da + integral_K f|_K da
        $
]

#problem[$I$是有界区间，$f$是$I$上的一致连续函数，那么$f$是黎曼-斯蒂尔杰斯可积的]
#proof[
    $I$为单点集或空集时显然成立，考虑$I$为$[a, b], (a, b], [a, b), (a, b)$之一的形式，其中$a < b$

    由于$f$是一致连续的，那么取$epsilon in RR^+$，存在$delta in RR^+$使得
    $
        forall x, y in I, abs(x - y) <= delta => abs(f(x) - f(y)) <= epsilon
    $由阿基米德原理，存在$N in ZZ^+$使得
    $
        (b-a)/N < delta
    $将$I$分拆为$N$个区间，由于$alpha$是单调递增函数，那么对每个区间$J_i, 1<=i<=N$，都有
    $
        alpha[J_i] = alpha(a + (b-a)/N (i-1)) - alpha(a + (b-a)/N i) >= 0
    $严格来说需要讨论端点值的归属，但是由于$alpha$对单点集总为$0$，所以不会影响积分过程

    接着
    $
        overline(integral)_I f da <= sum_(i=1)^N sup_(x in J_i)f(x) alpha[J_i]\
        underline(integral)_I f da <= sum_(i=1)^N inf_(x in J_i)f(x) alpha[J_i]\
    $那么
    $
        overline(integral)_I f da - underline(integral)_I f da<= sum_(i=1)^N (sup_(x in J_i)f(x) - inf_(x in J_i)f(x)) alpha[J_i]\
    $由于有$abs(f(x) - f(y)) < epsilon$，那么
    $
        f(x) < f(y) + epsilon => sup_(x in J_i)f(x) <= f(y) + epsilon, forall y in J_i
    $接着对右边取下确界就有
    $
        sup_(x in J_i)f(x) <= inf_(x in J_i)f(x) + epsilon
    $于是
    $
        overline(integral)_I f da - underline(integral)_I f da<= sum_(i=1)^N epsilon alpha[J_i] = epsilon alpha[I]
    $由于$alpha$是有界函数，$epsilon$是任取的，那么
    $
        overline(integral)_I f da = underline(integral)_I f da
    $所以$f$是黎曼-斯蒂尔杰斯可积的
]

#problem[
    定义符号函数$sgn: RR->RR$为
    $
        sgn(x) := cases(1 &\, x > 0, 0 &\, x = 0, -1 &\, x < 0)
    $$I = [-1, 1]$，$f: I ->RR$是连续函数，证明$f$相对于$sgn$是黎曼可积的，且有
    $
        integral_I f d sgn = 2 f(0)
    $
]
#proof[

    任取$epsilon in RR^+$，由于$f$在$[-1, 1]$上连续，那么存在$delta in RR^+$使得
    $
        abs(x - 0) <= delta => abs(f(x) - f(0)) <= epsilon
    $取$I$的分割$parti = {[-1, -epsilon), [-epsilon, epsilon], (epsilon, 1]}$，由于$f$是闭区间上的连续函数，那么一定有界，对任意$J in parti$有
    $
        sup_(x in J)f(x) = M_J, inf_(x in J)f(x) = m_J
    $接着定义函数
    $
        g = sum_(J in parti)g_J\
        h = sum_(J in parti)h_J\
    $其中
    $
        g_J (x) = cases(M_J &\, x in J, 0 &\, x in [-1, 1] without J)\
        h_J (x) = cases(m_J &\, x in J, 0 &\, x in [-1, 1] without J)\
    $易知$g,h$分别为$f$的主控函数和次控函数

    接着计算$alpha$-长度
    $
             alpha[[-1, -epsilon)] & = -1 - (-1) = 0 \
              alpha[(epsilon, -1]] & = 1 - 1= 0 \
        alpha[[-epsilon, epsilon]] & = 2
    $于是
    $
        overline(integral)_I f d sgn<= integral_([-epsilon, epsilon]) g d sgn = 2 M_([-epsilon, epsilon])\
        underline(integral)_I f d sgn >= integral_([-epsilon, epsilon]) h d sgn = 2 m_([-epsilon, epsilon])\
    $所以有
    $
        overline(integral)_I f d sgn - underline(integral)_I f d sgn <= 2(M_([-epsilon, epsilon]) - m_([-epsilon, epsilon]))
    $由于$abs(f(x) - f(0)) <= epsilon$，那么
    $
        -epsilon + f(0) <= f(x) <= epsilon + f(0)
    $于是
    $
        m_([-epsilon, epsilon]) & >= -epsilon + f(0) \
        M_([-epsilon, epsilon]) & <= epsilon + f(0) \
    $所以
    $
        overline(integral)_I f d sgn - underline(integral)_I f d sgn <= 4 epsilon
    $由于$epsilon$是任选的，那么
    $
        overline(integral)_I f d sgn = underline(integral)_I f d sgn
    $所以$f$相对$sgn$在$[-1, 1]$上黎曼-斯蒂尔杰斯可积

    接着
    $
        -2epsilon + 2f(0) <= underline(integral)_I f d sgn= integral_I f d sgn = overline(integral)_I f d sgn <= 2epsilon + 2f(0)
    $所以对任意$epsilon$都有
    $
        abs(integral_I f d sgn - 2f(0)) <= 2epsilon
    $所以
    $
        integral_I f d sgn = 2f(0)
    $

]

== 微积分基本定理

#theorem[微积分第一基本定理][
    $a, b in RR, a < b, f:[a, b]->RR$是黎曼可积函数，令$F:[a, b]->RR$是函数
    $
        F(x) := integral_([a, x]) f
    $那么$F$是连续的，进一步的，如果$f$在$x_0 in [a, b]$上连续，那么$F$在$x_0$处可微，且有$F'(x_0) = f(x_0)$
]<theorem:first-calculus-thm>
#proof[
    由于$f$是黎曼可积函数，$F$定义在闭区间$[a, b]$上，那么$F$有界，令界为$M$，任取$x, y in [a, b], x < y$，就有
    $
        F(y) - F(x) & = integral_([a, y]) f - integral_([a, x]) f \
                    & = integral_([x, y]) f
    $由于$F$是有界的，那么
    $
        &integral_([x, y]) f <= integral_([x, y]) M = p.c. integral_([x, y]) M = M(y-x)\
        &integral_([x, y]) f >= integral_([x, y]) -M = p.c. integral_([x, y]) -M = -M(y-x)\
    $所以
    $
        abs(F(y) - F(x)) <= M (y - x)
    $类似的，对于$y < x$有
    $
        abs(F(y) - F(x)) <= M (x - y)
    $当$y = x$时，有$F(y) - F(x) = 0$，总之
    $
        abs(F(y) - F(x)) <= M (x - y)
    $说明$F$是一致连续的

    如果$f$在$x_0$处连续，那么任取$epsilon in RR^+$，存在$delta in RR^+$，使得任意$x in I = {x in [a, b]: abs(x - x_0) <= delta}$都有$abs(f(x) - f(x_0)) <= epsilon$，进一步的，有
    $
        -epsilon + f(x_0) <= f(x) <= epsilon + f(x_0), forall x in I
    $为了证明$F$在$x_0$处可微且微分为$f(x_0)$，需要证明
    $
        abs(F(y) - F(x_0) - f(x_0)(y - x_0)) <= epsilon abs(y - x_0), y in I
    $
    - 当$y = x_0$时，显然成立
    - 当$y > x_0$时有
        $
            F(y) - F(x_0) = integral_([x_0, y])f
        $由于$x_0, y in I$，那么$[x_0, y] subset.eq I$，于是
        $
            f(x_0) - epsilon <= f(x) <= f(x_0) + epsilon, x in [x_0, y]
        $所以
        $
            (f(x_0) - epsilon)(y - x_0) <= integral_([x_0, y]) <= (f(x_0) + epsilon)(y - x_0)
        $进而有
        $
            -epsilon (y - x_0) &<= F(y) - F(x_0) - f(x_0)(y - x_0) <= epsilon(y - x_0) \
            & => abs(F(y) - F(x_0) - f(x_0)(y - x_0)) <= epsilon abs(y - x_0)
        $
    - 当$y < x_0$时有
        $
            F(x_0) - F(y) = integral_([y, x_0]) f
        $由于$y, x_0 in I$，那么$[y, x_0] subset.eq I$，于是
        $
            f(x_0) - epsilon <= f(x) <= f(x_0) + epsilon, x in [y, x_0]
        $于是有
        $
            (f(x_0) - epsilon)(x_0 - y) <= integral_([y, x_0]) f <= (f(x_0) + epsilon)(x_0 - y)
        $进而有
        $
            -epsilon (x_0 - y) &<= F(x_0) - F(y) - f(x_0)(x_0 - y) <= epsilon(x_0 - y) \
            & => abs(F(y) - F(x_0) - f(x_0)(y - x_0)) <= epsilon abs(y - x_0)
        $
    在左右情况下牛顿近似总成立，所以$F'(x_0) = f(x_0)$
]

#definition[原函数][
    $I$是有界区间，$f:I->RR$是函数，称$F:I->RR$是$f$的原函数，当且仅当$F$在$I$上可微，且对$I$的任意极限点
    $
        F'(x) = f(x)
    $
]

#theorem[微积分第二基本定理][
    $a, b in RR, a <= b, f:[a, b]->RR$是黎曼可积函数，如果$F:[a, b]->RR$是$f$的原函数，那么
    $
        integral_([a, b]) f = F(b) - F(a)
    $
]<theorem:second-calculus-thm>
#proof[
    当$a = b$时，显然成立，现在考虑$a < b$的情况，只需要证明对$[a, b]$的任意分割$parti$都有
    $
        L(f, parti) <= F(b) - F(a) <= U(f, parti)
    $任取$[a, b]$的分割$parti$，由于$F$是连续函数，那么可以将$F$视作$alpha$-长度中的函数$alpha$，于是就有
    $
        F(b) - F(a) = sum_(J in parti)F[J] = sum_(J in parti; J != emptyset)F[J]
    $对任意$J in parti$，如果$J$为单点集，那么$F[J] = 0$，对$F(b) - F(a)$的贡献为零

    考虑$J$是$[c, d], (c, d), [c, d), (c, d]$之一的形式，其中$c < d$，于是就有
    $
        F[J] = F(d) - F(c)
    $由于$F$是$f$的原函数，那么$F$在$J subset.eq [a, b]$上是可微的，由中值定理，存在$e in J$，使得
    $
        F'(e) = (F(d) - F(c))/(d - c)
    $由于$F$是$f$的原函数，那么$F'(e) = f(e)$，于是就有
    $
        F[J] = f(e)(d - c) <= sup_(x in J)f(x) abs(J)
    $所以就有
    $
        F(b) - F(a) = sum_(J in parti; J != emptyset)F[J] <= sum_(x in J; J != emptyset) sup_(x in J)f(x) abs(J) = U(f, parti)
    $类似的，可以得到
    $
        F(b) - F(a) = sum_(J in parti; J != emptyset)F[J] >= sum_(x in J; J != emptyset) inf_(x in J)f(x) abs(J) = L(f, parti)
    $所以对于任意分割$parti$，都有
    $
        L(f, parti) <= F(b) - F(a) <= U(f, parti)
    $进而就有
    $
        underline(integral)_([a, b])f <= F(b) - F(a) <= overline(integral)_([a, b])f
    $由于条件中$f$在$[a, b]$上是黎曼可积的，那么
    $
        integral_([a, b]) f = F(b) - F(a)
    $
]

#lemma[$+C$问题][
    $I$是有界区间，$f:I->RR$是函数，$F:I->RR$和$G:I->RR$是$f$的两个原函数，那么存在实数$C$使得$F(x) = G(x) + C, forall x in I$
]<lemma:plus-C-problem>
#proof[
    定义函数$T:I->RR$为$T(x) = F(x) - G(x)$，由于$F, G$都是$f$的原函数，那么它们在$I$上是可微的，进而$T$在$I$上也可微，任取$a, b in I, a < b$，由均值定理，存在$e in [a, b] subset.eq I$，使得
    $
        T'(e) = (T(b) - T(a))/(b-a)
    $由于
    $
        T'(e) = F'(e) - G'(e) = f(e) - f(e) = 0
    $那么
    $
        T(b) = T(a)
    $这说明$T$是常数函数，所以存在$C in RR$使得$forall x in I, T(x) = C$，进而就有
    $
        forall x in I, F(x) = G(x) + C
    $
]

#problem[
    $QQ$是可数的，令$QQ = {q(0), q(1), dots}$，令$g:QQ->RR$为
    $
        g(r) = g(q(n)) = 2^(-n)
    $定义$f:[0, 1]->RR$为
    $
        f(x) = sum_(r in QQ;r < x)g(r)
    $定义$F:[0, 1]->RR$为
    $
        F(x) = integral_([0,x])f(y)d y
    $

    证明任意$q in QQ inter (0, 1)$，$F$在$q$处不可微
]
#proof[
    前已证$f$在有理点上不连续，任取$q in QQ inter (0, 1)$，对于$F$就有
    $
        F'(q+) &= lim_(x->q+; x in [0, 1], x!=q) (integral_([0,x])f(y) d y - integral_([0, q])f(y) d y) / (x - q) \
        &= lim_(x->q+; x in [0, 1], x!=q) (integral_([q, x]) f(y) d y)/(x - q)\
        &= f(q+)
    $类似的有
    $
        F'(q-) = f(q-)
    $所以
    $
        F'(q+) != F'(q-)
    $$F$在有理点不可微
]

#problem[证明@lemma:plus-C-problem][见前]

#problem[$a, b in RR, a < b, f:[a, b]->RR$是单调递增函数，$F:[a, b]->RR$定义为
    $
        F(x) := integral_([a, x])f
    $令$x_0 in (a, b)$，证明$F$在$x_0$处可微，当且仅当$f$在$x_0$处连续
]
#proof[

    + $=>$\
        由于$f$是闭区间上的单调函数，那么是有界的，令$f$在$x_0$处的右极限为$L := f(x_0+)$，任取$epsilon in RR^+$，存在$delta in RR^+$使得
        $
            0 < x-x_0 <= delta => (f(x) - L) <= epsilon
        $所以
        $
            -epsilon + L <= f(x) <= epsilon + L
        $任取$h in (0, delta)$，那么在$(x_0, x_0 + h)$的区间上有
        $
            (-epsilon + L) h <= integral_([x_0, x_0 + h]) f <= (epsilon + L) h
        $于是有
        $
            abs((integral_([x_0, x_0 + h])f)/h - L) <= epsilon
        $由于$epsilon$是任取的，所以就有
        $
            F'(x_0+) = f(x_0+)
        $类似的，对左极限有
        $
            F'(x_0-) = f(x_0-)
        $所以，如果$F$在$x_0$处可微，那么
        $
            F'(x_0+) = F'(x_0-) = F'(x_0) = f(x_0)
        $于是
        $
            f(x_0+) = f(x_0-) = f(x_0)
        $所以$f$在$x_0$处连续
    + $arrow.double.l$\
        由于$f$是闭区间上的单调函数，那么$f$是黎曼可积的，而且$f$在$x_0$处连续，那么@theorem:first-calculus-thm 由可知，$F$在$x_0$处可微
]

== 微积分基本定理的影响

#proposition[分部积分公式][
    $I = [a, b], F:[a, b]->RR, G:[a, b]->RR$是$[a, b]$上的可微函数，且$F', G'$是黎曼可积的，那么
    $
        integral_([a, b])F G' = F(b)G(b) - F(a)G(a) - integral_([a, b])F'G
    $
]<proposition:part-integrtal>
#proof[
    由于$F, G$可微，那么连续，由于在闭区间$[a, b]$上，那么黎曼可积，由于$F',G'$都是黎曼可积的，那么$F G', F'G$也都是黎曼可积的

    定义函数$T = F G$，易知$T$可微且黎曼可积，所以有
    $
        T' = F'G + F G'
    $由@theorem:second-calculus-thm 可知
    $
        integral_([a, b])T' = T(b) - T(a)
    $于是有
    $
        integral_([a, b])F'G + F G' = F(b)G(b) - F(a)G(a)
    $所以
    $
        integral_([a, b])F'G = F(b)G(b) - F(a)G(a) - integral_([a, b])F G'
    $
]

#theorem[
    $alpha:[a, b]->RR$是单调递增函数，且$alpha$在$[a, b]$上可微，$alpha'$在$[a, b]$上黎曼可积，令$f:[a, b]->RR$是分段常数函数，那么$f alpha'$也是黎曼可积的，且有
    $
        integral_([a, b])f da = integral_([a, b]) f alpha'
    $
]<theorem:pc-fda-integrable>
#proof[
    由于$f$是分段常数函数，那么是黎曼可积的，由于$alpha'$是黎曼可积的，那么$f alpha'$也是黎曼可积的

    取$I$的分割$parti$，对于左边有
    $
        integral_([a, b]) f da = p.c. integral_([parti]) f da = sum_(J in parti)c_J alpha[J]
    $对于右边有
    $
        integral_([a, b])f alpha' = sum_(J in parti) integral_J c_J alpha' = sum_(J in parti) c_J integral_J alpha' = sum_(J in parti)c_J alpha[J]
    $于是
    $
        integral_([a, b])f da = integral_([a, b]) f alpha'
    $
]

#corollary[
    $alpha:[a, b]->RR$是单调递增函数，$alpha$在$[a, b]$上可微，$alpha'$在$[a, b]$上黎曼可积，$f:[a, b]->RR$在$[a, b]$上相对于$alpha$黎曼-斯蒂尔杰斯可积，那么$f alpha'$在$[a, b]$上也是黎曼可积的，且有
    $
        integral_([a, b])f da = integral_([a, b]) f alpha'
    $
]<corollary:f-dalpha-eq-f-alpha_d>
#proof[
    $f$和$alpha'$都是有界的，那么$f alpha'$也是有界的；$alpha$是单调递增的，那么$alpha'$非负

    任取$epsilon in RR^+$，那么存在$f$的分段常数主控函数和次控函数为$overline(f), underline(f)$，使得
    $
        integral_([a, b]) f da - epsilon <= integral_([a, b]) underline(f) da <= integral_([a, b]) overline(f) da <= integral_([a, b])f da + epsilon
    $由@theorem:pc-fda-integrable 就有
    $
        integral_([a, b])f da - epsilon <= integral_([a, b]) underline(f) alpha' <= integral_([a, b]) overline(f) alpha' <= integral_([a, b])f da + epsilon
    $由于$alpha'$非负，$underline(f)$是$f$的次控，那么$underline(f)alpha'$是$f alpha'$的次控，黎曼下积分被定义为分段常数次控函数积分的上确界，那么有
    $
        underline(integral)_([a, b]) f alpha' >= underline(integral)_([a, b])underline(f)alpha' = integral_([a, b]) underline(f) alpha'
    $所以有
    $
        underline(integral)_([a, b])f alpha' >= integral_([a, b])f da - epsilon
    $类似的有
    $
        overline(integral)_([a, b])f alpha' <= integral_([a, b])f da + epsilon
    $由于$epsilon$是任取的，那么就有
    $
        underline(integral)_([a, b])f alpha' = overline(integral)_([a, b])f alpha' = integral_([a, b])f da
    $所以$f alpha'$是黎曼可积的，积分值如上
]

#lemma[变量代换公式I][
    $[a, b]$是闭区间，$phi[a, b]->[phi(a), phi(b)]$是连续单调递增函数，令$f:[phi(a), phi(b)]->RR$是$[phi(a), phi(b)]$分段常数函数，那么$f compose phi:[a, b]->RR$也是$[a, b]$上的分段常数函数，且有
    $
        integral_([a, b]) f compose phi d phi = integral_([phi(a), phi(b)])f
    $
]<lemma:change-variable-I>
#proof[
    取$[phi(a), phi(b)]$的分割$parti$，使得$f$为分段常数，于是有
    $
        integral_([phi(a), phi(b)]) f = sum_(J in parti)c_J abs(J)
    $对任意$J in parti$，定义集合
    $
        phi^(-1)(J) = {x in [a, b]: phi(x) in J}
    $现在需要证明$phi^(-1)(J)$是联通的，任选$d, e in phi^(-1)(J), d < e$，由于$phi$是连续的单调递增函数，那么$phi(d) <= phi(e)$且$phi(d), phi(e) in J$，且$forall i in [d, e]$都有$phi(d) <= phi(i) <= phi(e)$，所以$phi(i) in J=> i in phi^(-1)(J)$，所以$[d, e] subset.eq phi^(-1)(J)$，所以$phi^(-1)(J)$是联通的

    定义集合
    $
        K := {phi^(-1)(J):J in parti}
    $现在证明$K$是$[a, b]$的一个分割，前已证任意$phi^(-1)(J) in K$都是一个区间，任选$t in [a, b]$，由于$parti$是$[phi(a), phi(b)]$的分割，那么唯一存在$J_0$使得$phi(t) in J_0$，于是$phi^(-1)(J_0)$也被唯一确定，且$t in phi^(-1)(J_0)$，所以$K$是$[a, b]$的一个分割

    接下来证明$f compose phi$是相对于$K$的分段常数函数，任选$T in K$，考查集合$(f compose phi)(T) = f(phi(T))$，由$K$的定义，存在一个$J in parti$，使得$T = phi^(-1)(J)$，于是$phi(T) = J$，由于$J in parti$，而$f$是相对于$parti$的分段常数函数，那么$f compose phi$是相对于$K$的分段常数函数

    所以有
    $
        integral_([a, b]) f compose phi d phi = integral_([K]) f compose phi d phi = sum_(J in parti)c_J phi[phi^(-1)(J)]
    $考虑$J$为$[phi(c), phi(d)], (phi(c), phi(d)], [phi(c), phi(d)), (phi(c), phi(a))$之一的形式，由于$phi$单调递增且连续，所以$phi^(-1)(J)$是$[c, d], (c,d], [c, d), (c, d)$之一的形式，所以
    $
        phi[phi^(-1)(J)] = phi(d) - phi(c) = abs(J)
    $所以
    $
        integral_([a, b]) f compose phi d phi = sum_(J in parti)c_J phi[phi^(-1)(J)] = sum_(J in parti)c_J abs(J)
    $综上就有
    $
        integral_([a, b])f compose phi d phi = integral_([phi(a), phi(b)]) f
    $
]

#proposition[变量代换公式II][
    $[a, b]$是有界闭区间，$phi:[a, b]->[phi(a), phi(b)]$是连续单调递增函数，$f:[phi(a), phi(b)]->RR$是黎曼可积函数；那么$f compose phi:[a, b]->RR$是$[a, b]$上相对于$phi$黎曼-斯蒂尔杰斯可积，且有
    $
        integral_([a, b]) f compose phi d phi = integral_([phi(a), phi(b)])f
    $
]<proposition:change-variable-II>
#proof[
    由于$f$是黎曼可积的，那么$f compose phi$也是黎曼可积的

    任取$epsilon in RR^+$，那么存在$f$的分段常数主控函数和次控函数$overline(f), underline(f)$，满足
    $
        integral_([phi(a), phi(b)])f - epsilon <= integral_([phi(a), phi(b)]) underline(f) <= integral_([phi(a), phi(b)]) overline(f) <= integral_([phi(a), phi(b)]) f + epsilon
    $由@lemma:change-variable-I 就有
    $
        integral_([phi(a), phi(b)])f - epsilon <= integral_([a, b]) underline(f) compose phi d phi <= integral_([a, b]) overline(f) compose phi d phi <= integral_([phi(a), phi(b)]) f + epsilon
    $由于$underline(f) compose phi$是$f compose phi$的分段常数次控函数，那么有
    $
        integral_([a, b]) underline(f) compose phi d phi <= underline(integral)_([a, b]) f compose phi d phi
    $于是就有
    $
        integral_([phi(a), phi(b)]) f - epsilon <= underline(integral)_([a, b]) f compose phi d phi
    $类似的有
    $
        integral_([phi(a), phi(b)]) f + epsilon >= overline(integral)_([a, b]) f compose phi d phi
    $于是有
    $
        integral_([phi(a), phi(b)]) f - epsilon <= underline(integral)_([a, b]) f compose phi d phi <= overline(integral)_([a, b]) f compose phi d phi <= integral_([phi(a), phi(b)]) f + epsilon
    $由于$epsilon$是任取的，那么
    $
        integral_([phi(a), phi(b)]) f = integral_([a, b]) f compose phi d phi
    $
]

#proposition[变量代换公式III][
    $[a, b]$是闭区间，$phi:[a, b]->[phi(a), phi(b)]$是单调递增可微函数，且$phi'$黎曼可积，$f:[phi(a), phi(b)]->RR$是黎曼可积函数，那么$(f compose phi)phi':[a, b]->RR$是$[a, b]$黎曼可积函数，于是有
    $
        integral_([a, b]) (f compose phi)phi' = integral_([phi(a), phi(b)]) f
    $
]
#proof[
    由@corollary:f-dalpha-eq-f-alpha_d，@proposition:change-variable-II 和 @lemma:change-variable-I 可知$(f compose phi)phi'$ 是黎曼可积的

    那么有
    $
        integral_([a, b]) (f compose phi)phi' = integral_([a, b])f compose phi d phi = integral_([phi(a), phi(b)]) f
    $
]

#problem[证明@proposition:part-integrtal][见前]

#problem[证明@lemma:change-variable-I][见前]

#problem[
    $a, b in RR, a < b, f:[a, b]->RR$是黎曼可积函数，$g:[-b, -a]->RR$定义为$g(x) = f(-x)$，证明$g$也是黎曼可积的，且有
    $
        integral_([a, b]) f = integral_([-b, -a])g
    $
]
#proof[
    定义函数$h:[a, b]->[-b, -a]$为$h(x) = -x$，于是$g = f compose h$，取$[a, b]$的分割$parti$，对任意$J in parti$定义集合
    $
        K_J = {-x: x in J}
    $易知所以$K_J$是$[-b, -a]$的分割，记作$T$，任意$J in parti$，都有
    $
        abs(J) = abs(K_J)
    $且
    $
        sup_(x in J)f(x) = sup_(x in K_J)g\
        inf_(x in J)f(x) = inf_(x in K_J)g\
    $于是
    $
        U(f, parti) = U(g, T)\
        L(f, parti) = L(g, T)\
    $所以$g = f compose h$是黎曼可积的，且有
    $
        integral_([a, b])f = integral_([-b, -a])g
    $
]

#problem[
    $[a, b]$是闭区间，$phi:[a, b]->[phi(b), phi(a)]$是单调递减可微函数，且$phi'$黎曼可积，$f:[phi(b), phi(a)]->RR$是黎曼可积函数，那么$(f compose phi)phi':[a, b]->RR$是$[a, b]$黎曼可积函数，于是有
    $
        integral_([a, b]) (f compose phi)phi' = integral_([phi(a), phi(b)]) f
    $
]
#proof[
    令$tau:[-b, -a]->[phi(b), phi(a)]$为$tau(x) = phi(-x)$，那么$tau$是单调递增函数，易知$(f compose tau)tau'$是黎曼可积函数
    $
        integral_([-b, -a]) (f compose tau)tau' = integral_([tau(-b), tau(-a)])f
    $对于左边，根据上一问就有
    $
        integral_([-b, -a]) (f compose tau) tau' &= integral_([-b, -a])f(phi(-x)) phi'(-x) d x\
        &= - integral_([-b, -a])f(phi(-x))phi'(-x)d x\
        &= - integral_([a, b])f(phi(x))phi(x) d x\
        & = - integral_([a, b]) (f compose phi) phi'
    $对于右边有
    $
        integral_([tau(-b), tau(-a)])f = integral_([phi(b), phi(a)])f
    $于是有
    $
        integral_([a, b]) (f compose phi) phi' = integral_([phi(a), phi(b)])f
    $

]









#pagebreak()

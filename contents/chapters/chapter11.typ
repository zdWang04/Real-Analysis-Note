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

== 黎曼积分基本性质
#pagebreak()

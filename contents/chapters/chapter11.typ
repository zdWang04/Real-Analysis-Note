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
]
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




#pagebreak()

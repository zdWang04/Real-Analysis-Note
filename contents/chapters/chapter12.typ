#import "@preview/theorion:0.6.0": *
#import cosmos.fancy: *
#import "../../utils/symbols.typ": *
= 测度空间

== 定义和例子

#lemma[
    $(x_n)_(n=0)^oo subset.eq RR$收敛到$x in RR$当且仅当$lim_(n->oo)d(x_n - x) = 0$，其中$d(x, y) := abs(x - y)$
]<lemma:convergent-seq-d-limit>
#proof[
    + $=>$\
        如果序列收敛到$x$，那么任意$epsilon in RR^+$，存在$N >= 0$，使得任意$n >= N$，都有
        $
            abs(x_n - x) <= epsilon
        $而实数轴上的距离即为$d(x_n, x) = abs(x_n - x)$，这意味这
        $
            lim_(n->oo)d(x_n, x) = 0
        $
    + $arrow.double.l$\
        由于该极限收敛到$0$，那么任意$epsilon in RR^+$，存在$N >= 0$，对于任意$n >= N$，有
        $
            abs(d(x_n, x) - 0) <= epsilon => abs(x_n - x) <= epsilon
        $这说明序列$(x_n)_(n=0)^oo$收敛到$x$
]

#definition[度量空间(Metric spaces)][
    度量空间是一个配备了度量函数$d:X times X ->[0,+oo)$的集合$X$，记作$(X, d)$，$X$中的元素被称为点，满足如下性质
    + $forall x in X, d(x, x) = 0$
    + $forall x, y in X, x != y, d(x, y) > 0$
    + $forall x, y in X, d(x, y) = d(y, x)$
    + $forall x, y, z in X, d(x, z) <= d(x, y) + d(y, z)$

    在度量函数明确时，会将度量空间简称为$X$
]

#corollary[
    度量空间定义中的(1),(2)可以替换为
    $
        forall x, y in X, d(x, y) = 0 <=> x = y
    $
]
#proof[
    + (1),(2)$=>$题设\
        + 若$x = y$，由(1)就有$d(x, y) = d(x, x) = 0$
        + 若$d(x, y) = 0$，若$x != y$，由(2)就有$d(x, y) > 0$，矛盾，所以$x = y$
        综上有$d(x, y) <=> x = y$
    + 题设$=>$(1),(2)\
        任取$x, y in X$，由题设$d(x, y) = 0 <=> x = y$，那么可得(1)；由于$d$的值域是$[0, +oo)$，而只有$x = y$时才有$d(x, y) = 0$，那么当$x != y$时，就有$d(x, y) > 0$，也即(2)

]


#definition[度量空间的子空间][
    $(X, d)$是一个测度空间，$Y subset.eq X$，限制$d$到$Y times Y$上，称为$X$上的度量在$Y$上诱导的度量，新的度量空间$(Y, d|_(Y times Y))$被称作$(X, d)$的子空间
]
#proposition[度量空间的子空间也是一个度量空间]<proposition:subspace-of-metrics-is-metrics>
#proof[
    $(X, d)$是度量空间，$Y subset.eq X$，$d:X times X -> [0, +oo)$在$Y$上的限制为$d|_(Y times Y): Y times Y ->[0, +oo)$

    + 任取$y_1, y_2 in Y$，因为$y_1, y_2 in X$，就有
        $
            d|_(Y times Y)(y_1, y_2) = 0 <=> d(y_1,y_2) = 0 <=> y_1 = y_2
        $
    + 任取$y_1, y_2 in Y$，因为$y_1, y_2 in X$，就有
        $
            d|_(Y times Y)(y_1, y_2) = d(y_1, y_2) = d(y_2, y_1) = d|_(Y times Y)(y_2, y_1)
        $
    + 任取$y_1, y_2, y_3 in Y$，因为$y_1, y_2, y_3 in Y$，就有
        $
            d|_(Y times Y)(y_1, y_3) = d(y_1, y_3) <= d(y_1, y_2) + d(y_2, y_3) = d|_(Y times Y)(y_1, y_2) + d|_(Y times Y)(y_2, y_3)
        $

    于是$(Y, d|_(Y times Y))$也是一个度量空间
]

#definition[各种度量函数][
    + $RR$上的标准度量
        $
            d(x, y) = abs(x - y)
        $
    + $RR^n$上的欧式度量($l^2$距离)
        $
            d_(l^2)((x_1,...,x_n), (y_1,...,y_n)) = (sum_(i=1)^n (x_i - y_i)^2)^(1/2)
        $其中，$RR^n = {(x_1,...,x_n): x_1,...,x_n in RR}, n in ZZ^+$，另外$(RR^n, d_(l^2))$被称作$n$-维欧式空间
    + $RR^n$上的出租车度量($l^1$距离)
        $
            d_(l^1)((x_1,...,x_n), (y_1,...,y_n)) = sum_(i=1)^n abs(x_i - y_i)
        $
    + $RR^n$上的上确界范数度量(Sup norm metric)
        $
            d_(l^1)((x_1,...,x_n), (y_1,...,y_n)) = sup{abs(x_i - y_i): 1<=i<=n}
        $

    以上的度量函数都是$l^p, p in RR_(>=1)$度量的特例

    5. $X$上的离散度量
        $
            d_(disc) = cases(0 &\, x = y, 1 &\, x != y)
        $$X$是任意集合
]

#definition[度量空间上序列的收敛][
    $m in ZZ$，$(X, d)$是度量空间，令$(x_n)_(n=m)^oo subset.eq X$，$x in X$，称$(x_n)_(n=m)^oo$相对于度量$d$收敛到$x in X$，当且仅当极限
    $
        lim_(n->oo)d(x_n, x) = 0
    $
]

#proposition[$l^1, l^2, l^oo$等价][
    $RR^n$是欧式空间，$(bold(x)_k)_(k=m)^oo subset.eq RR^n$，其中$bold(x)_k = (x^k_1, x^k_2,...,x^k_n)$，$bold(x) in RR^n$，将$bold(x)$的第$j$个分量记作$x_j$，下列的命题是等价的
    + $(bold(x)_k)_(k=m)^oo$相对于$d_(l^2)$度量收敛到$bold(x)$
    + $(bold(x)_k)_(k=m)^oo$相对于$d_(l^1)$度量收敛到$bold(x)$
    + $(bold(x)_k)_(k=m)^oo$相对于$d_(l^oo)$度量收敛到$bold(x)$
    + 对任意$1 <= j <= n$，序列$(x_j^k)_(k=m)^oo$收敛到$x_j$

]<proposition:l1-l2-loo-eq>

#proposition[离散度量下的收敛][
    $X$是任意集合，$d_(disc)$是$X$上的离散度量，$(x_n)_(n=m)^oo subset.eq RR$，$x in X$，那么$(x_n)_(n=m)^oo$相对于$d_(disc)$度量收敛到$x$，当且仅当
    $
        exists N >= m, forall n >= N, x_n = x
    $
]<proposition:disc-metric-convergent>

#proposition[极限的唯一性][
    $(X, d)$是度量空间，$(x_n)_(n=m)^oo subset.eq X$，$x, x' in X$，如果$(x_n)_(n=m)^oo$相对于$d$度量收敛到$x, x'$，那么有$x = x'$
]<proposition:uniqueness-of-limit-metric-space>

#problem[证明@lemma:convergent-seq-d-limit][见前]
#problem[验证$(RR, d_(l^1))$是度量空间]
#proof[
    + 任选$x, y in RR$，如果$d(x, y) = abs(x - y) = 0$，那么有$x = y$，如果$x = y$，那么$d(x, y) = abs(x - y) = 0$
    + 任选$x, y in RR$，有$abs(x - y) = abs(y - z)$，所以$d(x, y) = d(y - x)$
    + 任选$x, y , z in RR$，有
        $
            abs(x - z) <= abs(x - y) + abs(y - z)
        $所以
        $
            d(x, z) <= d(x, y) + d(y, z)
        $
    综上$(RR, d_(l^1))$是度量空间
]

#problem[
    $X$是集合，$d:X times X -> [0, +oo)$是函数，分别举出违背度量空间4个条件但满足其他条件的例子
]
#proof[
    + 只违背(1)
        令$X = RR$
        $
            d(x, y) := cases(0.5 &\, x = y, 1 &\, x != y)
        $
    + 只违背(2)
        令
        $
            d(x, y) eq.triple 0
        $
    + 只违背(3)
        令
        $
            d(x, y) = cases(0 &\, x = y, 1 &\, x > y, 2 &\, x < y)
        $
    + 只违背(4)
        取$X = {1, 2, 3}$，规定
        $
            d(1, 1) = d(2, 2) = d(3, 3) = 0\
            d(1, 2) = d(2, 1) = 1\
            d(2, 3) = d(3, 2) = 1\
            d(1, 3) = d(3, 1) = 4
        $易有
        $
            d(1, 3) = 4 > d(1, 2) + d(2, 3) = 2
        $
]

#problem[证明@proposition:subspace-of-metrics-is-metrics][见前]

#problem[证明$(RR^n, d_(l^2))$上的三角不等式]
#proof[
    $(a_1,dots,a_n), (b_1,dots,b_n) in RR^n$，恒等式已验证
    $
        (sum_(i=1)^n a_i b_i)^2 + 1/2 sum_(i=1)^n sum_(j=1)^n (a_i b_j - a_j b_i)^2 = (sum_(i=1)^n a^2_i) (sum_(i=1)^n b^2_j)
    $由于
    $
        1/2 sum_(i=1)^n sum_(j=1)^n (a_i b_j - a_j b_i)^2 >= 0
    $那么就有
    $
        0 <= (sum_(i=1)^n a_i b_i)^2 <= (sum_(i=1)^n a^2_i) (sum_(i=1)^n b^2_j)
    $于是有
    $
        abs(sum_(i=1)^n a_i b_i) <= (sum_(i=1)^n a^2_i)^(1/2) (sum_(j=1)^n b^2_j)^(1/2)
    $该不等式为*Cauchy–Schwarz不等式*

    由于
    $
        sum_(i=1)^n (a_i + b_i)^2 &= sum_(i=1)^n a_i^2 + sum_(i=1)^n b_i^2 + 2sum_(i=1)^n a_i b_i\
        &<= sum_(i=1)^n a_i^2 + sum_(i=1)^n b_i^2 + 2 (sum_(i=1)^n a_i^2)^(1/2) (sum_(j=1)^n b_j^2)^(1/2)\
        &= ((sum_(i=1)^n a_i^2)^(1/2) + (sum_(i=1)^n b_i^2)^(1/2) )^2
    $于是就有
    $
        (sum_(i=1)^n (a_i + b_i)^2)^(1/2) <= (sum_(i=1)^n a_i^2)^(1/2) + (sum_(i=1)^n b_i^2)^(1/2)
    $
]

#problem[验证$(RR^n, d_(l^2))$是度量空间]
#proof[
    + 任取$bold(x), bold(y) in RR^n$，如果$bold(x) = bold(y)$，那么有
        $
            forall j, x_j = y_j => (x_j - y_j)^2 = 0 => d_(l^2)(bold(x), bold(y))=0
        $如果$d_(l^2)(bold(x), bold(y)) = 0$，由于$forall j, (x_j - y_j)^2 >=0$，那么只能是$x_j - y_j=0 => x_j = y_j => bold(x) = bold(y)$
    + 由于$forall j, (x_j - y_j)^2 = (y_j - x_j)^2$，那么$d_(l^2)(bold(x), bold(y)) = d_(l^2)(bold(y), bold(x))$
    + 任取$bold(x), bold(y), bold(z) in RR^n$，令$a_i = x_i - y_i, b_i = y_i - z_i$，于是$a_i + b_i = x_i - z_i$，由
        $
            (sum_(i=1)^n (a_i + b_i)^2)^(1/2) <= (sum_(i=1)^n a_i^2)^(1/2) + (sum_(i=1)^n b_i^2)^(1/2)
        $就有
        $
            (sum_(i=1)^n (x_i - z_i)^2)^(1/2) <= (sum_(i=1)^n (x_i - y_i)^2)^(1/2) + (sum_(i=1)^n (y_i - z_i)^2)^(1/2)
        $这说明
        $
            d_(l^2)(bold(x), bold(z)) <= d_(l^2)(bold(x), bold(y)) + d_(l^2)(bold(y), bold(z))
        $
]

#problem[验证$(RR^n, d_(l^1))$是度量空间]
#proof[
    + 任取$bold(x), bold(y) in RR^n$，如果$d(bold(x), bold(y)) = 0$，那么
        $
            sum_(i=1)^n abs(x_i - y_i) = 0
        $由于每一项非负，那么只能是$forall j, x_j - y_j = 0 => x_j = y_j => bold(x) = bold(y)$

        如果$bold(x) = bold(y)$，那么$forall j, x_j = y_j => abs(x_j - y_j) = 0 => d(bold(x), bold(y)) = 0$
    + 由于$abs(x_j - y_j) = abs(y_j - x_j)$，那么求和的每一项都相等，所以$d(bold(x), bold(y)) = d(bold(y), bold(x))$
    + 任取$bold(x), bold(y), bold(z) in RR^n$，对任意$j$，都有
        $
            abs(x_j - z_j) <= abs(x_j - y_j) + abs(y_j - z_j)
        $于是
        $
            d(bold(x), bold(z)) <= d(bold(x), bold(y)) + d(bold(y), bold(z))
        $
]

#problem[
    $bold(x), bold(y) in RR^n$，证明
    $
        d_(l^2)(bold(x), bold(y)) <= d_(l^1)(bold(x), bold(y)) <= sqrt(n)d_(l^2)(bold(x), bold(y))
    $
]
#proof[
    有
    $
        d_(l^2)(bold(x), bold(y)) & = sqrt(sum_(i=1)^n (x_i - y_i)^2) &=> d_(l^2)(bold(x), bold(y))^2 = sum_(i=1)^n (x_i - y_i)^2\
        sqrt(n) d_(l^2)(bold(x), bold(y)) & = sqrt(n sum_(i=1)^n (x_i - y_i)^2) &=> n d_(l^2)(bold(x), bold(y))^2 = n sum_(i=1)^n (x_i - y_i)^2\
        d_(l^1)(bold(x), bold(y)) & = sum_(i=1)^n abs(x_i - y_i) &=> d_(l^1)(bold(x), bold(y))^2 = (sum_(i=1)^n abs(x_i - y_i))^2
    $由于二者非负，令$t_i = abs(x_i - y_i)$，那么
    $
        d_(l^2)(bold(x), bold(y))^2 & = sum_(i=1)^n t_i^2 \
        d_(l^1)(bold(x), bold(y))^2 & = (sum_(i=1)^n t_i)^2 = sum_(i=1)^n t_i^2 + 2sum_(i=1)^n sum_(j=i+1)^n t_i t_j >= sum_(i=1)^n t_i^2 = d_(l^2)(bold(x), bold(y))^2
    $由于度量非负，就有
    $
        d_(l^1)(bold(x), bold(y)) >= d_(l^2)(bold(x), bold(y))
    $

    令$t_i = (x_i - y_i)$，对$bold(t)$和$bold(1)$使用Cauchy–Schwarz 不等式就有
    $
        d_(l^1)(bold(x), bold(y)) = sum_(i=1)^n abs(t_i) <= abs(sum_(i=1)^n t_i) <= (sum_(i=1)^n 1^2)^(1/2) (sum_(i=1)^n t_i^2)^(1/2)= sqrt(n) d_(l^2)(bold(x), bold(y))
    $综上就有
    $
        d_(l^2)(bold(x), bold(y)) <= d_(l^1)(bold(x), bold(y)) <= sqrt(n)d_(l^2)(bold(x), bold(y))
    $
]

#problem[验证$(RR^n, d_(l^oo))$是度量空间]
#proof[
    + 任选$bold(x), bold(y) in RR^n$，如果$bold(x) = bold(y)$，那么$forall j, x_j = y_j => abs(x_j - y_j) = 0 => sup{0,dots,0} = 0$，所以$d(bold(x), bold(y)) = 0$；如果$d(bold(x), bold(y)) = 0$，那么$sup{abs(x_j - y_j):1<=j<=n} = 0$，但是绝对值是非负的，那么$forall j, abs(x_j - y_j) = 0 => x_j = y_j => bold(x) = bold(y)$
    + 由于$forall j, abs(x_j - y_j) = abs(y_j - x_j)$，那么$d(bold(x), bold(y))= d(bold(y), bold(x))$
    + 任选$bold(x), bold(y), bold(z)$，由于在一个有限集合中取上确界，所以总能取到集合内元素作为上确界，那么存在$1 <= c <= n$，使得
        $
            d(bold(x), bold(z)) = abs(x_c - z_c)
        $接着有
        $
            abs(x_c - z_c) <= abs(x_c - y_c) + abs(y_c - z_c)
        $对于不等式右边的两项有
        $
            d(bold(x), bold(y)) = sup_(1<=j<=n)abs(x_j - y_j) >= abs(x_c - y_c)\
            d(bold(y), bold(z)) = sup_(1<=j<=n)abs(y_j - z_j) >= abs(y_c - z_c)\
        $于是有
        $
            d(bold(x), bold(z)) <= abs(x_c - y_c) + abs(y_c - z_c) <= d(bold(x), bold(y)) + d(bold(y), bold(z))
        $
]

#problem[
    任意$bold(x), bold(y) in RR^n$，证明
    $
        1/sqrt(n) d_(l^2)(bold(x), bold(y)) <= d_(l^oo)(bold(x), bold(y)) <= d_(l^2)(bold(x), bold(y))
    $
]
#proof[
    由于$n in NN$，对于有限集合总能取到集合内元素作为上确界，那么存在$1<=c<=n$使得
    $
        d_(l^oo)(bold(x), bold(y)) = abs(x_c - y_c)
    $于是就有
    $
        sum_(i=1)^n abs(x_i - y_i)^2 <= n abs(x_c - y_c)^2
    $所以有
    $
        sqrt(sum_(i=1)^n abs(x_i - y_i)^2) <= sqrt(n) abs(x_c - y_c)
    $于是
    $
        1/sqrt(n) d_(l^2)(bold(x), bold(y)) <= d_(l^oo)(bold(x), bold(y))
    $由于
    $
        sum_(i=1)^n abs(x_i - y_i)^2 = sum_(i != c)^n abs(x_i - y_i)^2 + abs(x_c - y_c)^2
    $$sum_(i != c)^n abs(x_i - y_i)^2$非负，所以
    $
        sum_(i=1)^n abs(x_i - y_i)^2 >= abs(x_c - y_c)^2
    $所以
    $
        d_(l^2)(bold(x), bold(y)) = sqrt(sum_(i=1)^n abs(x_i - y_i)^2) >= abs(x_c - y_c) = d_(l^oo)(bold(x), bold(y))
    $于是有
    $
        1/sqrt(n) d_(l^2)(bold(x), bold(y)) <= d_(l^oo)(bold(x), bold(y)) <= d_(l^2)(bold(x), bold(y))
    $
]

#problem[验证$(X, d_disc)$是度量空间]
#proof[
    + 任取$x, y in X$，如果$x = y$，那么$d(x, y) = 0$；如果$d(x, y) = 0$，那么$x = y$
    + 任取$x, y in X$，如果$x != y$，那么$d(x, y) = d(y, x) = 1$，如果$x = y$，那么$d(x, y) = d(y, x) = 0$
    + 任取$x, y, z in X$，如果$x = z$，有
        $
            d(x, z) = 0 <= d(x, y) + d(y, z)
        $如果$x != z$，那么$x,y$和$y,z$不可能同时相等，就有
        $
            1 <= 1 + 0
        $
]

#problem[证明@proposition:l1-l2-loo-eq]
#proof[
    使用$x^k_i$表示序列中第$k$个点的第$i$个分量

    + $(1) => (2)$\
        由于$(bold(x)_k)_(k=m)^oo$相对于$d_(l^2)$收敛到$bold(x)$，那么
        $
            lim_(k->oo) sqrt(sum_(i=1)^n abs(x^k_i - x_i)) = 0
        $由极限定律有
        $
            lim_(k->oo) sum_(i=1)^n abs(x^k_i - x_i) = 0
        $这说明相对于$d_(l^1)$收敛到$bold(x)$
    + $(2) => (3)$\
        由于$(bold(x)_k)_(k=m)^oo$相对于$d_(l^1)$收敛到$bold(x)$，那么
        $
            lim_(k->oo) d_(l^1)(bold(x)_k, bold(x)) = 0
        $由于总有
        $
            0<= d_(l^oo)(bold(x)_k, bold(x)) <= d_(l^2)(bold(x)_k, bold(x)) <= d_(l^1)(bold(x)_k, bold(x))
        $由夹逼就有
        $
            0 <= lim_(k->oo)d_(l^oo)(bold(x)_k, bold(x)) <= lim_(k->oo)d_(l^1)(bold(x)_k, bold(x)) = 0
        $于是相对于$d_(l^oo)$收敛到$bold(x)$
    + $(3) => (4)$\
        由于$(bold(x)_k)_(k=m)^oo$相对于$d_(l^oo)$收敛到$bold(x)$，那么对于任意的$epsilon in RR^+$，存在$N >=m$，任意的$n >= N$都有
        $
            sup_(1<=j<=n) abs(x^n_j - x_j) <= epsilon
        $由于任意$1 <= j <= n$，都有
        $
            abs(x^n_j - x_j) <= sup_(1<=j<=n) abs(x^n_j - x_j) <= epsilon
        $这说明每一个坐标组成的序列$(x^k_j)_(k=m)^oo$都收敛到$x_j$
    + $(4)=>(1)$\
        由于每一个坐标都对应收敛到$x_j$，于是有
        $
            forall 1<=j<=n, lim_(k->oo) abs(x^k_j - x_j) = 0
        $由极限定律有
        $
            forall 1<=j<=n, lim_(k->oo) (x^k_j - x_j)^2 = 0
        $于是
        $
            lim_(k->oo) sum_(j=1)^n (x^k_j - x_j)^2 = sum_(j=1)^n lim_(k->oo) (x^k_j - x_j)^2 = 0
        $所以
        $
            lim_(k->oo)d_(l^2)(bold(x)_k, bold(x)) = lim_(k->oo)sqrt(sum_(j=1)^n (x^k_j - x_j)^2) = 0
        $说明相对于$d_(l^2)$收敛到到$bold(x)$

    综上，上述四个命题等价
]

#problem[证明@proposition:disc-metric-convergent]
#proof[
    + $=>$\
        由于$(x_n)_(n=m)^oo$相对于$d_disc$收敛到$x$，那么
        $
            forall epsilon in RR^+, exists N >= m, forall n >= N, d_disc (x_n, x) <= epsilon
        $由$d_disc$的定义，只有在$x_n = x$时，$d_disc (x_n, x) = 0$，此时对任意$epsilon$，都有$d_disc (x_n, x) = 0 < epsilon$
    + $arrow.double.l$\
        $
            exists N >= m, forall n >= N, x_n = x
        $于是有
        $
            d_disc (x_n, x) = 0
        $对任意$epsilon in RR^+$，都有
        $
            d_disc (x_n, x) = 0 < epsilon
        $所以
        $
            forall epsilon in RR^+, exists N >= m, forall n >= N, d_disc (x_n, x) <= epsilon
        $成立，也即相对于$d_disc$收敛到$x$
]

#problem[证明@proposition:uniqueness-of-limit-metric-space]
#proof[
    由于$(x_n)_(n=m)^oo$相对于$d$收敛到$x, x'$，那么对于任意的$epsilon in RR^+$有
    $
        exists N_1 >= m, forall n >= N_1, d(x_n, x) <= epsilon/2\
        exists N_2 >= m, forall n >= N_2, d(x_n, x') <= epsilon/2
    $取$N = max(N_1, N_2)$，当$n >= N$时有
    $
        d(x_n, x) + d(x_n, x') <= epsilon
    $有度量函数的非负性和三角不等式有
    $
        0 <= d(x, x') <= epsilon
    $由于$epsilon$是任取的，那么
    $
        d(x, x') = 0
    $进而有
    $
        x = x'
    $这说明度量空间下的极限如果存在则唯一
]

#problem[
    定义集合
    $
        X := {bold(a) = (a_n)_(n=0)^oo : sum_(n=0)^oo abs(a_n) < oo}
    $定义$X$上的$l^1, l^oo$距离分别为
    $
         d_(l^1) (bold(a), bold(b)) & := sum_(n=0)^oo abs(a_n - b_n) \
        d_(l^oo) (bold(a), bold(b)) & := sup_(n in NN)abs(a_n - b_n)
    $证明：
    + $(X, d_(l^1))$是度量空间
    + $(X, d_(l^oo))$是度量空间
    + 存在$(bold(x)_k)_(k=1)^oo subset.eq X$(这是一个序列的序列)，相对于$d_(l^oo)$收敛，但是相对于$d_(l^1)$发散
    + $(bold(x)_k)_(k=1)^oo subset.eq X$如果相对于$d_(l^1)$收敛，那么一定相对于$d_(l^oo)$收敛
]
#proof[
    + 任选$bold(x), bold(y) in X$，如果$d(bold(x), bold(y)) = 0$，那么有
        $
            sum_(n=0)^oo abs(a_n - b_n) = 0 => forall n in NN, abs(a_n - b_n) = 0 => a_n = b_n
        $所以$bold(x) = bold(y)$；如果$bold(x) = bold(y)$，那么
        $
            forall n in NN, a_n = b_n => abs(a_n - b_n) = 0 => sum_(n=0)^oo abs(a_n - b_n) = d(bold(x), bold(y)) = 0
        $

        由于$forall n in NN, abs(a_n - b_n) = abs(b_n - a_n)$，那么$d(bold(x), bold(y)) = d(bold(y), bold(x))$

        任选$bold(x), bold(y), bold(z) in X$，对任意$n in NN$都有
        $
            abs(x_n - z_n) <= abs(x_n - y_n) + abs(y_n - z_n)
        $于是
        $
            sum_(n=0)^oo abs(x_n - z_n) <= sum_(n=0)^oo abs(x_n - y_n) + sum_(n=0)^oo abs(y_n - z_n)
        $所以
        $
            d(bold(x), bold(z)) <= d(bold(x), bold(y)) + d(bold(y), bold(z))
        $
    + 任选$bold(x), bold(y) in X$，如果$d(bold(x), bold(y)) = 0$，那么就有
        $
            forall n in NN,0 <= abs(x_n - y_n) <= sup_(n in NN)abs(x_n - y_n) = 0
        $所以$forall n in NN, x_n = y_n$，于是$bold(x) = bold(y)$；如果$bold(x) = bold(y)$，那么
        $
            forall n in NN, a_n = b_n => abs(a_n - b_n) = 0
        $所以
        $
            sup_(n in NN)abs(a_n - b_n) = d(bold(x), bold(y)) = 0
        $
        由于$forall n in NN, abs(a_n - b_n) = abs(b_n - a_n)$，那么$d(bold(x), bold(y)) = d(bold(y), bold(x))$

        对任意$n in NN$都有
        $
            abs(x_n - z_n) <= abs(x_n - y_n) + abs(y_n - z_n)
        $取上确界有
        $
            sup_(n in NN) abs(x_n - z_n) <= abs(x_n - y_n) + abs(y_n - z_n)
        $由于
        $
            abs(x_n - y_n) & <= sup_(n in NN)abs(x_n - y_n) \
            abs(y_n - z_n) & <= sup_(n in NN)abs(y_n - z_n)
        $于是
        $
            sup_(n in NN) abs(x_n - z_n) <= sup_(n in NN)abs(x_n - y_n) + sup_(n in NN)abs(y_n - z_n)
        $所以
        $
            d(bold(x), bold(z)) <= d(bold(x), bold(y)) + d(bold(y), bold(z))
        $
    + 取序列的序列$(bold(x)_k)_(k=1)^oo subset.eq X$，其中每一项是一个序列，对于第$k$个序列，每一项满足
        $
            x^k_n := cases(1/(k+1) &\, n <= k, 0 &\, n > k)
        $那么在$d_(l^oo)$下收敛到$bold(0)$
        $
            d_(l^oo) (bold(x)_k, bold(0)) = 1/(k+1)
        $易知$k->oo$时，$d_(l^oo) (bold(x)_k, bold(0))->0$；

        但在$d_(l^1)$下，不收敛到$0$，
        $
            d_(l^1) (bold(x)_k, bold(0)) = k/(k+1)
        $$k->oo, d_(l^1) (bold(x)_k, bold(0)) -> 1$

    + 如果序列在$l^1$下收敛，假设收敛到$bold(c) in X$，那么
        $
            forall epsilon in RR^+, exists N >= 1, forall k >= N, d_(l^1) (bold(x)_k, bold(c)) <= epsilon
        $进而有
        $
            d_(l^oo)(bold(x)_k, bold(c)) = sup_(n in NN)abs(x_n - c_n) <= sum_(n in NN)abs(x^k_n - c_n) <= epsilon
        $所以也相对于$d_(l^oo)$收敛
]

#problem[
    $(X, d)$是度量空间，$(x_n)_(n=1)^oo, (y_n)_(n=0)^oo subset.eq X$，$(x_n)_(n=0)^oo$和$(y_n)_(n=0)^oo$分别收敛到$x, y in X$，那么
    $
        lim_(n->oo) d(x_n, y_n) = d(x, y)
    $
]
#proof[
    由于两个序列都收敛，那么
    $
        lim_(n->oo)d(x_n, x) = 0\
        lim_(n->oo)d(y_n, y) = 0\
    $对于任意$n in NN$，有
    $
        d(x_n, y_n) <= d(x_n, x) + d(x, y) + d(y_n, y)
    $那么
    $
        d(x_n, y_n) - d(x, y) <= d(x_n, x) + d(y_n, y)
    $同时也有
    $
        d(x, y) <= d(x_n, x) + d(x_n, y_n) + d(y_n, y)
    $所以有
    $
        d(x_n, y_n) - d(x, y) >= -(d(x_n, x) + d(y_n, y))
    $综上就有
    $
        0 <= abs(d(x_n, y_n) - d(x, y)) <= d(x_n, x) + d(y_n, y)
    $由夹逼就有
    $
        lim_(n->oo) d(x_n, y_n) - d(x, y) = 0 => lim_(n->oo)d(x_n, y_n) = d(x, y)
    $
]

== 度量空间上的点集拓扑

#definition[度量空间上的球][
    $(X, d)$是度量空间，$x_0 in X, r in RR^+$，定义在度量函数$d$下的、以$x_0$为中心、以$r$为半径的球为集合
    $
        B_((X, d))(x_0, r) := {x in X: d(x_0, x) < r}
    $当度量空间明确时，简记为$B(x_0, r)$
]

#definition[内部(Interior)、外部(Exterior)和边界(Boundary)][
    $(X, d)$是度量空间，$E subset.eq X$，$x_0 in X$，称
    + $x_0$是$E$的内部点$<=> exists r in RR^+, B(x_0, r) subset.eq E$\
        $E$的所有内部点组成的集合称为$E$的内部，记作$int(E)$
    + $x_0$是$E$的外部点$<=> exists r in RR^+, E inter B(x_0, r) = emptyset$\
        $E$的所有外部点组成的集合称为$E$的外部，记作$ext(E)$
    + $x_0$是$E$的边界点$<=> x_0$既不是外部点，也不是内部点\
        $E$的所有边界点组成的集合称为$E$的边界，记作$partial E$
]

#lemma[内外边的三歧性][
    $(X, d)$是度量空间，$E subset.eq X$，任意$x_0 in X$，那么
    + $x_0 in int(E)$
    + $x_0 in ext(E)$
    + $x_0 in partial E$

    三个命题同时只有一个成立
]
#proof[
    + 存在性\
        任取$x_0 in X$，考虑$x_0 in int(E)$和$x_0 in.not int(E)$两种情况；前者说明$x_0$是内部点；后者的情况下，如果$x_0 in ext(E)$，那么$x_0$是外部点，如果$x_0 in.not ext(E)$，那么由定义$x_0$是边界点
    + 互斥性\
        假设$x_0$同时是内部点和外部点，那么
        $
            exists B(x_0, r) subset.eq E and exists B(x_0, m) inter E = emptyset
        $取$t = min(r, m)$，就有
        $
            B(x_0, t) & subset.eq B(x_0, r) and B(x_0, t) subset.eq B(x_0, m) \
                      & => B(x_0, t) subset.eq B(x_0, r) inter B(x_0, m)
        $所以
        $
            B(x_0, t) subset.eq E and B(x_0, t) inter E = emptyset
        $这说明$B(x_0, t) = emptyset$，但是总有$x_0 in B(x_0, t)$，矛盾，所以不可能同时是内外点

        由边界点的定义，不可能同时内部点和边界点，不可能同时是外部点和边界点

    综上，三歧性得证
]


#definition[闭包][
    $(X, d)$是度量空间，$E subset.eq X$，令$x_0 in X$是一个点，称$x_0$是$E$的黏附点，当且仅当
    $
        forall r in RR^+, B(x_0, r) inter E != emptyset
    $所有黏附点组成的集合称作$E$的闭包，记作$overline(E)$
]

#proposition[闭包、内外部和边界的关系][
    $(X, d)$是度量空间，$E subset.eq X$，$x_0 in X$是一个点，下列命题等价
    + $x_0 in overline(E)$
    + $exists (x_n)_(n=1)^oo subset.eq E, lim_(n->oo)d(x_n, x_0) = 0$
    + $x_0 in int(E) or x_0 in partial E$
]<proposition:closure-ext-int-bond-relation>
#proof[
    + $(1)=>(2)$\
        由于$x_0 in overline(E)$，那么
        $
            forall r in RR^+, B(x_0, r) inter E != emptyset
        $对任意正整数，定义集合
        $
            X_n := B(x_0, 1/n) inter E = {x in E: d(x, x_0) < 1/n}
        $由于任意$X_n$非空，由选择公理可得序列$(x_n)_(n=1)^oo subset.eq E$，其中每一项$x_n in X_n$，那么有
        $
            forall n in ZZ^+, 0 <= d(x_n, x_0) < 1/n
        $由夹逼有
        $
            lim_(n->oo) d(x_n, x_0) = 0
        $所以确实存在序列$(x_n)_(n=1)^oo subset.eq E$收敛到$x_0$
    + $(2) => (3)$
        由于存在序列$(x_n)_(n=1)^oo subset.eq E$收敛到$x_0$，那么
        $
            forall epsilon in RR^+, exists N >= 1, forall n > N, d(x_n, x_0) < epsilon
        $取序列$(x_n)_(n=N+1)^oo$，该序列的元素都在$E$中，且都满足$d(x_n, x_0) < epsilon$，所以
        $
            (x_n)_(n=N+1)^oo subset.eq (B(x_0, epsilon) inter E)
        $这说明存在正实数$epsilon$，使得
        $
            B(x_0, epsilon) inter E != emptyset
        $所以$x_0$一定不是外部点，由三歧性，$x_0 in int(E) or x_0 in partial E$

    + $(3)=>(1)$\
        $x_0 in int(E) or x_0 in partial E$，有三歧性可知$x_0 in.not ext(E)$，那么任意$r in RR^+$，$B(x_0, r) inter E != emptyset$，说明$x_0 in overline(E)$
]

#corollary[
    $(X, d)$是度量空间，$E subset.eq X$，那么
    $
        overline(E) = int(E) union partial E = X without ext(E)
    $
]
#proof[
    由于$x in overline(E) <=> x in int(E) or x in partial E$，那么
    $
        overline(E) = int(E) union partial E
    $由三歧性
    $
        int(E) union partial E = X without ext(E)
    $所以
    $
        overline(E) = int(E) union partial E = X without ext(E)
    $
]

#definition[开集和闭集][
    $(X, d)$是度量空间，$E subset.eq X$，称
    + $E$为闭集，当且仅当$partial E subset.eq E$
    + $E$为开集，当且仅当$partial E inter E = emptyset$
    + $E$既不是开集也不是闭集，当且仅当$partial E inter E != emptyset and exists x_0 in partial E, x_0 in.not E$

]

#remark[开闭不是对立概念][
    开闭并不是相对的概念，一个集合也可以同时是开集和闭集，比如度量空间$(X, d)$中，整个空间$X$即是开集也是闭集

    由于任意$x_0 in X$和任意$r in RR^+$，都有$B(x_0, r) subset.eq X$，所以$x_0 in int(X)$，易有$forall x in int(X), x in X$，那么$X = int(X)$，由三歧性，$ext(X) = partial X = emptyset$，所以$partial X = emptyset subset.eq X$，这说明$X$是闭集，综上$X$既是开集也是闭集

    $emptyset$既是开集也是闭集，由于命题$forall x in emptyset, x in int(emptyset)$空真，所以自动成立，这说明$emptyset$是开集，所以$partial emptyset subset.eq emptyset$，这说明$partial emptyset = emptyset$，所以$partial emptyset subset.eq emptyset$，这说明$emptyset$是开集
]

#proposition[开闭集的基本性质][
    $(X, d)$是度量空间，有下列命题成立
    + $E subset.eq X$，$E$是开的$<=> E = int(E)$
    + $E subset.eq X$，$E$是闭的$<=> E = overline(E)$
    + $forall x_0 in X, forall r in RR^+, B(x_0, r)$是开的，集合${x in X: d(x_0, x) <= r}$是闭的
    + $x_0 in X, {x_0}$是闭集
    + $E subset.eq X$，$E$是开的$<=> X without E$是闭的
    + (开/闭集对有限交/并封闭) $E_1, dots, E_n$都是$X$的子集，且都是开集，那么$inter.big_(i=1)^n E_i$也是开集；$F_1, dots, F_n$都是$X$的子集，且都是闭集，那么$union.big_(i=1)^n E_i$也是闭集
    + (开/闭集对任意并/交封闭) $I$为任意指标集，${E_alpha}_(alpha in I)$中每个集合都是$X$的子集，且都是开集，那么$union.big_(alpha in I)E_alpha$也是开集；${F_alpha}_(alpha in I)$都是$X$的子集，且都是闭集，那么$inter.big_(i=1)^n E_i$也是闭集
    + $E subset.eq X$，那么$int(E)$是包含$E$的最大开集；$overline(E)$是包含$E$的最小闭集
]<proposition:closed-open-property>

#problem[
    $(X, d)$是使用离散度量的度量空间，$E subset.eq X$，那么$int(E) = E, ext(E) = X without E, partial E = emptyset$
]
#proof[
    易有$int(E) subset.eq E$，任意$x_0 in E$，存在$1 > 0$，使得
    $
        B(x_0, 1) = {x_0} subset.eq E
    $于是$x_0 in int(E)$，这说明$E = int(E)$

    易有$E subset.eq overline(E)$，任取$x_0 in overline(E)$，那么有
    $
        forall epsilon in RR^+, exists y = x_0 in E, d(x_0, y) = 0 < epsilon
    $这说明$x_0 in E$，那么$E = overline(E)$

    由于$overline(E) = int(E) union partial E$，那么$partial E = emptyset$，由于
    $
        overline(E) = X without ext(E)
    $所以
    $
        ext(E) = X without overline(E) = X without E
    $
]

#problem[证明@proposition:closure-ext-int-bond-relation][见前]

#problem[证明@proposition:closed-open-property]
#proof[
    + $=>$\
        由于$E$是开的，那么$partial E inter E = emptyset$，易有$int(E) subset.eq E$，任选$x_0 in E$，如果$x_0$是外部点，那么存在$r in RR^+$，使得$B(x_0, r) inter E = emptyset$，但是总有$x_0 in B(x_0, r)$，那么交集不可能为空，所以$x_0$不是外部点；如果$x_0$是边界点，那么$x_0 in E inter partial E$，矛盾，由三歧性，只能是$x_0 in int(E)$，所以$E subset.eq int(E)$，综上有$E = int(E)$

        $arrow.double.l$\
        假设$partial E inter E != emptyset$，那么取$x in partial E inter E$，由于$E = int(E)$，所以$x in int(E)$，但是$x in partial E$，与三歧性矛盾，所以$partial E inter E = emptyset$，所以$E$是开集
    + $=>$\
        由于$E$是闭集，那么$partial E subset.eq E$，任取$x in overline(E)$，由于$overline(E) = partial E union int(E)$，如果$x in partial E$，那么$x in E$；如果$x in int(E)$，由于$int(E) subset.eq E$，那么$x in E$，所以$overline(E) subset.eq E$，易有$E subset.eq overline(E)$，所以$E = overline(E)$

        $arrow.double.l$\
        如果$E = overline(E)$，由于$overline(E) = int(E) union partial E$，所以$E = int(E) union partial E$，所以$partial E subset.eq E$，所以$E$是闭集

    + 任意$x_0 in X, r in RR^+$
        + 开球为$B(x_0, r)$，易有$int(B(x_0, r)) subset.eq B(x_0, r)$，只需证明$B(x_0, r) subset.eq int(B(x_0, r))$，任取$y in B(x_0, r)$，就有
            $
                d(y, x_0) < r
            $令$s = r - d(y, x_0)$，新的开球为$B(y, s)$，那么任取$z in B(y, s)$，就有
            $
                d(z, y) < s - d(y, x_0)
            $于是
            $
                d(z, x_0) < s
            $说明存在$s$使得$B(y, s) subset.eq B(x_0, r)$，所以$y in int(B(x_0,r ))$，所以$B(x_0, r) subset.eq int(B(x_0, r))$，那么$B(x_0, r) = int(B(x_0, r))$，所以开球是开集
        + 令闭球为$T = {x in X: d(x, x_0) <= r}$，易有$T subset.eq overline(T)$，接下来只需证明$overline(T) subset.eq T$即可，任取$y in overline(T)$，由于
            $
                forall s in RR^+, B(y, s) inter T != emptyset
            $对正整数$n$，令$s = 1/n$，定义$x_n in T$满足
            $
                d(x_n, y) < 1/n
            $于是$n->oo, x_n->y$，而且
            $
                forall n in ZZ^+, d(x_n, x_0) <= r
            $于是
            $
                forall n in ZZ^+, d(y, x_0) < r + 1/n
            $由夹逼就有
            $
                d(y, x_0) <= lim_(n->oo) d(x_n, x_0) + d(y, x_0) = r
            $所以$y in T$，所以$overline(T) subset.eq T$，进而$overline(T) = T$，所以$T$是闭集
    + 对于$S = {x_0}$，易有$S subset.eq overline(S)$，任取$y in overline(S)$，那么
        $
            forall epsilon in RR^+, exists z in S, d(y, z) < epsilon
        $由于$S$为单点集，那么$z = x_0$，由于$epsilon$是任取的，那么$d(y, x_0) = 0$，于是$y = x_0$，这说明$y in S$，于是$overline(S) subset.eq S$，于是$S = overline(S)$，所以${x_0}$是闭集
    + $E subset.eq X$
        + $=>$\
            由于$E$是开集，那么$E inter partial E = emptyset$，此外$partial (X without E) = partial E$，所以$partial (X without E) inter E = emptyset$，所以$partial (X without E) subset.eq (X without E)$，所以$(X without E)$是闭的
        + $arrow.double.l$\
            由于$(X without E)$是闭集，那么$partial (X without E) subset.eq X without E$，由于$partial (X without E) = partial E$，所以$partial E subset.eq X without E$，于是$partial E inter E = emptyset$，所以$E$是开集
    + 开闭集的有限交并保持开闭\
        + 当$n=1$时，$inter.big_(i=1)^1 E_i = E_1$，显然是开集；归纳性的假设$n$时成立，现在证明$n+1$的情况
            $
                inter.big_(n=1)^(n+1) E_i = E inter E_(n+1)
            $其中$E = inter.big_(i=1)^n E_i$，易有$int(E inter E_(n+1)) subset.eq E inter E_(n+1)$，任取$y in E inter E_(n+1)$，由于$y in E and y in E_(n+1)$，由归纳假设和条件可知$E, E_(n+1)$都是开集，那么存在$r_1, r_2 in RR^+$，使得
            $
                B(y, r_1) subset.eq E ,B(y, r_2) subset.eq E_(n+1)
            $取$r = min(r_1, r_2)$，那么
            $
                B(y, r) subset.eq E and B(y, r) subset.eq E_(n+1) => B(y, r) subset.eq E inter E_(n+1)
            $所以$y in int(E inter E_(n+1))$，所以$(E inter E_(n+1)) subset.eq int(E inter E_(n+1))$，于是$E inter E_(n+1) = int(E inter E_(n+1))$，所以$E inter E_(n+1)$是开的，说明开集的有限交也是开集
        + 当$n=1$时，$union.big_(i=1)^1 F_i = F_1$，显然是闭集；归纳性的假设$n$时成立，现在证明$n+1$的情况
            $
                union.big_(i=1)^(n+1) F_i = F union F_(n+1)
            $其中$F = union.big_(i=1)^n F_i$，易有$(F union F_(n+1)) subset.eq overline(F union F_(n+1))$，任选$y in overline(F union F_(n+1))$，就有
            $
                forall r in RR^+, B(y, r) inter (F union F_(n+1)) != emptyset
            $所以
            $
                B(y, r) inter F != emptyset or B(y, r) inter F_(n+1) != emptyset
            $所以$y in overline(F) or y in overline(F_(n+1))$，由归纳假设和条件可知$overline(F) = F, overline(F_(n+1)) = F_(n+1)$，所以$y in F or y in F_(n+1)$，那么$y in F union F_(n+1)$，所以$overline(F union F_(n+1)) subset.eq (F union F_(n+1))$，所以$overline(F union F_(n+1)) = F union F_(n+1)$，所以$F union F_(n+1)$是闭集，说明闭集的有限并也是闭集
    + 开闭集的任意并交保持开闭
        + 任选$y in E = union.big_(alpha in I)E_alpha$，那么存在$alpha in I$使得$y in E_alpha$，由于$E_alpha$是开集，那么存在$r in RR^+, B(y, r) subset.eq E_alpha subset.eq E$，由于$y$是任取的，说明$E$的每一点都是内点，所以$E$是开集
        + 令$F = inter.big_(alpha in I)F_alpha$，那么
            $
                X without F = X without (inter.big_(alpha in I)F_alpha) = union.big_(alpha in I)X without F_alpha
            $由于$F_alpha$是闭集，那么$X without F_alpha$是开集，前已证开集的任意并也是开集，那么$X without F$是开集，所以$F = X without (X without F)$是闭集
    + $E subset.eq X$
        + 要证$int(E)$是包含$E$的最大开集，即证任意开集$V subset.eq E$，都有$V subset.eq int(E)$，任选$y in V$，由于$V$是开集，那么$y in int(V)$，所以存在$r in RR^+$使得$B(y, r) subset.eq V$，由于$V subset.eq E$，那么$B(y, r) subset.eq E$，这说明$y in int(E)$，所以$V subset.eq int(E)$
        + 要证$overline(E)$是包含$E$的最小开集，即证任意闭集$V supset.eq E$，都有$overline(E) subset.eq V$，任取$y in E$，由于$E$是闭集，那么$E = overline(E)$，那么任意$r in RR^+, B(y, r) inter E != emptyset$，由于$E subset.eq V$，那么$B(y, r) inter V != emptyset$，所以$y in overline(V)$，所以$E subset.eq overline(V)$，由于$V, E$都是闭集，那么$overline(E) subset.eq V$
]

#problem[
    $(X, d)$是度量空间，$x_0 in X$是一个点，$r in RR^+$，令$B = B(x_0, r)$，$C := {x in X: d(x_0, x) <= r}$
    + 证明$overline(B) subset.eq C$
    + 举例：在什么度量空间上$overline(B) != C$？
]
#proof[
    + 任取$y in overline(B)$，那么有
        $
            forall t in RR^+, B(y, t) inter B != emptyset
        $任取$z in B(y, t) inter B$，就有
        $
            d(y, z) < t and d(x_0, z) < r
        $所以
        $
            d(x_0, y) < t + r
        $由于$t$是任取的，那么$inf_(t in RR^+)(t+r) = r$，所以
        $
            d(x_0, y) <= r
        $所以$y in C$，所以$overline(B) subset.eq C$
    + $(X, d)$是离散度量，那么
        $
            B & = {x in X: d(x, x_0) < 1} => B = {x_0} \
            C & = {x in X: d(x, x_0) <= 1} => C = X \
        $易有$overline(B) = {x_0}$，所以$overline(B) != X$
]

== 相对拓扑

#definition[相对拓扑(Relative topology)][
    $(X, d)$是度量空间，$E subset.eq Y subset.eq X$，称
    + $E$是相对于$Y$开的，当且仅当$E$在度量空间$(Y, d|_(Y times Y))$上是开的
    + $E$是相对于$Y$闭的，当且仅当$E$在度量空间$(Y, d|_(Y times Y))$上是闭的
]

#proposition[相对拓扑的性质][
    $(X, d)$是度量空间，$E subset.eq Y subset.eq X$，有如下成立
    + $E$是相对于$Y$开的$<=>$存在$X$中的开集$V$，使得$E = V inter Y$
    + $E$是相对于$Y$闭的$<=>$存在$X$中的闭集$K$，使得$E = K inter Y$
]<proposition:relative-topo-property>
#proof[
    + 相对开集
        + $=>$\
            由于$E$是相对于$Y$开的，那么$E$是$(Y, d|_(Y times Y))$上的开集，那么
            $
                forall x in E, exists r_x in RR^+, B_((Y, d|_(Y times Y)))(x, r_x) subset.eq Y
            $定义集合
            $
                V := union.big_(x in E) B_((X, d))(x, r_x)
            $由于$B_((X, d))(x, r_x)$都是开集，开集的任意并也是开集，那么$V$是相对于$(X, d)$的开集

            接下来证明$E = V inter Y$，任选$x in E$，由于$E subset.eq Y$，那么$x in Y$，由于$x in B_((X, d))(x, r_x)$，那么$x in V$，所以$x in V inter Y$，那么$E subset.eq V inter Y$

            任选$y in V inter Y$，那么$y in V$，那么存在$x in E$使得$y in B_((X, d))(x, r_x)$，由于$y in Y$，那么$y in B_((Y, d|_(Y times Y)))(x, r_x)$，由于$B_((Y, d|_(Y times Y)))(x, r_x) subset.eq E$，那么$y in E$，于是$V inter Y subset.eq E$，综上有$E = V inter Y$
        + $arrow.double.l$\
            任选$x in E$，由于$E = V inter Y$，那么$x in V$，由于$V$是相对于$(X, d)$的开集，那么
            $
                exists r in RR^+, B_((X, d))(x, r) subset.eq V
            $所以$(B_((X, d))(x, r) inter Y) subset.eq E$，由于$Y subset.eq X$，那么
            $
                B_((X, d))(x, r) inter Y &= {z in X: d(x, z) < r} inter Y \
                &= {z in Y: d|_(Y times Y)(x, z) < r} = B_((Y, d|_(Y times Y)))(x, r)
            $于是$B_((Y, d|_(Y times Y)))(x, r) subset.eq E$，这说明$E$是相对于$(Y, d|_(Y times Y))$的开集
    + 相对闭集
        + $=>$\
            由于$E$相对于$Y$闭，那么$Y without E$相对于$Y$开，由(1)可知，存在开集$V subset.eq X$，使得$Y without E = V inter Y$，取$K := X without V$，那么$K$是$X$上的闭集，于是有
            $
                K inter Y = X without V inter Y = Y without V
            $此外有
            $
                Y without E & = V inter Y \
                       => E & = (Y without V) union (Y without Y) = Y without V
            $所以
            $
                K inter Y = E
            $
        + $arrow.double.l$\
            如果存在闭集$K subset.eq X$使得$E = K inter Y$，由于$E$相对于$Y$闭，那么$Y without E$相对于$Y$开，另外
            $
                Y without E = Y without (K inter Y) = Y without K = Y inter (X without K)
            $其中$X without K$是$X$上的开集，这说明$Y without E$是相对于$Y$的开集，所以$E = Y without (Y without E)$是相对于$Y$的闭集

]

#problem[证明@proposition:relative-topo-property][见前]

== 柯西序列和完备度量空间

#pagebreak()


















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








#pagebreak()


















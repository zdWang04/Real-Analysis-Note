#import "@preview/theorion:0.6.0": *
#import cosmos.fancy: *

= 函数的微分

== 基础定义

#tip-block[
    使用分析的方法而不是几何的方法去定义和研究微分有若干好处
    + 不依赖几何公理
    + 扩展性良好，可以泛化到多变量的情况
    + 在高于三维的向量微积分中，难以想象几何形状，但是分析并不受影响，反而可以辅助几何直觉
]

#definition[一点处的微分][
    $X subset.eq RR, x_0 in X$，同时$x_0$也是$X$的一个极限点，$f:X->RR$是一个函数，如果下列极限收敛到$L$
    $
        lim_(x->x_0;x in X without {x_0}) (f(x) - f(x_0))/(x - x_0) = L
    $那么则称$f$在$x_0$处可微且微分为$L$，记作
    $
        f'(x_0) = L
    $

    如果极限不存在，或$x_0 in.not X$，或$x_0$不是极限点，则$f'(x_0)$为未定义，称$f$在$X$中的$x_0$处不可微
]

#tip-block[
    定义中格外强调$x_0$是$X$的极限点，也即$x_0 in overline(X without {x_0})$，这是因为微分的定义其实是一个差商的极限，为了让它有定义，逼近$x_0$的$x$就不能取到$x_0$，否则分母为$0$
]

#proposition[牛顿近似法(Newton's approximation)][
    $X subset.eq RR$，$x_0$是$X$中的极限点，$f:X->RR$是函数，$L in RR$，那么下列的命题是等价的
    + $f$在$X$中的$x_0$处可微，有微分为$L$
    + 对任意$epsilon in RR^+$，存在$delta in RR^+$，使得
        $
            forall x in {x in X : abs(x - x_0) <= delta}, abs(f(x) - (f(x_0) + L(x - x_0))) <= epsilon abs(x - x_0)
        $
]<proposition:newton-approximation>
#proof[
    + 有微分$=>$牛顿近似\
        如果$f$在$x_0$处可微且微分为$L$，就有
        $
            lim_(x->x_0;x in X without {x_0}) (f(x) - f(x_0))/(x - x_0) = L
        $于是对于任意的$epsilon in RR^+$，存在$delta in RR^+$，使得
        $
            forall x in {x in X: 0< abs(x - x_0) <= delta}, abs((f(x) - f(x_0))/(x - x_0) - L) <= epsilon
        $于是就有
        $
                 abs(f(x) - f(x_0) - L (x - x_0)) & <= epsilon abs(x - x_0) \
            => abs(f(x) - (f(x_0) + L (x - x_0))) & <= epsilon abs(x - x_0)
        $所以在$0 < abs(x - x_0) <= delta$是成立的，对于$x = x_0$的情况，就有
        $
            abs(f(x_0) - (f(x_0) + L(x_0 - x_0))) = 0 <= epsilon abs(x_0 - x_0) = 0
        $牛顿近似自动成立
    + 牛顿近似$=>$有微分\
        对任意的$epsilon in RR^+$，存在$delta in RR^+$，当$0 < abs(x - x_0) <= delta, x in X$时有
        $
            abs(f(x) - (f(x_0) + L(x - x_0))) <= epsilon abs(x - x_0)
        $于是就有
        $
            abs((f(x) - f(x_0))/(x - x_0) - L) <= epsilon
        $这说明
        $
            lim_(x->x_0 ; x in X without {x_0}) (f(x) - f(x_0))/(x - x_0) = L
        $于是$f$在$X$中的$x_0$处可微且微分为$L$

        牛顿近似对$x = x_0$是自动成立的，但是推可微的时候只需要用$0 < abs(x - x_0) <= delta$就可以了
]

#proposition[可微蕴含连续性][
    $X subset.eq RR$，$x_0$是$X$中的极限点，$f:X->RR$是函数，如果$f$在$x_0$处可微，那么也在$x_0$处连续
]<proposition:differentiable-implies-continuous>
#proof[
    由于$f$在$x_0$处可微，那么有
    $
        lim_(x->x_0;x in X without {x_0}) (f(x) - f(x_0))/(x - x_0) = L in RR
    $于是有
    $
        lim_(x->x_0; x in X without {x_0})f(x) - f(x_0) = L lim_(x->x_0;x in X without {x_0}) x - x_0
    $由于$x_0$是$X$中的极限点，那么上式即为
    $
        lim_(x->x_0; x in X without {x_0})f(x) - f(x_0) = L lim_(x->x_0;x in X without {x_0}) x - x_0 = L 0 = 0
    $这说明
    $
        lim_(x->x_);x in X without {x_0})f(x) = f(x_0)
    $所以$f$在$x_0$处连续
]

#definition[在定义域内连续][
    $X subset.eq RR, f:X->RR$是函数，称$f$在$X$上是可微的，当且仅当$f$在$X$中的任意一个极限点$x_0$上都可微
]

#corollary[
    $X subset.eq RR, f:X->RR$，$f$在$X$上可微，那么$f$也在$X$上连续
]
#proof[
    因为$f$在$X$上可微，那么由@proposition:differentiable-implies-continuous 可知$f$在$X$上任意一点连续，也即在$X$上连续
]

#theorem[微分计算][
    $X subset.eq RR$，$x_0$是$X$中的极限点，$f:X->RR$和$g:X->RR$是函数
    + 如果$f:X->{c}, c in RR$是一个常数函数，那么$f$在$x_0$处可微且$f'(x_0) = 0$\
    + 如果$f: x|->x$是恒等映射，那么$f$在$x_0$处也可微且$f'(x_0) = 1$\
    + 如果$f, g$在$x_0$处可微，那么$f+g$在$x_0$处也可微且$(f+g)'(x_0) = f'(x_0) + g'(x_0)$\
    + 如果$f$在$x_0$处可微，$c in RR$，那么$c f$在$x_0$处也可微且$(c f)'(x_0) = c f'(x_0)$\
    + 如果$f, g$在$x_0$处可微，那么$f-g$在$x_0$处也可微且$(f-g)'(x_0) = f'(x_0) - g'(x_0)$\
    + 如果$g$在$x_0$处可微，且$forall x in X, g(x) != 0$，那么$1/g$在$x_0$处也可微且$(1/g)'(x_0) = (-g'(x_0))/(g(x_0)^2)$\
    + 如果$f, g$在$x_0$处可微，且$forall x in X, g(x) != 0$，那么$f/g$在$x_0$处也可微且
        $
            (f/g)'(x_0) = (f'(x_0)g(x_0) - f(x_0)g'(x_0))/(g(x_0)^2)
        $
]<theorem:differentiable-calculus>

#theorem[链式法则][
    $X, Y subset.eq RR$，$x_0, y_0$分别为$X, Y$中的极限点，$f:X->Y$满足$f(x_0) = y_0$，并且$f$在$x_0$处可微，$g:Y->RR$在$y_0$处可微，那么$g compose f: X->RR$在$x_0$处也可微，且有
    $
        (g compose f)'(x_0) = g'(y_0) f'(x_0)
    $
]<theorem:chain-rule>

#problem[$X subset.eq RR$，$x_0$是$X$中的极限点，$f:X->RR$是一个在$x_0$处可微的函数，$Y subset.eq X, x_0 in Y$，证明$f|_Y:Y->RR$在$x_0$处也是可微的，且有相同的微分]
#proof[

    由于$f$在$X$中的$x_0$上可微，那么有
    $
        lim_(x->x_); x in X without {x_0}) (f(x) - f(x_0))/(x - x_0) = L in RR
    $

    由于$x_0$也是$Y$的极限点且$Y subset.eq X$，那么$Y without {x_0} subset.eq X without {x_0}$，由于$x->x_0$时$(f(x) - f(x_0))/(x - x_0) -> L$，那么在$Y without {x_0}$上也有$y->x_0, (f(y) - f(x_0))/(y - x_0) -> L$

    所以限制后的函数在$x_0$上也可微且有相同的微分
]

#problem[证明@proposition:newton-approximation][见前]

#problem[证明@proposition:differentiable-implies-continuous][见前]

#problem[证明@theorem:differentiable-calculus]
#proof[
    + $f:X->{c}$是常数函数，总有$forall x, y in X, f(x) = f(y)$，易有
        $
            forall x in X without {x_0}, (f(x) - f(x_0))/(x - x_0) = 0
        $所以$f$在$x_0$处可微，且有
        $
            lim_(x->x_);x in X without {x_0}) (f(x) - f(x_0))/(x - x_0) = 0
        $
    + $f:X->RR, x|->x$是恒等映射，那么
        $
            forall x in X without {x_0}, (f(x) - f(x_0))/(x-x_0) = (x-x_0)/(x-x_0) = 1
        $所以$f$在$x_0$处可微，且有
        $
            lim_(x->x_);x in X without {x_0}) (f(x) - f(x_0))/(x - x_0) = 1
        $
    + 由于$f, g$在$x_0$处均可微，那么有
        $
            lim_(x->x_0;x in X without {x_0}) (f(x) - f(x_0))/(x - x_0) = f'(x_0)\
            lim_(x->x_0;x in X without {x_0}) (g(x) - g(x_0))/(x - x_0) = g'(x_0)
        $于是有
        $
            &lim_(x->x_0;x in X without {x_0}) (f(x) - f(x_0))/(x - x_0) + lim_(x->x_0;x in X without {x_0}) (g(x) - g(x_0))/(x - x_0) \
            &= lim_(x->x_0;x in X without {x_0}) (f(x) + g(x) - f(x_0) + g(x_0))/(x - x_0)\
            &= lim_(x->x_0;x in X without {x_0}) ((f+g)(x) - (f+g)(x_0))/(x - x_0)\
            & = f'(x_0) + g'(x_0)\
        $这说明$(f+g)$在$x_0$处也是可微的，且微分为$f'(x_0) + g'(x_0)$
    + 由于$f, g$在$x_0$处均可微，那么有
        $
            lim_(x->x_0;x in X without {x_0}) (f(x) - f(x_0))/(x - x_0) = f'(x_0)\
            lim_(x->x_0;x in X without {x_0}) (g(x) - g(x_0))/(x - x_0) = g'(x_0)
        $此外有恒等式
        $
            f(x)g(x) & - f(x_0)g(x_0) \
                     & = f(x)g(x) -f(x)g(x_0) + f(x)g(x_0) - f(x_0)g(x_0) \
                     & =f(x)(g(x) - g(x_0)) + (f(x) - f(x_0))g(x_0)
        $对于$forall x in X without {x_0}$就有
        $
            & (f(x)g(x) - f(x_0)g(x_0))/(x-x_0) \
            & = (f(x)(g(x) - g(x_0)) + g(x_0)(f(x) - f(x_0)))/(x-x_0) \
            & = f(x) (g(x) - g(x_0))/(x - x_0) + g(x_0) (f(x) - f(x_0))/(x - x_0) \
        $由于$f, g$在$x_0$是连续的，那么
        $
            & lim_(x->x_0;x in X without {x_0}) (f(x)g(x) - f(x_0)g(x_0))/(x-x_0) \
            & = lim_(x->x_0;x in X without {x_0}) f(x) (g(x) - g(x_0))/(x - x_0) + g(x_0) (f(x) - f(x_0))/(x - x_0) \
            & = f(x_0) g'(x_0) + g(x_0)f'(x_0)
        $
    + $f$在$x_0$处可微，$c f$可以看作常数函数$g(x) = c$和$f$的乘积，易有
        $
            (c f)'(x_0) & = (g f)'(x_0) = g'(x_0)f(x_0) + g(x_0)f'(x_0) \
                        & = 0 f(x_0) + c f'(x_0) \
                        & = c f'(x_0)
        $
    + $f, g$都在$x_0$处可微，$f - g$可以看作函数$f$和函数$-g$相加，就有
        $
            (f-g)'(x_0) = f'(x_0) + (-g)'(x_0) = f'(x_0) - g'(x_0)
        $
    + $g$在$x_0$处可微，且$g(x)$不会取到$0$，那么对于$forall x in X without {x_0}$就有
        $
            & (1/g(x) - 1/g(x_0))/(x - x_0) \
            & = 1/(g(x)g(x_0)) (g(x_0) - g(x))/(x-x_0) \
            & = -1/(g(x)g(x_0)) (g(x) - g(x_0))/(x-x_0) \
        $于是
        $
            & lim_(x->x_0;x in X without {x_0}) -1/(g(x)g(x_0)) (g(x) - g(x_0))/(x-x_0) \
            & = -(g'(x_0))/(g(x_0)^2)
        $
    + $f, g$都在$x_0$上连续，$g$不会取到$0$，函数$f/g$相当于函数$f$与$1/g$相乘，就有
        $
            (f/g)'(x_0) & = f'(x_0)(1/g(x_0)) + f(x_0) (1/g)'(x_0) \
                        & = f'(x_0)(1/g(x_0)) + f(x_0) (-(g'(x_0))/(g(x_0)^2)) \
                        & = (f'(x_0)g(x_0) - f(x_0)g'(x_0))/(g(x_0)^2)
        $
]

#problem[$n in NN, f:RR->RR$为函数$f(x) = x^n$，证明$f$在$RR$上可微，且$f'(x) = n x^(n-1)$，规定$n=0$时$n x^(n-1) = 0$]
#proof[
    当$n = 0$时，$f(x) = 1$，常数函数在$RR$上可微，且有$f'(x) = 0$，现在归纳性的假设$n$时成立，即$g(x) = x^n$在$RR$上连续且$g'(x) = n x^(n-1)$，开始证明$n+1$的情况

    有$f(x) = x^(n+1) = g(x) x$，由于$g(x)$和$x$在$RR$上可微，那么$f(x) = g(x)x$在$RR$上也可微，进一步的有
    $
        f'(x) = g'(x)x + g(x) = n x^(n-1)x + x^n = (n+1)x^n
    $归纳结束
]

#problem[$n in ZZ^-, f:RR without {0}->RR, f(x) := x^n$，证明$f$在$RR without {0}$上可微，且有$f'(x) = n x^(n-1)$]
#proof[
    取$n in ZZ^-$，那么$-n in ZZ^+$，所以就有
    $
        f(x) = x^(n) = 1/x^(-n)
    $令$g(x) = 1/x^(-n)$，前已经证明$x^(-n)$在$RR$上可微，特别的，在$RR without {0}$上可微，由于$g$是常数函数$1$和$x^(-n)$相除得到，由@theorem:differentiable-calculus 可知$g(x)$也在$RR without {0}$上可微，且有
    $
        g'(x) = (1/x^(-n))' = - (-n x^(-n-1))/x^(-2n) = n x^(n-1)
    $
]

#problem[证明@theorem:chain-rule]
#proof[
    以下讨论中的$g$都是限制在$f(X)$上的


    记$f'(x_0) = L, g'(y_0) = M$，对于任意的$epsilon in RR^+$，令
    $
        epsilon_1 & = min(1, epsilon/(3(abs(M) + 1))) \
        epsilon_2 & = epsilon/(3(abs(L) + 1))
    $


    由于$f$在$x_0$处可微，令$L = f'(x_0)$，对于$epsilon_1$，存在$delta_1 in RR^+$使得
    $
        abs(x - x_0) <= delta_1 => abs(f(x) - f(x_0) - L (x - x_0)) <= epsilon_1 abs(x - x_0)
    $
    进一步的
    $
        abs(f(x) - f(x_0)) <= (epsilon_1 + abs(L))abs(x - x_0)
    $
    由于$g$在$y_0$处可微，令$M = g'(y_0)$，对于$epsilon_2$，存在$delta_2 in RR^+$使得
    $
        abs(y - y_0) <= delta_2 => abs(g(y) - g(y_0) - M(y - y_0)) <= epsilon_2 abs(y - y_0)
    $
    由于$f$在$x_0$处连续，那么存在$delta_3 in RR^+$使得
    $
        abs(x - x_0) <= delta_3 => abs(f(x) - f(y_0)) <= delta_2
    $
    取$delta = min(delta_3, delta_1)$，令$y = f(x)$，于是
    $
        & abs(g(f(x)) - g(y_0) - M L(x - x_0)) \
        & = abs(g(f(x)) - g(y_0) - M L(x - x_0) + M(y - y_0) - M(y - y_0)) \
        & <= abs(g(f(x)) - g(y_0) - M(y - y_0)) + abs(M) abs(y - y_0 - L(x-x_0)) \
        & <=epsilon_2 abs(y - y_0) + abs(M) epsilon_1 abs(x - x_0) \
        & <= epsilon_2 (epsilon_1 + abs(L))abs(x - x_0) + abs(M) epsilon_1 abs(x - x_0) \
        & = (epsilon_2(epsilon_1 + abs(L)) + abs(M)epsilon_1)abs(x - x_0) \
        & = (epsilon_2 epsilon_1 + epsilon_2 abs(L) + epsilon_1 abs(M)) abs(x-x_0) \
        & <= epsilon_2 + (abs(L)epsilon)/(3(abs(L) + 1)) + (abs(M)epsilon)/(3(abs(M)+1))\
        & <= epsilon/(3(abs(L)+1)) + (abs(L)epsilon)/(3(abs(L) + 1)) + (abs(M)epsilon)/(3(abs(M)+1))) <= epsilon/3 + epsilon/3 + epsilon/3 = epsilon
    $这说明$g compose f$在$x_0$处是可微的，而且$(g compose f)'(x_0) = g'(y_0)f'(x_0)$

]

== 局部最小值，局部最大值和微分

#definition[局部最小/大值][
    $X subset.eq RR, f:X->RR, x_0 in X$，称
    + $f$在$x_0$处达到局部最大值，当且仅当存在$delta in RR^+$，使得$f$在${x in X: abs(x - x_0) < delta}$的限制上在$x_0$处取到最大值
    + $f$在$x_0$处达到局部最小值，当且仅当存在$delta in RR^+$，使得$f$在${x in X: abs(x - x_0) < delta}$的限制上在$x_0$处取到最小值
]

#proposition[局部极值是驻点][
    $a, b in RR, f:(a, b)->RR$是函数，$x_0 in (a, b)$且$f$在$x_0$处可微，并且$f$在$x_0$处取得局部最大值或局部最小值，那么$f'(x_0) = 0$
]<proposition:local-extrema-are-stationary>
#proof[
    由于$f$在$x_0$处有局部最大值，那么存在$delta in RR^+$，使得$f$在$R = {x in(a, b): abs(x - x_0) < delta}$的限制(令其为$f|_R$)在$x_0$处取到最大值

    由于$f$在$x_0$处可微，那么$f|_R$在$x_0$处也可微，令$L = (f|_R)' (x_0)$

    + 如果$L > 0$，考查下面的极限
        $
            lim_(x->x_0^+; x in R without {x_0}) (f(x) - f(x_0))/(x - x_0) > 0
        $由于$x->x_0^+$，那么$x > x_0$，由于这个极限最终趋近于正实数，说明存在$x' > x_0, x' in R without {x_0}$使得$f(x') - f(x_0) > 0=>f(x')>f(x_0)$成立，这和$f(x_0)$是$R$上的最大值矛盾
    + 如果$L < 0$，考查下面的极限
        $
            lim_(x->x_0^-; x in R without {x_0}) (f(x) - f(x_0))/(x - x_0) < 0
        $由于$x->x_0^-$，那么$x < x_0=> x - x_0 < 0$，由于这个极限最终趋近于负实数，那么存在$x' < x_0, x' in R without {x_0}$使得$f(x') - f(x_0) > 0 => f(x') > f(x_0)$成立，这和$f(x_0)$是$R$上的最大值矛盾
    + 由实数的三歧性，$L=0$

    $f$在$x_0$处取得局部最小值同理
]

#tip-block[
    这个命题中指定了$f$定义在一个开区间上，这是因为证明过程需要保证能在$(a, b)$的任一点的两端都能取到值，如果是闭区间$[a, b]$的话，$a$的左侧和$b$的右侧无法取到值
]

#theorem[罗尔定理(Rolle's theorem)][
    $a, b in RR, a < b, g:[a, b]->RR$是连续函数且在$(a, b)$上可微，如果$g(a) = g(b)$，那么存在$x in (a, b)$使得$g'(x) = 0$
]<theorem:rolle-theorem>
#proof[
    由于$g$是一个$[a, b]$上的连续函数，那么一定有最大值和最小值$M,m$，分别在$x_max, x_min$处取到

    + $M = m$时，$g$为常数函数，$g'(x) equiv 0$
    + $M > m$时，由于$g(a) = g(b)$，所以最大最小值不可能同时在端点取到
        + 如果$x_max in (a, b)$，由@proposition:local-extrema-are-stationary 可知存在$x in (a, b)$使得$g'(x) = 0$
        + 如果$x_max in {a, b}$，那么$x_min in (a, b)$，再由@proposition:local-extrema-are-stationary 可知存在$x in (a, b)$使得$g'(x) = 0$
]

#corollary[均值定理][
    $a, b in RR, a < b, f:[a, b]->RR$是$[a, b]$上连续，$(a, b)$上可微的函数，那么存在$x in (a, b)$使得
    $
        f'(x) = (f(b) - f(a))/(b-a)
    $
]<corollary:mean-value-theorem>
#proof[
    令函数$g:[a, b]->RR$为
    $
        g(x) = f(x) - (f(b)-f(a))/(b-a)x
    $由于$f$在$[a, b]$上连续，$(a, b)$上可微，那么$g$也在$[a, b]$上连续，$(a, b)$上可微，验证易得
    $
        g(a) = g(b)
    $由@theorem:rolle-theorem 可知存在$x in (a, b)$使得$g'(x) = 0$，也即
    $
        g'(x) & = f'(x) - (f(b)-f(a))/(b-a) = 0 \
              & => f'(x) = (f(b)-f(a))/(b-a)
    $
]

#problem[证明@proposition:local-extrema-are-stationary][见前]

#problem[举例：$f:(-1, 1)->RR$是连续的且在$0$处取得全局最大值，但是在$0$处不可微，并解释为什么不违背@proposition:local-extrema-are-stationary]
#solution[
    取函数
    $
        f(x) = cases(x+1 &\, x in (-1, 0), -x+1 &\, x in [0, 1))
    $有$f(0-) = f(0+) = 1$是连续的，并且在$x = 0$处有全局最大值$f(0) = 1$，但是在$x = 0$处不可微，因为$f'(0-) = 1 != f'(0+) = -1$

    @proposition:local-extrema-are-stationary 中要求了取到局部最大/最小值的$x_0$处也要是可微的，这个例子不满足该条件，不在命题的处理范围内
]

#problem[举例：$g:(-1, 1)->RR$是可微的，并且$g'(0) = 0$，但是$x = 0$处既不是局部最大值也不是局部最小值]
#solution[
    取函数
    $
        g(x) = x^3, x in (-1, 1)
    $易知$g$在$(-1, 1)$上可微，且$g'(x) = 3 x^2$，所以$g'(0) = 0$，但是$x = 0$处既不是局部最大值也不是局部最小值

    @proposition:local-extrema-are-stationary 要求$x_0$处可微且$x_0$是一个局部极值，才能得到$g'(x_0) = 0$，这个函数不满足该条件，不在命题的处理范围内
]

#problem[证明@theorem:rolle-theorem][见前]

#problem[证明@corollary:mean-value-theorem][见前]

#problem[
    $M in RR^+, f:[a, b]->RR$是$[a, b]$上连续，$(a, b)$上可微的函数，满足$forall x in (a, b), abs(f'(x)) <= M$，证明
    $
        forall x, y in [a, b], abs(f(x) - f(y)) <= M abs(x - y)
    $
]
#proof[
    任取$x, y in [a, b]$
    + 如果$x = y$，那么$f(x) - f(y) = 0, x - y = 0$，所以
        $
            abs(f(x) - f(y)) <= M abs(x - y)
        $成立
    + 如果$x < y$，那么将$f$限制在$[x, y]$上，由于$f$在$[a, b]$上连续，在$(a, b)$上可微，那么在$[x, y]$上也连续，在$(x, y)$上也可微，由@corollary:mean-value-theorem 可知，存在$c in (x,y)$使得
        $
            f'(c) = (f(y) - f(x))/(y-x)
        $由于$forall x in (a, b), abs(f'(x)) <= M$，那么就有
        $
            abs((f(y) - f(x))/(y-x)) <= M => abs(f(x) - f(y)) <= M abs(y - x)
        $
    + 如果$x > y$，交换$x, y$的角色，划归为$x < y$的情况

    综上，在所有关系中都成立，由于$x, y$是任取的，那么在$[a, b]$上是成立的
]

#tip-block[
    满足$abs(f(x) - f(y)) <= M abs(x - y)$的函数叫作 常数为M的Lipschitz 函数，这个习题说明了导函数有界的函数是 Lipschitz 连续的
]

#problem[$f:RR->RR$是可微的，且$f'$是有界函数，证明$f$是一致连续的]
#proof[
    $f$是$RR$上可微的，那么也是$RR$上连续的，且$f'$是有界函数，令界为$M in RR^+$，根据Lipschitz 命题有
    $
        forall x, y in RR, abs(f(x) - f(y)) <= M abs(x - y)
    $任选$epsilon in RR^+$，取$delta = epsilon/M in RR^+$，于是就有
    $
        abs(f(x) - f(y)) <= M abs(x - y) <= M delta = epsilon
    $这说明$f$在$RR$上一致连续
]

== 单调函数的微分

#proposition[单调性和微分的正负][$X subset.eq RR$，$x_0$是$X$中的极限点，$f:X->RR$是一个函数，如果$f$单调递增且$f$在$x_0$处可微，那么有$f'(x_0) >= 0$；如果$f$单调递减且在$f$在$x_0$处可微，那么有$f'(x_0) <= 0$]<proposition:monotone-to-derivatives>
#proof[
    由于$f$单调递增，那么
    $
        forall x, y in X, x <= y => f(x) <= f(y)
    $由于$f$在$x_0$处可微，那么极限
    $
        f'(x_0) = lim_(x->x_0; x in X without {x_0}) (f(x) - f(x_0))/(x - x_0) = L
    $存在，那么左右极限也存在且都等于$L$；当$x < x_0$时总有$f(x) <= f(x_0)$，于是$f'(x_0-) >= 0$，当$x > x_0$时，总有$f(x) >= f(x_0)$，于是$f'(x_0+) >= 0$，那么就有
    $
        f'(x_0) = f'(x_0-) = f'(x_0+) >= 0
    $

    单调递减函数同理
]

#proposition[微分$=>$单调性][
    $a, b in RR, a < b, f:[a, b]->RR$是可微函数，如果$forall x in [a, b], f'(x) > 0$，那么$f$是严格单调递增的；如果$forall x in [a, b], f'(x) < 0$，那么$f$是严格单调递减的；如果$forall x in [a, b], f'(x) = 0$那么$f$是常数函数
]<proposition:derivatives-to-monotone>
#proof[
    + $f$的微分总严格大于$0$时\
        任选$x, y in [a, b]$且$x < y$，由于$f$在$[a, b]$上可微，那么$f$在$[x, y]$上也可微，由@corollary:mean-value-theorem 可知存在$c in [x, y]$使得
        $
            f'(c) = (f(y) - f(x))/(y - x)
        $由于$y-x>0$且$f$在$[x, y]$上的微分严格大于$0$，就有
        $
            (f(y) - f(x))/(y - x) > 0 => f(y) - f(x) > 0
        $所以$f$在$[a, b]$上严格单调递增
    + $f$的微分总严格小于$0$时\
        任选$x, y in [a, b]$且$x < y$，由于$f$在$[a, b]$上可微，那么$f$在$[x, y]$上也可微，由@corollary:mean-value-theorem 可知存在$c in [x, y]$使得
        $
            f'(c) = (f(y) - f(x))/(y - x)
        $由于$y-x>0$且$f$在$[x, y]$上的微分严格小于$0$，就有
        $
            (f(y) - f(x))/(y - x) < 0 => f(y) - f(x) < 0
        $所以$f$在$[a, b]$上严格单调递减
    + $f$的微分总等于$0$时\
        任选$x, y in [a, b]$且$x < y$，由于$f$在$[a, b]$上可微，那么$f$在$[x, y]$上也可微，由@corollary:mean-value-theorem 可知存在$c in [x, y]$使得
        $
            f'(c) = (f(y) - f(x))/(y - x)
        $由于$y-x>0$且$f$在$[x, y]$上的微分等于$0$，就有
        $
            (f(y) - f(x))/(y - x) = 0 => f(y) - f(x) = 0 => f(x) = f(y)
        $所以$f$在$[a, b]$上是常数函数
]

#problem[证明@proposition:monotone-to-derivatives][见前]

#problem[举例：函数$f:RR->RR$在$RR$上单调递增且可微的，但是在$x = 0$处的微分为$0$，解释为什么不违背@proposition:monotone-to-derivatives]
#solution[
    取函数
    $
        f(x) = x^3
    $该函数$RR$上严格单调递增，且在$x = 0$处的微分为$f'(0) = 3 times 0^2 = 0$

    命题声称单调递增$=> f'(x) >= 0$，这个例子包括在$f'(x) = 0$的情况中，并不违背命题
]

#problem[举例：$f:RR->RR$在$RR$上严格单调递增且可微，但是$f'(0)=0$，为什么不违背@proposition:monotone-to-derivatives 和@proposition:derivatives-to-monotone]
#solution[
    取函数
    $
        f(x) = x^3
    $上一问中已经回答了它不违背@proposition:monotone-to-derivatives

    @proposition:derivatives-to-monotone 声称在定义域所有地方的微分均为$0$才是常数函数，但是$f$只在$x = 0$处才是$0$，其他地方并不是$0$
]
#tip-block[
    这个例子很有意思，一个函数在某些点处的微分取到$0$，却不一定会影响整体的严格单调性；那么具体是多少点呢？
    考虑集合$Z = {x in RR: f'(x) = 0}$
    + 如果$Z$是一个有限集合，严格单调性不会被破坏
    + 如果$Z$是一个可数集合，严格单调性不会被破坏
    + 如果$Z$是一个不可数集合，严格单调性可能会被破坏，比如存在$[a, b] subset.eq Z$时，会出现一个“平台区间”，在这个区间上$f$不再是严格单调递增的了；另一方面，如果$Z$中不可数无穷个$x$没有“扎堆”成一个区间，那么严格单调性还是成立的
]


#problem[证明@proposition:derivatives-to-monotone][见前]

#problem[举例：$X subset.eq RR, f:X->RR$在$X$上可微，且$X$上的微分恒正，但是$f$不是严格单调递增的]
#solution[
    考虑$X = (-2, -1) union (1, 2)$，取函数
    $
        f(x) = cases(x &\, x in (-2, -1), x - 3 &\, x in (1, 2))
    $易知在$X$上是可微的，且微分恒为$1$，但不是严格单调递增的，比如
    $
        f(-1.5) & = -1.5 \
         f(1.5) & = -1.5 \
    $这并没有违背@proposition:derivatives-to-monotone ，因为这个命题是建立在一个连续闭区间上的，这里的两个开区间的并集不在该命题的处理范围内
]

== 逆函数和微分

#lemma[$X, Y subset.eq RR, f:X->Y$是可逆函数，逆函数为$f^(-1):Y->X$，$x_0, y_0$分别是$X, Y$中的极限点，且$y_0 = f(x_0)$，如果$f$在$x_0$处可微，且$f^(-1)$在$y_0$处也可微，那么有
    $
        (f^(-1))'(y_0) = 1/(f'(x_0))
    $
]
#proof[
    有恒等式
    $
        f^(-1)(f(x)) = x
    $由@theorem:chain-rule 就有
    $
        (f^(-1))' (f(x_0))f'(x_0) = 1
    $由于$f(x_0) = y_0$且$f$在$x_0$处可微，那么有
    $
        (f^(-1))(y_0) = 1/(f'(x_0))
    $
]

#tip-block[
    这个引理没有显式强调$f'(x_0) != 0$，因为这个条件其实蕴含在了$f^(-1)$在$y_0$处可微中，倘若$f'(x_0) = 0$，那么$(f^(-1))'$在$y_0$处没有定义，这也就不在该引理的讨论范围内了
]

#theorem[逆函数定理][
    $X, Y subset.eq RR, f:X->Y$是函数，有逆函数$f^(-1):Y->X$，$x_0, y_0$分别是$X, Y$中的极限点且$f(x_0) = y_0$，如果$f$在$x_0$处可微，$f^(-1)$在$y_0$处连续且$f'(x_0) != 0$，那么$f^(-1)$在$y_0$处可微且有
    $
        (f^(-1))'(y_0) = 1/(f'(x_0))
    $
]
#proof[
    由于$f$在$x_0$处可微，记作$f'(x_0)$，那么有
    $
        lim_(x->x_0; x in X without {x_0}) (f(x) - f(x_0))/(x - x_0) = f'(x_0)
    $所以任意满足$n->oo, x_n->x_0$的序列$(x_n)_(n=0)^oo subset.eq X without {x_0}$，使得下列极限存在
    $
        lim_(n->x_0; x in X without {x_0}) (f(x_n) - f(x_0))/(x_n - x_0) = f'(x_0)
    $由于$f$有逆函数，那么$f$是单射，所以$x!=x_0=>f(x)!=f(x_0)$，且条件有$f'(x_0) != 0$，那么
    $
        forall n in NN, (f(x_n) - f(x_0))/(x - x_0) != 0
    $所以就有
    $
        lim_(n->x_0; x in X without {x_0}) (x_n - x_0)/(f(x_n) - f(x_0)) = 1/(f'(x_0))
    $由于$f$存在逆函数，且$f^(-1)$在$y_0$处连续，于是有序列$(y_n)_(n=0)^oo$满足
    $
        forall n in NN, x_n = f^(-1)(y_n)
    $特别的，有$f^(-1)(y_0) = x_0$，易知$(y_n)_(n=0)^oo subset.eq Y$，代换就有
    $
        lim_(n->oo) (f^(-1)(y_n) - f^(-1)(y_0))/(f(f^(-1)(y_n)) - f(f^(-1)(y_0))) = lim_(n->oo) (f^(-1)(y_n) - f^(-1)(y_0))/(y_n - y_0) = (f^(-1))'(y_0) = 1/(f'(x_0))
    $

]

#problem[$n in ZZ^+, g:RR^+->RR^+$是函数，定义为$g(x) = x^(1/n)$，证明：
    + $g$在$RR^+$上连续
    + $g$在$RR^+$上可微，且$g'(x) = 1/n x^(1/n - 1)$
]
#proof[
    + 前已证，定义在$(0, oo)$上的实指数的幂函数都是连续的，$forall n in ZZ^+, 1/n in RR$，那么$g$也是连续的
    + 对于任意$x , y in RR^+$，如果$g(x) = g(y)$，就有
        $
            x^(1/n) = y^(1/n) => x = y
        $所以$g$是单射，任取$y in RR^+$，就有$y^n in RR^+$，使得$g(y^n) = y$，说明$g$是满射，于是$g$是双射，所以$g$存在逆函数
        $
            g^(-1)(y) = y^n, y in RR^+
        $由于$g^(-1)$在$RR^+$上可微，$g$在$RR^+$上连续，于是对于任意$x in RR^+$有
        $
            (g^(-1))'(y) = 1/(g'(x)) = n y^(n-1) => g'(x) = 1/n x^(1/n-1)
        $
]

#problem[
    $q in QQ, f:RR^+->RR$是函数，定义为$f(x) = x^q$，证明：
    + $f$在$RR^+$上可微，且$f'(x) = q x^(q - 1)$
    + $forall q in QQ, lim_(x->1;x in RR^+ without {1}) (x^q - 1)/(x - 1) = q$
]
#proof[
    + 由于$q in QQ$，那么可以写为$q = a/b, a in ZZ, b in ZZ^+$，于是
        $
            f(x) = x^q = (x^(1/b))""^a
        $令$g(x) = x^(1/b)$，所以$f(x) = (g(x))^a$，易知函数$g$和$x|->x^a$都是可微的，且复合点一致，所以$f$也是可微的，由@theorem:chain-rule 就有
        $
            f'(x) & = a (g(x))^(a - 1) g'(x) = a (g(x))^(a - 1) 1/b x^(1/b-1) \
                  & = a/b x^(a/b - 1/b + 1/b - 1) = a/b x^(a/b - 1) \
                  & = q x^(q - 1)
        $
    + 即证明$x = 1$时的微分是$q$，易有
        $
            f'(1) = q times 1^(q - 1) = q
        $
]

#problem[
    $alpha in RR, f:RR^+ ->RR$是函数，定义为$f(x) = x^alpha$，证明：
    + 证明
        $
            lim_(x->1; x in RR^+ without {1}) (f(x) - f(1))/(x - 1) = alpha
        $
    + 证明$f$在$RR^+$上可微，且$f'(x) = alpha x^(alpha - 1)$
]
#proof[
    + 由于$alpha in RR$，那么存在有理数$q, r in QQ$使得，且可以任意小
        $
            q < alpha < r
        $当$x > 1$时，由指数函数的单调性就有
        $
            x^q < x^alpha < x^r
        $进一步有
        $
            (x^q - 1)/(x - 1) < (x^alpha - 1)/(x - 1) < (x^r - 1)/(x - 1)
        $前已证有理数指数的幂函数在$x = 1$处的微分是指数，由夹逼定理那么就有
        $
            q <= lim_(x->1^+) (x^alpha - 1)/(x - 1) <= r
        $由于$q < alpha < r$且$q - r$可以任意小，那么有
        $
            lim_(x->1^+) (x^alpha - 1)/(x - 1) = alpha
        $类似的$x=1$的左极限也可以获得，也是$alpha$，于是就有
        $
            lim_(x->1;x in RR^+ without {1}) (x^alpha - 1)/(x -1) = alpha
        $
    + 对任意$x_0 in RR^+$，有恒等式
        $
            forall x in RR^+ without {x_0}, (x^alpha - x_0^alpha)/(x-x_0) = x_0^(alpha-1) ((x/x_0)^alpha - 1)/(x/x_0 - 1)
        $令$u = x / x_0$，于是$x->x_0$时，$u->1$，结合上一问的结果，就有
        $
            lim_(x->x_0; x in RR^+ without {x_0}) (x^alpha - x_0^alpha)/(x - x_0) &= lim_(u->1; u in RR^+ without {1}) x_0^(alpha-1) ((x/x_0)^alpha - 1)/(x/x_0 - 1)\
            &= alpha x_0^(alpha - 1) in RR^+
        $所以$f$在$RR^+$上是可微的，且$f'(x) = alpha x^(alpha - 1)$
]

== 洛必达法则

#proposition[洛必达法则I(L'Hôpital's rule I)][
    $X subset.eq RR, f:X->RR, g:X->RR$是函数，且$x_0$是$X$中的极限点，如果$f(x_0) = g(x_0) = 0$且$f, g$在$x_0$处可微且$g'(x_0) != 0$，那么存在$delta in RR^+$，使得任意$x in {x in X: 0 < abs(x-x_0) < delta}$，$g(x) != 0$且有
    $
        lim_(x->x_0; x in {x in X: 0 < abs(x - x_0) < delta}) f(x)/g(x) = (f'(x_0))/(g'(x_0))
    $
]<proposition:l-hopitallrule-I>
#proof[
    由于$g$在$x_0$处可微，那么由@proposition:newton-approximation 可知，对于任意$epsilon in RR^+$，存在$delta in RR^+$使得
    $
        forall x in {x in X: abs(x - x_0) <= delta}=> abs(g(x) - g(x_0) - g'(x_0)(x-x_0)) <= epsilon abs(x -x_0)
    $由于$g(x_0) = 0$，那么就有
    $
        abs(g(x) - g'(x_0)(x - x_0)) <= epsilon abs(x - x_0)
    $特别的，令$epsilon < abs(g'(x_0))/2 in RR^+$，就有
    $
        abs(g(x)) >= (abs(g'(x_0)) - epsilon)abs(x-x_0) = (abs(g'(x_0)))/2 abs(x - x_0) > 0
    $在$x in {x in X: 0 < abs(x - x_0) < delta}$时，$g(x) != 0$，令该空心邻域为$D$

    由于$f, g$在$x_0$处可微，而且$g'(x_0) != 0$，那么$(f'(x_0))/(g'(x_0))$是有定义的，由于$x_0$处$f, g$都连续且$f(x_0) = g(x_0) = 0$，那么就有
    $
        (f'(x_0))/(g'(x_0)) &= lim_(x->x_0; x in D) ((f(x) - f(x_0))/(x-x_0))/((g(x) - g(x_0))/(x-x_0)) \
        &= lim_(x->x_0; x in D) (f(x) - f(x_0))/(g(x) - g(x_0))\
        &= lim_(x->x_0; x in D) (f(x))/(g(x)) \
        &= (f(x_0))/(g(x_0))
    $
]

#proposition[洛必达法则II(L'Hôpital's rule II)][
    $a, b in RR, a < b, f:[a, b]->RR, g:[a, b]->RR$，$f ,g$在$[a, b]$上连续，在$(a, b]$上可微，如果$f(a) = g(a) = 0$，$g'$在$(a, b]$上非零，且
    $
        lim_(x->a; x in (a, b]) (f'(x))/(g'(x)) = L
    $那么在$(a, b]$上$g(x) != 0$且
    $
        lim_(x->a; x in (a, b]) (f(x))/(g(x)) = lim_(x->a; x in (a, b]) (f'(x))/(g'(x)) = L
    $
]
#proof[
    首先证明在$(a, b]$上$g(x) != 0$，假设存在$y in (a, b]$使得$g(y) = 0$，由于$g(a) = 0$，$g$在$[a, b]$上连续，$(a, b)$上可微，根据@corollary:mean-value-theorem 可知存在$c in (a, y)$使得
    $
        g'(c) = (g(a) - g(y))/(a - y) = 0
    $这和$g'(x)$在$(a, b]$上非零矛盾，所以在$(a, b]$上$g(x) != 0$

    欲证
    $
        lim_(x->a; x in (a, b]) (f(x))/(g(x)) = L
    $即需证明任意$(x_n)_(n=1)^oo subset.eq (a, b]$满足$x_n->a$都有
    $
        lim_(n->oo) = (f(x_n))/(g(x_n)) = L
    $对于给定的$x_n$，定义函数$h_n:[a, x_n]->RR$为
    $
        h_n (x) = f(x)g(x_n) - g(x)f(x_n)
    $该函数在$[a, x_n]$上连续且可微
    $
        h_n^' (x) = g(x_n)f'(x) - f(x_n)g'(x)
    $另外$x = a$或$x = x_n$时$h_n (x) = 0$，由@theorem:rolle-theorem 可知，存在$y_n in (a, x_n)$满足$h'(y_n) = 0$，那么有
    $
        g(x_n)f'(y_n) = f(x_n)g'(y_n) => (f(x_n))/(g(x_n)) = (f'(y_n))/(g'(x_n))
    $于是就有
    $
        lim_(n->oo) (f(x_n))/(g(x_n)) = lim_(n->oo) (f'(y_n))/(g'(x_n)) = L
    $
]

#problem[证明@proposition:l-hopitallrule-I][见前]
#problem[
    这个极限使用洛必达法则会得到错误的结果，为什么
    $
        lim_(x->0) x/(1+x) = lim_(x->0)1/1 = 1
    $
]
#solution[
    由于函数$f(x) = 1 + x$，在$x = 0$处$f(0) = 1 + 0 = 1$，洛必达法则要求$x->x_0$时$f(x_0) = g(x_0) = 0$，不合条件
]


#pagebreak()

#import "@preview/theorion:0.6.0": *
#import "../../utils/utils.typ": *

#counter(heading).update(0)
#set heading(numbering: appendix-heading-numbering("A"))
#set-theorion-numbering("A.1")

= 速查表

== 定义

#make_appendix_definition
#pagebreak()

== 定理

#make_appendix_theorion
#pagebreak()

== 引理

#make_appendix_lemma
#pagebreak()

== 推论

#make_appendix_corollary
#pagebreak()

== 性质

#make_appendix_property
#pagebreak()

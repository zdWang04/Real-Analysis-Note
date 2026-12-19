# 实分析笔记

## 参考用书

- Terence Tao, _Analysis I_, 4th edition, Springer, 2022.
- Terence Tao, _Analysis II_, 4th edition, Springer, 2022.

## 文档结构

```bash
./
├── assets # 封面图片
│   └── 瑞鹤图.png
├── contents
│   ├── appendix # 附录
│   │   ├── appendixA.typ # 定义/定理等速查表
│   │   └── appendixB.typ # 符号表
│   └── chapters # 正文
│       ├── chapter01.typ
│       ├── chapter02.typ
│       └── chapter03.typ
├── main.pdf
├── main.typ     # 主文件
├── README.md
└── utils 
    ├── utils.typ   # 工具函数
    └── symbols.typ # 自定义符号表
```

## 编译文档

0. 下载字体（可选）

   请前往[官方仓库 release](https://github.com/lxgw/LxgwWenKai)下载

1. 下载 `typst` 编译器

   请参阅[官方仓库](https://github.com/typst/typst)的说明


2. 编译

   在终端中运行以下命令

```bash
make       # typst 后台 watch 
make done  # kill typst 进程，停止编辑
make build # 编译文档
```

3. 阅读

   编译产生的文档默认名为 `main.pdf`

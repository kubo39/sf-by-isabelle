# Rocq と Isabelle/HOL の違い

- Rocq は数字が nat だが Isabelle は多相。
- Isabelle の定理は、自由変数が暗黙に全称化される（証明が終わると `?n` のような変数になり、何でも代入できる）。だから `∀` を書く必要がなく、むしろ書くと `cases`/`induction` の邪魔になる。前提も `⟶` ではなく `⟹` や `assumes` で書く。
- `reflexivity` と `rule refl`：Rocq の `reflexivity` は計算してから比べる。`rule refl` は計算しないので、Rocq の感覚に近いのは `simp`。
- `apply`（Rocq）にあたるのが `rule`。`rewrite` にあたるのが `subst` または `simp add:`。`rewrite <-` の代わりに `[symmetric]` を使う。
- `assert` の代わりに、Isar の `have` や `subgoal_tac` を使う。
- `destruct` は `cases`、`induction` は `induction`。
- `inversion`：Isabelle の `cases` は等式を残すので、`destruct` と `inversion` の区別はほぼなくなる。定型の inversion は `inductive_cases` で補題にしておける。
- 自動化の強さ：`simp` は交換則のようなループしそうな規則も順序付きで扱える。そのため、Rocq では `assert` が必要だった `plus_rearrange` が、`firsttry` のまま通った。
- テスト：Rocq の `Example ... reflexivity` には `by eval`（実際に実行）が対応する。
- Rocq の定理は証明項（命題が型、証明がその値）。Isabelle の定理は証明済みの事実で、証明の中身は持たない。

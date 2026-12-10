(* Round-up expansions of k limbs in the real model: one step of each generic definition of
   UpwardKReal.v, written on named values. These are the equations that link a generated listing
   (proofs/gen/Upward4Model.v, walked one statement at a time: Ulet.v, UletWalk.v) to the generic
   network, block by block: each lemma says that a block of the network applied to named values
   is the tuple or the list of other named values, given one equation per operation of the block
   (the equations a walk of the listing yields, read through the bridge in the real model).

   Every lemma of a block is a definition unfolded once, proved by rewriting its hypotheses and
   reflexivity: none needs a property of the rounding. The lemmas on a zero operand use one,
   from Flocq: a number of the format rounds to itself. They hold for every precision and every
   emin, and for all real values. Shared by the sums and the products of the four-limb IEEE layer
   (docs/developer/design/upward-k.md, "Linking each size to the generic definitions").

   - the two-sums: two_sum, fast_two_sum, two_sum_nonpos, two_sum3, two_sum3_any, from the
     operations of their listings (two roundings and a minimum for two_sum, a minimum and a maximum
     first for two_sum_nonpos, a comparison of magnitudes and two selects for two_sum3_any);
   - the sum's blocks: heads (the two_sum and the cascade), casc, tsn_from, zipw, gather, the
     sums of a list (rusum_from, rusum_left, rusum_bottom), vsum, renorm (one pass, and the last
     pair), add_k at every k >= 2 (one step: the heads, the levels, the head with level 1, the
     renormalization);
   - the guard: test of three limbs or more, test of two, safe_n, safe, gadd, gmul, fallback_two;
   - the product's blocks: ts_from, ts3_from, ts_by, level_comb, levels, vsum_m, renorm_mul,
     mul_k at every k >= 2, chain (its first pair and its fold), lexmax_first, lexmax;
   - the operations on a zero: add_up and sub_up of a format number and zero, two_sum,
     fast_two_sum and two_sum_nonpos of a format number and zero (the error is 0), mul_up, fma_up
     and fms_up with a zero factor. *)
From Stdlib Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum.
From Kairn Require Import UpwardKReal UpwardKRealSum.
Import ListNotations.
Open Scope R_scope.

Section Unfold.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RU := (round radix2 fexp Zceil).
Notation add_up := (Upward2RealSum.add_up emin prec).
Notation sub_up := (Upward2RealSum.sub_up emin prec).
Notation two_sum := (Upward2RealSum.two_sum emin prec).
Notation fast_two_sum := (Upward2RealSum.fast_two_sum emin prec).
Notation two_sum_nonpos := (Upward2RealSum.two_sum_nonpos emin prec).
Notation rusum_from := (rusum_from emin prec).
Notation rusum_left := (rusum_left emin prec).
Notation rusum_bottom := (rusum_bottom emin prec).
Notation casc := (casc emin prec).
Notation heads := (heads emin prec).
Notation tsn_from := (tsn_from emin prec).
Notation gather := (gather emin prec).
Notation vsum := (vsum emin prec).
Notation renorm := (renorm emin prec).
Notation add_k := (add_k emin prec).
Notation mul_up := (mul_up emin prec).
Notation fma_up := (fma_up emin prec).
Notation fms_up := (fms_up emin prec).
Notation two_sum3 := (two_sum3 emin prec).
Notation two_sum3_any := (two_sum3_any emin prec).
Notation ts_from := (ts_from emin prec).
Notation ts3_from := (ts3_from emin prec).
Notation ts_by := (ts_by emin prec).
Notation level_comb := (level_comb emin prec).
Notation mterm := (mterm emin prec).
Notation eterm := (eterm emin prec).
Notation level := (level emin prec).
Notation levels := (levels emin prec).
Notation chain := (chain emin prec).
Notation chain_step := (chain_step emin prec).
Notation vsum_m := (vsum_m emin prec).
Notation renorm_mul := (renorm_mul emin prec).
Notation mul_k := (mul_k emin prec).
Notation test := (test emin prec).
Notation fallback_two := (fallback_two emin prec).
Notation safe_n := (safe_n emin prec).
Notation safe := (safe emin prec).
Notation gadd := (gadd emin prec).
Notation gmul := (gmul emin prec).

(** * The two-sums, from the operations of their listings *)

(* two_sum(a, b): s = RU(a + b), t1 = RU(RU(a - s) + b), t2 = RU(RU(b - s) + a), e = min(t1, t2). *)
Lemma u_two_sum : forall a b s d1 t1 d2 t2 e,
  s = add_up a b -> d1 = sub_up a s -> t1 = add_up d1 b -> d2 = sub_up b s -> t2 = add_up d2 a ->
  e = Rmin t1 t2 -> two_sum a b = (s, e).
Proof. intros; subst; reflexivity. Qed.

(* fast_two_sum(a, b): s = RU(a + b), e = RU(RU(a - s) + b). *)
Lemma u_fast_two_sum : forall a b s d e,
  s = add_up a b -> d = sub_up a s -> e = add_up d b -> fast_two_sum a b = (s, e).
Proof. intros; subst; reflexivity. Qed.

(* two_sum_nonpos(a, b): fast_two_sum of min(a, b) and max(a, b). *)
Lemma u_two_sum_nonpos : forall a b m M s d e,
  m = Rmin a b -> M = Rmax a b -> s = add_up m M -> d = sub_up m s -> e = add_up d M ->
  two_sum_nonpos a b = (s, e).
Proof. intros; subst; reflexivity. Qed.

(* The same, the minimum and the maximum given as the first and the second (any order the
   listing's min_nl and max_nl return them in, as long as they are the minimum and the maximum). *)
Lemma u_two_sum_nonpos_fst : forall a b, fst (two_sum_nonpos a b) = add_up (Rmin a b) (Rmax a b).
Proof. reflexivity. Qed.

(* two_sum3(a, b): s = RU(a + b), r = RU(a - s), (y, k) = fast_two_sum(r, b). *)
Lemma u_two_sum3 : forall a b s r y k,
  s = add_up a b -> r = sub_up a s -> fast_two_sum r b = (y, k) -> two_sum3 a b = (s, y, k).
Proof. intros a b s r y k Es Er E. unfold UpwardKReal.two_sum3. subst. cbv zeta. rewrite E. reflexivity. Qed.

(* two_sum3_any(a, b): the operand of the greater magnitude first. *)
Lemma u_two_sum3_any : forall a b g p q,
  g = Rle_bool (Rabs b) (Rabs a) -> p = (if g then a else b) -> q = (if g then b else a) ->
  two_sum3_any a b = two_sum3 p q.
Proof. intros; subst; reflexivity. Qed.

(** * The heads of the sum *)

Lemma u_casc_O : forall b n prev, casc b n prev 0 = [].
Proof. reflexivity. Qed.

Lemma u_casc_S : forall b n prev j n' c,
  n' = sub_up n prev -> c = add_up b n' -> casc b n prev (S j) = c :: casc b n' c j.
Proof. intros; subst; reflexivity. Qed.

(* m >= 2: the two_sum of the heads, then the cascade with a the operand of the greater
   magnitude (the first on a tie) and b the other. *)
Lemma u_heads : forall x0 y0 m s c1 g a b n,
  two_sum x0 y0 = (s, c1) -> g = Rle_bool (Rabs y0) (Rabs x0) ->
  a = (if g then x0 else y0) -> b = (if g then y0 else x0) -> n = sub_up a s ->
  heads x0 y0 (S (S m)) = (s, c1 :: casc b n c1 (S m)).
Proof.
intros x0 y0 m s c1 g a b n E Eg Ea Eb En. unfold UpwardKReal.heads. rewrite E. subst. reflexivity.
Qed.

Lemma u_heads_1 : forall x0 y0 s c1, two_sum x0 y0 = (s, c1) -> heads x0 y0 1 = (s, [c1]).
Proof. intros x0 y0 s c1 E. unfold UpwardKReal.heads. rewrite E. reflexivity. Qed.

(** * The levels of the sum *)

Lemma u_tsn_from_nil : forall acc, tsn_from acc [] = (acc, []).
Proof. reflexivity. Qed.

Lemma u_tsn_from_cons : forall acc t l a e r es,
  two_sum_nonpos acc t = (a, e) -> tsn_from a l = (r, es) -> tsn_from acc (t :: l) = (r, e :: es).
Proof.
intros acc t l a e r es E1 E2.
transitivity (let '(a', e') := two_sum_nonpos acc t in let '(r', es') := tsn_from a' l in (r', e' :: es'));
  [reflexivity|].
rewrite E1. cbv beta iota. rewrite E2. reflexivity.
Qed.

Lemma u_zipw_cons : forall (f : R -> R -> R * R) x a y b,
  zipw f (x :: a) (y :: b) = f x y :: zipw f a b.
Proof. reflexivity. Qed.

Lemma u_zipw_nil : forall (f : R -> R -> R * R) a, zipw f [] a = [].
Proof. reflexivity. Qed.

Lemma u_gather_S : forall m c cs s e ps eprev carries t errs,
  tsn_from c (s :: eprev ++ carries) = (t, errs) ->
  gather (S m) (c :: cs) ((s, e) :: ps) eprev carries = t :: gather m cs ps [e] errs.
Proof.
intros m c cs s e ps eprev carries t errs E.
transitivity (let '(t', errs') := tsn_from c (s :: eprev ++ carries) in t' :: gather m cs ps [e] errs');
  [reflexivity|].
rewrite E. reflexivity.
Qed.

Lemma u_gather_O : forall c cs s e ps eprev carries,
  gather 0 (c :: cs) ((s, e) :: ps) eprev carries =
  rusum_left (c :: s :: eprev ++ carries) :: gather 0 cs ps [e] [].
Proof. reflexivity. Qed.

Lemma u_gather_nil : forall m ps eprev carries,
  gather m [] ps eprev carries = [rusum_left (eprev ++ carries)].
Proof. intros m [|[s e] ps] eprev carries; reflexivity. Qed.

(** * The sums of a list *)

Lemma u_rusum_from_nil : forall acc, rusum_from acc [] = acc.
Proof. reflexivity. Qed.

Lemma u_rusum_from_cons : forall acc t l a,
  a = add_up acc t -> rusum_from acc (t :: l) = rusum_from a l.
Proof. intros; subst; reflexivity. Qed.

Lemma u_rusum_left_cons : forall a l, rusum_left (a :: l) = rusum_from a l.
Proof. reflexivity. Qed.

Lemma u_rusum_bottom_one : forall a, rusum_bottom [a] = a.
Proof. reflexivity. Qed.

Lemma u_rusum_bottom_cons2 : forall a b l r s,
  rusum_bottom (b :: l) = r -> s = add_up r a -> rusum_bottom (a :: b :: l) = s.
Proof. intros a b l r s E1 E2. subst. reflexivity. Qed.

(** * Renormalization *)

Lemma u_vsum_one : forall t, vsum [t] = (t, []).
Proof. reflexivity. Qed.

Lemma u_vsum_cons2 : forall t t' l v es v' w,
  vsum (t' :: l) = (v, es) -> two_sum_nonpos t v = (v', w) -> vsum (t :: t' :: l) = (v', w :: es).
Proof. intros t t' l v es v' w E1 E2. rewrite vsum_cons2, E1. cbv beta iota. rewrite E2. reflexivity. Qed.

(* One pass, k >= 3 limbs out: the vector sum of the terms after the first, the top operation on
   the first and its sum, then the next pass on what is left with two_sum_nonpos. *)
Lemma u_renorm_pass : forall (top : R -> R -> R * R) b0 r1 rest k v es z0 w1,
  vsum (r1 :: rest) = (v, es) -> top b0 v = (z0, w1) ->
  renorm top (b0 :: r1 :: rest) (S (S (S k))) = z0 :: renorm two_sum_nonpos (w1 :: es) (S (S k)).
Proof.
intros top b0 r1 rest k v es z0 w1 E1 E2. rewrite renorm_pass, E1. cbv beta iota. rewrite E2. reflexivity.
Qed.

(* The last pair: the top operation on the first term and the sum of the others. *)
Lemma u_renorm_two : forall (top : R -> R -> R * R) b0 r1 rest r z0 z1,
  rusum_bottom (r1 :: rest) = r -> top b0 r = (z0, z1) ->
  renorm top (b0 :: r1 :: rest) 2 = [z0; z1].
Proof.
intros top b0 r1 rest r z0 z1 E1 E2. rewrite renorm_two, E1. cbv beta iota. rewrite E2. reflexivity.
Qed.

(** * The sum *)

(* add_k on operands of two limbs or more: the heads, the pairs of the later limbs, the levels,
   the head with level 1 (two_sum), then renorm with two_sum at the top. *)
Lemma u_add_k : forall m x0 x1 xs y0 ys s0 cs t1 trest v g,
  heads x0 y0 (S (length xs)) = (s0, cs) ->
  gather m cs (zipw two_sum_nonpos (x1 :: xs) ys) [] [] = t1 :: trest ->
  two_sum s0 t1 = (v, g) ->
  add_k m (x0 :: x1 :: xs) (y0 :: ys) = renorm two_sum (v :: g :: trest) (S (S (length xs))).
Proof.
intros m x0 x1 xs y0 ys s0 cs t1 trest v g E1 E2 E3.
unfold UpwardKReal.add_k. cbv beta iota zeta. cbn [length].
rewrite E1. cbv beta iota. rewrite E2. cbv beta iota. rewrite E3. reflexivity.
Qed.

(** * The guard *)

Lemma u_test_cons3 : forall a b c z g1 g2,
  g1 = Req_bool (RU (a + b)) a -> g2 = test (b :: c :: z) ->
  test (a :: b :: c :: z) = (g1 && g2)%bool.
Proof. intros; subst; reflexivity. Qed.

Lemma u_test_two : forall a b, test [a; b] = true.
Proof. reflexivity. Qed.

Lemma u_safe_n_O : forall z, safe_n 0 z = if test z then z else fallback_two z.
Proof. reflexivity. Qed.

Lemma u_safe_n_S : forall n z,
  safe_n (S n) z = if test z then z else safe_n n (renorm two_sum z (length z)).
Proof. reflexivity. Qed.

Lemma u_safe : forall z, safe z = safe_n (length z - 2) z.
Proof. reflexivity. Qed.

Lemma u_gadd : forall m x y, gadd m x y = safe_n (length (add_k m x y) - 2) (add_k m x y).
Proof. reflexivity. Qed.

Lemma u_gmul : forall n P Q, gmul n P Q = safe_n n (mul_k P Q).
Proof. reflexivity. Qed.

(* The fallback on two limbs or more: two_sum of the head and the sum of the others, then zeros. *)
Lemma u_fallback_two : forall z0 r1 rest r h l,
  rusum_bottom (r1 :: rest) = r -> two_sum z0 r = (h, l) ->
  fallback_two (z0 :: r1 :: rest) = h :: l :: repeat 0 (length rest).
Proof.
intros z0 r1 rest r h l E1 E2. unfold UpwardKReal.fallback_two. cbv beta iota.
rewrite E1. cbv beta iota. rewrite E2. reflexivity.
Qed.

(** * The product's blocks *)

Lemma u_ts_from_nil : forall acc, ts_from acc [] = (acc, []).
Proof. reflexivity. Qed.

Lemma u_ts_from_cons : forall acc t l a e r es,
  two_sum acc t = (a, e) -> ts_from a l = (r, es) -> ts_from acc (t :: l) = (r, e :: es).
Proof.
intros acc t l a e r es E1 E2.
transitivity (let '(a', e') := two_sum acc t in let '(r', es') := ts_from a' l in (r', e' :: es'));
  [reflexivity|].
rewrite E1. cbv beta iota. rewrite E2. reflexivity.
Qed.

Lemma u_ts3_from_nil : forall acc, ts3_from acc [] = (acc, []).
Proof. reflexivity. Qed.

Lemma u_ts3_from_cons : forall acc t l a y k r es,
  two_sum3_any acc t = (a, y, k) -> ts3_from a l = (r, es) ->
  ts3_from acc (t :: l) = (r, y :: k :: es).
Proof.
intros acc t l a y k r es E1 E2.
transitivity (let '(a', y', k') := two_sum3_any acc t in let '(r', es') := ts3_from a' l in (r', y' :: k' :: es'));
  [reflexivity|].
rewrite E1. cbv beta iota. rewrite E2. reflexivity.
Qed.

Lemma u_ts_by_true : forall acc l, ts_by true acc l = ts3_from acc l.
Proof. reflexivity. Qed.

Lemma u_ts_by_false : forall acc l, ts_by false acc l = ts_from acc l.
Proof. reflexivity. Qed.

Lemma u_level_comb_nil : forall use3 pa ea s e,
  two_sum_nonpos pa ea = (s, e) -> level_comb use3 [] pa ea = (s, [e]).
Proof. intros use3 pa ea s e E. unfold UpwardKReal.level_comb. cbv beta iota. rewrite E. reflexivity. Qed.

Lemma u_level_comb_3 : forall p ps pa ea s y k,
  two_sum3_any pa ea = (s, y, k) -> level_comb true (p :: ps) pa ea = (s, [y; k]).
Proof. intros p ps pa ea s y k E. unfold UpwardKReal.level_comb. cbv beta iota. rewrite E. reflexivity. Qed.

Lemma u_level_comb_2 : forall p ps pa ea s e,
  two_sum pa ea = (s, e) -> level_comb false (p :: ps) pa ea = (s, [e]).
Proof. intros p ps pa ea s e E. unfold UpwardKReal.level_comb. cbv beta iota. rewrite E. reflexivity. Qed.

Lemma u_mterm : forall P Q i j, mterm P Q i j = mul_up (nth i P 0) (nth j Q 0).
Proof. reflexivity. Qed.

Lemma u_eterm : forall P Q i j, eterm P Q i j = fms_up (nth i P 0) (nth j Q 0) (mterm P Q i j).
Proof. reflexivity. Qed.

(* One level: the products by a head, the products of two tails, the errors and the carries,
   the two partial sums. *)
Lemma u_level : forall P Q k j carries use3 pa0 c1 ps pa c2 L ea c3 acc c4,
  use3 = Nat.leb j (k - 3) ->
  two_sum_nonpos (mterm P Q 0 j) (mterm P Q j 0) = (pa0, c1) ->
  ps = map (fun i => mterm P Q i (j - i)) (seq 1 (Nat.pred j)) ->
  ts_by use3 pa0 ps = (pa, c2) ->
  L = lerrs emin prec P Q j ++ carries ->
  tsn_from (hd 0 L) (tl L) = (ea, c3) ->
  level_comb use3 ps pa ea = (acc, c4) ->
  level P Q k j carries = (acc, c1 :: c2 ++ c3 ++ c4).
Proof.
intros P Q k j carries use3 pa0 c1 ps pa c2 L ea c3 acc c4 Eu E1 Ep E2 EL E3 E4.
subst use3 ps L. unfold UpwardKReal.level. cbv zeta.
rewrite E1. cbv beta iota. rewrite E2. cbv beta iota. rewrite E3. cbv beta iota. rewrite E4.
reflexivity.
Qed.

Lemma u_levels_O : forall P Q k j carries, levels P Q k j 0 carries = ([], carries).
Proof. reflexivity. Qed.

Lemma u_levels_S : forall P Q k j n carries t c ts c',
  level P Q k j carries = (t, c) -> levels P Q k (S j) n c = (ts, c') ->
  levels P Q k j (S n) carries = (t :: ts, c').
Proof.
intros P Q k j n carries t c ts c' E1 E2.
transitivity (let '(t', c0) := level P Q k j carries in let '(ts', c0') := levels P Q k (S j) n c0 in
               (t' :: ts', c0'));
  [reflexivity|].
rewrite E1. cbv beta iota. rewrite E2. reflexivity.
Qed.

Lemma u_chain : forall P Q k ij rest,
  chain_pairs k = ij :: rest ->
  chain P Q k = fold_left (chain_step P Q) rest (mul_up (nth (fst ij) P 0) (nth (snd ij) Q 0)).
Proof. intros P Q k ij rest E. unfold UpwardKReal.chain. rewrite E. reflexivity. Qed.

Lemma u_fold_chain_cons : forall P Q ij rest c c',
  c' = fma_up (nth (fst ij) P 0) (nth (snd ij) Q 0) c ->
  fold_left (chain_step P Q) (ij :: rest) c = fold_left (chain_step P Q) rest c'.
Proof. intros; subst; reflexivity. Qed.

Lemma u_vsum_m_one : forall n t, vsum_m n [t] = (t, []).
Proof. reflexivity. Qed.

Lemma u_vsum_m_two_sum : forall t t' l v es v' w,
  vsum_m 0 (t' :: l) = (v, es) -> two_sum t v = (v', w) -> vsum_m 0 (t :: t' :: l) = (v', w :: es).
Proof.
intros t t' l v es v' w E1 E2.
transitivity (let '(v0, es0) := vsum_m 0 (t' :: l) in let '(v0', w0) := two_sum t v0 in (v0', w0 :: es0));
  [reflexivity|].
rewrite E1. cbv beta iota. rewrite E2. reflexivity.
Qed.

Lemma u_vsum_m_two_sum3 : forall n t t' l v es s y k3,
  vsum_m n (t' :: l) = (v, es) -> two_sum3_any t v = (s, y, k3) ->
  vsum_m (S n) (t :: t' :: l) = (s, y :: k3 :: es).
Proof.
intros n t t' l v es s y k3 E1 E2.
transitivity (let '(v0, es0) := vsum_m n (t' :: l) in let '(s0, y0, k0) := two_sum3_any t v0 in
               (s0, y0 :: k0 :: es0));
  [reflexivity|].
rewrite E1. cbv beta iota. rewrite E2. reflexivity.
Qed.

Lemma u_renorm_mul_pass : forall b0 r1 rest k3 v es z0 w1,
  vsum_m k3 (r1 :: rest) = (v, es) -> fast_two_sum b0 v = (z0, w1) ->
  renorm_mul (b0 :: r1 :: rest) (S (S (S k3))) = z0 :: renorm two_sum_nonpos (w1 :: es) (S (S k3)).
Proof.
intros b0 r1 rest k3 v es z0 w1 E1 E2. unfold UpwardKReal.renorm_mul. cbv beta iota.
rewrite E1. cbv beta iota. rewrite E2. reflexivity.
Qed.

Lemma u_renorm_mul_two : forall b0 r1 rest r z0 z1,
  rusum_bottom (r1 :: rest) = r -> fast_two_sum b0 r = (z0, z1) ->
  renorm_mul (b0 :: r1 :: rest) 2 = [z0; z1].
Proof.
intros b0 r1 rest r z0 z1 E1 E2. unfold UpwardKReal.renorm_mul. cbv beta iota.
rewrite E1. cbv beta iota. rewrite E2. reflexivity.
Qed.

(* mul_k on k >= 2 limbs: the leading product, the levels 1..k-2, the last term (the chain, the
   errors of level k-2 and the carries, summed rounding up), then the product's renormalization. *)
Lemma u_mul_k : forall P Q k2 p ts carries tlast,
  length P = S (S k2) ->
  p = mterm P Q 0 0 ->
  levels P Q (S (S k2)) 1 k2 [] = (ts, carries) ->
  tlast = rusum_left (chain P Q (S (S k2)) :: lerrs emin prec P Q (S k2) ++ carries) ->
  mul_k P Q = renorm_mul (p :: ts ++ [tlast]) (S (S k2)).
Proof.
intros P Q k2 p ts carries tlast Hl Ep E Et. unfold UpwardKReal.mul_k. rewrite Hl. cbv beta iota zeta.
rewrite E. cbv beta iota. subst. reflexivity.
Qed.

Lemma u_lexmax_first_cons : forall a z b w,
  UpwardKReal.lexmax_first (a :: z) (b :: w) =
  if Req_EM_T a b then UpwardKReal.lexmax_first z w else if Rlt_dec b a then true else false.
Proof. reflexivity. Qed.

Lemma u_lexmax_first_nil_l : forall w, UpwardKReal.lexmax_first [] w = true.
Proof. reflexivity. Qed.

Lemma u_lexmax : forall z w, UpwardKReal.lexmax z w = if UpwardKReal.lexmax_first z w then z else w.
Proof. reflexivity. Qed.

(** * The operations on a zero *)

Lemma u_RU_format : forall a, format a -> RU a = a.
Proof. intros a F. apply round_generic; [auto with typeclass_instances|exact F]. Qed.

Lemma u_add_up_0_r : forall a, format a -> add_up a 0 = a.
Proof. intros a F. unfold Upward2RealSum.add_up. rewrite Rplus_0_r. exact (u_RU_format a F). Qed.

Lemma u_add_up_0_l : forall a, format a -> add_up 0 a = a.
Proof. intros a F. unfold Upward2RealSum.add_up. rewrite Rplus_0_l. exact (u_RU_format a F). Qed.

Lemma u_sub_up_0_r : forall a, format a -> sub_up a 0 = a.
Proof. intros a F. unfold Upward2RealSum.sub_up. rewrite Rminus_0_r. exact (u_RU_format a F). Qed.

Lemma u_sub_up_same : forall a, sub_up a a = 0.
Proof.
intros a. unfold Upward2RealSum.sub_up. replace (a - a) with 0 by ring. apply round_0; auto with typeclass_instances.
Qed.

Lemma u_add_up_opp : forall a, add_up (- a) a = 0.
Proof.
intros a. unfold Upward2RealSum.add_up. replace (- a + a) with 0 by ring.
apply round_0; auto with typeclass_instances.
Qed.

Lemma u_two_sum_0_r : forall a, format a -> two_sum a 0 = (a, 0).
Proof.
intros a F. unfold Upward2RealSum.two_sum. cbv zeta. rewrite (u_add_up_0_r a F), u_sub_up_same.
rewrite (u_add_up_0_l 0 (generic_format_0 radix2 fexp)).
unfold Upward2RealSum.sub_up. replace (0 - a) with (- a) by ring.
rewrite (u_RU_format (- a) (generic_format_opp _ _ _ F)), u_add_up_opp.
rewrite Rmin_left by lra. reflexivity.
Qed.

Lemma u_two_sum_0_l : forall a, format a -> two_sum 0 a = (a, 0).
Proof.
intros a F. unfold Upward2RealSum.two_sum. cbv zeta. rewrite (u_add_up_0_l a F).
unfold Upward2RealSum.sub_up. replace (0 - a) with (- a) by ring. replace (a - a) with 0 by ring.
rewrite (u_RU_format (- a) (generic_format_opp _ _ _ F)), u_add_up_opp.
rewrite round_0 by auto with typeclass_instances. rewrite (u_add_up_0_l 0 (generic_format_0 radix2 fexp)).
rewrite Rmin_right by lra. reflexivity.
Qed.

Lemma u_fast_two_sum_0_r : forall a, format a -> fast_two_sum a 0 = (a, 0).
Proof.
intros a F. unfold Upward2RealSum.fast_two_sum. cbv zeta. rewrite (u_add_up_0_r a F), u_sub_up_same.
rewrite (u_add_up_0_l 0 (generic_format_0 radix2 fexp)). reflexivity.
Qed.

Lemma u_fast_two_sum_0_l : forall a, format a -> fast_two_sum 0 a = (a, 0).
Proof.
intros a F. unfold Upward2RealSum.fast_two_sum. cbv zeta. rewrite (u_add_up_0_l a F).
unfold Upward2RealSum.sub_up. replace (0 - a) with (- a) by ring.
rewrite (u_RU_format (- a) (generic_format_opp _ _ _ F)), u_add_up_opp. reflexivity.
Qed.

Lemma u_mul_up_0_l : forall b, mul_up 0 b = 0.
Proof. intros b. unfold UpwardKReal.mul_up. rewrite Rmult_0_l. apply round_0; auto with typeclass_instances. Qed.

Lemma u_mul_up_0_r : forall a, mul_up a 0 = 0.
Proof. intros a. unfold UpwardKReal.mul_up. rewrite Rmult_0_r. apply round_0; auto with typeclass_instances. Qed.

Lemma u_fma_up_0_l : forall b c, format c -> fma_up 0 b c = c.
Proof. intros b c F. unfold UpwardKReal.fma_up. rewrite Rmult_0_l, Rplus_0_l. exact (u_RU_format c F). Qed.

Lemma u_fma_up_0_r : forall a c, format c -> fma_up a 0 c = c.
Proof. intros a c F. unfold UpwardKReal.fma_up. rewrite Rmult_0_r, Rplus_0_l. exact (u_RU_format c F). Qed.

Lemma u_fms_up_0_l : forall b c, format c -> fms_up 0 b c = - c.
Proof.
intros b c F. unfold UpwardKReal.fms_up. rewrite Rmult_0_l. replace (0 - c) with (- c) by ring.
exact (u_RU_format (- c) (generic_format_opp _ _ _ F)).
Qed.

Lemma u_fms_up_0_r : forall a c, format c -> fms_up a 0 c = - c.
Proof.
intros a c F. unfold UpwardKReal.fms_up. rewrite Rmult_0_r. replace (0 - c) with (- c) by ring.
exact (u_RU_format (- c) (generic_format_opp _ _ _ F)).
Qed.

End Unfold.

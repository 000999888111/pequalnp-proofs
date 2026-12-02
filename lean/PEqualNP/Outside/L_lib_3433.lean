import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3433_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity



def st (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) := gs.foldl st w

def good (gs : List Gate) : Prop := ∀ g ∈ gs,
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

lemma run_app (a b : List Gate) (w : List Bool) : run (a ++ b) w = run b (run a w) := by
  simp [run, List.foldl_append]

lemma run_len (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (st w g)).length = _
    rw [ih]
    simp [st]
    omega

lemma read_app (w v : List Bool) (i : ℕ) (h : i < w.length) :
    (w ++ v).getD i false = w.getD i false := by
  simp [List.getD, List.getElem?_append_left h]

lemma run_read (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (st w g)).getD i false = _
    rw [ih _ (by simp [st]; omega), st, read_app _ _ _ h]

lemma good_app (a b : List Gate) : good (a ++ b) ↔ good a ∧ good b := by
  simp only [good, List.mem_append]
  aesop

abbrev inp (n : ℕ) := Fin n → Bool

def readW {n : ℕ} (gs : List Gate) (i : ℕ) (x : inp n) : Bool :=
  (run gs (List.ofFn x)).getD i false

def wire {n : ℕ} (gs : List Gate) (P : inp n → Prop) (i : ℕ) (f : inp n → Bool) : Prop :=
  i < n + gs.length ∧ ∀ x, P x → readW gs i x = f x

lemma input_wire {n} (gs : List Gate) (P : inp n → Prop) (i : Fin n) :
    wire gs P i.val (fun x => x i) := by
  refine ⟨by omega, fun x _ => ?_⟩
  rw [readW, run_read _ _ _ (by simp)]
  simp [List.getD, i.isLt]

lemma wire_app {n} {a b : List Gate} {P : inp n → Prop} {i f} (h : wire a P i f) :
    wire (a ++ b) P i f := by
  refine ⟨?_, fun x hx => ?_⟩
  · have := h.1
    simp
    omega
  rw [readW, run_app, run_read _ _ _ (by simpa [run_len] using h.1)]
  exact h.2 x hx

lemma wire_weak {n} {gs : List Gate} {P Q : inp n → Prop} {i f}
    (h : wire gs P i f) (hp : ∀ x, Q x → P x) : wire gs Q i f :=
  ⟨h.1, fun x hx => h.2 x (hp x hx)⟩

lemma wire_congr {n} {gs : List Gate} {P : inp n → Prop} {i f g}
    (h : wire gs P i f) (hp : ∀ x, P x → f x = g x) : wire gs P i g :=
  ⟨h.1, fun x hx => (h.2 x hx).trans (hp x hx)⟩

def build {n : ℕ} (a : List Gate) (k : ℕ) (P : inp n → Prop) (f : inp n → Bool) : Prop :=
  ∃ b : List Gate, ∃ i, good b ∧ b.length ≤ k ∧ wire (a ++ b) P i f

lemma build_wire {n} {a : List Gate} {P : inp n → Prop} {f i} (h : wire a P i f) : build a 0 P f :=
  ⟨[], i, by simp [good], by simp, by simpa using h⟩

lemma build_le {n} {a : List Gate} {P : inp n → Prop} {f k l} (h : build a k P f) (hk : k ≤ l) :
    build a l P f := by
  obtain ⟨b,i,hb,hk',hi⟩ := h
  exact ⟨b,i,hb,hk'.trans hk,hi⟩

lemma build_bind {n} {a : List Gate} {P : inp n → Prop} {f g k l}
    (h : build a k P f) (H : ∀ b i, wire (a ++ b) P i f → build (a ++ b) l P g) :
    build a (k + l) P g := by
  obtain ⟨b,i,hb,hk,hi⟩ := h
  obtain ⟨c,j,hc,hl,hj⟩ := H b i hi
  exact ⟨b++c,j,(good_app ..).2 ⟨hb,hc⟩,by simpa using Nat.add_le_add hk hl,
    by simpa [List.append_assoc] using hj⟩

lemma build_gate {n} (a : List Gate) (P : inp n → Prop) (op : GateOp) (is : List ℕ)
    (h : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (hl : is.length ≤ 2) :
    build a 1 P (fun x => op.eval (is.map fun i => readW a i x)) := by
  refine ⟨[⟨op,is⟩],n+a.length,?_,by simp,?_,?_⟩
  · simpa [good, hl] using h
  · simp
  · intro x hx
    have H : (run a (List.ofFn x)).length = n + a.length := by simp [run_len]
    simp [readW, run, st, List.getD, ← H]

lemma build_const {n} (a : List Gate) (P : inp n → Prop) (v : Bool) : build a 1 P (fun _ => v) := by
  cases v
  · simpa [GateOp.eval] using build_gate a P .or [] (by simp) (by simp)
  · simpa [GateOp.eval] using build_gate a P .and [] (by simp) (by simp)

lemma build_binary {n} {a : List Gate} {P : inp n → Prop} {i j f g}
    (hi : wire a P i f) (hj : wire a P j g) (op : GateOp)
    (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    build a 1 P (fun x => op.eval [f x,g x]) := by
  obtain ⟨b,r,hb,hl,hr⟩ := build_gate a P op [i,j] hop (by simp)
  exact ⟨b,r,hb,hl,wire_congr hr (fun x hx => by simp [hi.2 x hx, hj.2 x hx])⟩

lemma build_and {n} {a : List Gate} {P : inp n → Prop} {i j f g}
    (hi : wire a P i f) (hj : wire a P j g) : build a 1 P (fun x => f x && g x) := by
  simpa [GateOp.eval] using build_binary hi hj .and (by simp)

lemma build_or {n} {a : List Gate} {P : inp n → Prop} {i j f g}
    (hi : wire a P i f) (hj : wire a P j g) : build a 1 P (fun x => f x || g x) := by
  simpa [GateOp.eval] using build_binary hi hj .or (by simp)

lemma build_congr {n} {a : List Gate} {P : inp n → Prop} {f g k} (h : build a k P f)
    (H : ∀ x, P x → f x = g x) : build a k P g := by
  obtain ⟨b,i,hb,hl,hi⟩ := h
  exact ⟨b,i,hb,hl,wire_congr hi H⟩

lemma build_weak {n} {a : List Gate} {P Q : inp n → Prop} {f k} (h : build a k P f)
    (H : ∀ x, Q x → P x) : build a k Q f := by
  obtain ⟨b,i,hb,hl,hi⟩ := h
  exact ⟨b,i,hb,hl,wire_weak hi H⟩

def consts {n} (a : List Gate) (P : inp n → Prop) (z o : ℕ) : Prop :=
  wire a P z (fun _ => false) ∧ wire a P o (fun _ => true)

lemma consts_app {n} {a b : List Gate} {P : inp n → Prop} {z o} (h : consts a P z o) :
    consts (a++b) P z o := ⟨wire_app h.1, wire_app h.2⟩

lemma build_any {α : Type} {n} {P : inp n → Prop} (L : List α) (F : α → inp n → Bool)
    (k z o : ℕ) (H : ∀ (a : List Gate) i, i ∈ L → consts a P z o → build a k P (F i)) :
    ∀ a, consts a P z o →
      build a (L.length * (k+1)) P (fun x => L.any fun i => F i x) := by
  induction L with
  | nil => intro a hc; simpa using build_wire hc.1
  | cons i L ih =>
    intro a hc
    have B := build_bind (H a i (by simp) hc) (l := L.length * (k+1) + 1) (fun b j hj =>
      build_bind (ih (fun c q hq => H c q (by simp [hq])) (a++b) (consts_app hc))
        (fun _ _ hr => build_or (wire_app hj) hr))
    rw [List.length_cons, Nat.succ_mul]
    have eq : L.length * (k+1) + (k+1) = k + (L.length * (k+1) + 1) := by omega
    rw [eq]
    exact B

lemma build_all {α : Type} {n} {P : inp n → Prop} (L : List α) (F : α → inp n → Bool)
    (k z o : ℕ) (H : ∀ (a : List Gate) i, i ∈ L → consts a P z o → build a k P (F i)) :
    ∀ a, consts a P z o →
      build a (L.length * (k+1)) P (fun x => L.all fun i => F i x) := by
  induction L with
  | nil => intro a hc; simpa using build_wire hc.2
  | cons i L ih =>
    intro a hc
    have B := build_bind (H a i (by simp) hc) (l := L.length * (k+1) + 1) (fun b j hj =>
      build_bind (ih (fun c q hq => H c q (by simp [hq])) (a++b) (consts_app hc))
        (fun _ _ hr => build_and (wire_app hj) hr))
    rw [List.length_cons, Nat.succ_mul]
    have eq : L.length * (k+1) + (k+1) = k + (L.length * (k+1) + 1) := by omega
    rw [eq]
    exact B

lemma build_collect {α : Type} [DecidableEq α] {n} {P : inp n → Prop} (L : List α)
    (F : α → inp n → Bool) (k z o : ℕ)
    (H : ∀ (a : List Gate) i, i ∈ L → consts a P z o → build a k P (F i)) :
    ∀ a, consts a P z o →
      ∃ b : List Gate, ∃ refs : α → ℕ, good b ∧ b.length ≤ L.length * k ∧
        ∀ i ∈ L, wire (a ++ b) P (refs i) (F i) := by
  induction L with
  | nil => exact fun _ _ => ⟨[],fun _ => z,by simp [good],by simp,by simp⟩
  | cons i L ih =>
    intro a hc
    obtain ⟨b,j,hb,hbl,hj⟩ := H a i (by simp) hc
    obtain ⟨c,refs,hc',hcl,hr⟩ :=
      ih (fun c q hq => H c q (by simp [hq])) (a++b) (consts_app hc)
    refine ⟨b++c,fun q => if q = i then j else refs q,(good_app ..).2 ⟨hb,hc'⟩,?_,?_⟩
    · simp [Nat.succ_mul]; omega
    · intro q hq
      by_cases e : q = i
      · subst q
        simpa [List.append_assoc] using (wire_app (b := c) hj)
      · simpa [e, List.append_assoc] using hr q (by simpa [e] using hq)

lemma wire_actual {n} {a : List Gate} {P : inp n → Prop} {i : ℕ} (hi : i < n + a.length) :
    wire a P i (readW a i) := ⟨hi, fun _ _ => rfl⟩


noncomputable section SparseSemantics

abbrev input (n : ℕ) := Fin n → Bool

def support {n} (x : input n) := Finset.univ.filter (fun i => x i = true)

def inj {n m} (h : Fin n → Fin m) (x : input n) := Set.InjOn h ↑(support x)

def pairs (n : ℕ) : List (Fin n × Fin n) := Finset.univ.toList

def inds (n : ℕ) : List (Fin n) := Finset.univ.toList

def subsets (m : ℕ) : List (Finset (Fin m)) := Finset.univ.toList

lemma pairs_len (n : ℕ) : (pairs n).length = n ^ 2 := by simp [pairs, pow_two]
lemma inds_len (n : ℕ) : (inds n).length = n := by simp [inds]
lemma subsets_len (m : ℕ) : (subsets m).length = 2 ^ m := by simp [subsets, Fintype.card_finset]

def hit {n m} (h : Fin n → Fin m) (p : Fin n × Fin n) (x : input n) : Bool :=
  if p.1 ≠ p.2 ∧ h p.1 = h p.2 then x p.1 && x p.2 else false

def collision {n m} (h : Fin n → Fin m) (x : input n) := (pairs n).any fun p => hit h p x

lemma collision_false {n m} (h : Fin n → Fin m) (x : input n) :
    collision h x = false ↔ inj h x := by
  classical
  have aux : collision h x = true ↔ ¬ inj h x := by
    simp only [collision, List.any_eq_true, pairs, Finset.mem_toList, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i,j⟩, hp⟩ H
      by_cases e : i ≠ j ∧ h i = h j
      · simp [hit, e] at hp
        exact e.1 (H (by simpa [support] using hp.1) (by simpa [support] using hp.2) e.2)
      · simp [hit, e] at hp
    · intro H
      by_contra HH
      apply H
      intro i hi j hj he
      by_contra hn
      apply HH
      refine ⟨(i,j), ?_⟩
      have hi' : x i = true := by simpa [support] using hi
      have hj' : x j = true := by simpa [support] using hj
      simp [hit, hn, he, hi', hj']
  cases hh : collision h x <;> simp_all

def restrict {n m} (h : Fin n → Fin m) (S : Finset (Fin m)) (x : input n) (i : Fin n) : Bool :=
  if h i ∈ S then x i else false

def hasColor {n m} (h : Fin n → Fin m) (j : Fin m) (x : input n) : Bool :=
  (inds n).any fun i => if h i = j then x i else false

def occupied {n m} (h : Fin n → Fin m) (S : Finset (Fin m)) (x : input n) : Bool :=
  S.toList.all fun j => hasColor h j x

def negative {n m} (h : Fin n → Fin m) (i : Fin n) (x : input n) : Bool :=
  (inds n).any fun j => if j ≠ i ∧ h j = h i then x j else false

lemma occupied_true {n m} (h : Fin n → Fin m) (S : Finset (Fin m)) (x : input n) :
    occupied h S x = true ↔ ∀ k ∈ S, ∃ i, h i = k ∧ x i = true := by
  simp only [occupied, List.all_eq_true, Finset.mem_toList, hasColor, List.any_eq_true, inds,
    Finset.mem_univ, true_and]
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro _
  apply exists_congr
  intro i
  by_cases e : h i = k <;> simp [e]

lemma neg_true {n m} (h : Fin n → Fin m) (i : Fin n) (x : input n) :
    negative h i x = true ↔ ∃ j, j ≠ i ∧ h j = h i ∧ x j = true := by
  simp only [negative, List.any_eq_true, inds, Finset.mem_toList, Finset.mem_univ, true_and]
  apply exists_congr
  intro j
  by_cases e : j ≠ i ∧ h j = h i <;> simp [e, ← and_assoc]

lemma neg_eq {n m} (h : Fin n → Fin m) (S : Finset (Fin m)) (x : input n) (i : Fin n)
    (hi : h i ∈ S) (H : inj h x) (ho : occupied h S x = true) :
    negative h i x = Bool.not (restrict h S x i) := by
  simp [restrict, hi]
  cases e : x i with
  | false =>
    obtain ⟨j,hj,hx⟩ := (occupied_true h S x).1 ho (h i) hi
    exact (neg_true h i x).2 ⟨j, by rintro rfl; simp_all, hj, hx⟩
  | true =>
    cases hn : negative h i x with
    | false => rfl
    | true =>
      obtain ⟨j, hj, he, hx⟩ := (neg_true h i x).1 hn
      exact False.elim (hj (H (by simpa [support] using hx) (by simpa [support] using e) he))

def branch {n m} (f live : input n → Bool) (h : Fin n → Fin m) (S : Finset (Fin m)) (x : input n) :=
  occupied h S x && (f (restrict h S x) && live (restrict h S x))

def block {n m} (f live : input n → Bool) (h : Fin n → Fin m) (x : input n) :=
  collision h x || (subsets m).any fun S => branch f live h S x

lemma block_positive {n m} (f live : input n → Bool) (h : Fin n → Fin m) (x : input n)
    (hl : live x = true) (hf : f x = true) : block f live h x = true := by
  classical
  let S := (support x).image h
  have hr : restrict h S x = x := by
    funext i
    by_cases hi : x i = true
    · have : h i ∈ S := Finset.mem_image.mpr ⟨i, by simp [support, hi], rfl⟩
      simp [restrict, this]
    · have : x i = false := by simpa using hi
      simp [restrict, this]
  have ho : occupied h S x = true := (occupied_true h S x).2 (by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨i,rfl,by simpa [support] using hi⟩)
  apply Bool.or_eq_true_iff.mpr
  right
  exact List.any_eq_true.mpr ⟨S, by simp [subsets], by simp [branch, ho, hr, hf, hl]⟩

lemma block_sound {n m D} (f live : input n → Bool) (h : Fin n → Fin m) (x : input n)
    (hm : ∀ x y : input n, (support x).card ≤ D → live x = true → (support y).card ≤ D → live y = true →
      (∀ i, x i = true → y i = true) → f x = true → f y = true)
    (hd : (support x).card ≤ D) (hl : live x = true) (hi : inj h x)
    (hb : block f live h x = true) : f x = true := by
  rw [block, (collision_false h x).2 hi, Bool.false_or] at hb
  obtain ⟨S, -, hS⟩ := List.any_eq_true.mp hb
  simp only [branch, Bool.and_eq_true] at hS
  have hs : ∀ i, restrict h S x i = true → x i = true := by
    intro i
    by_cases e : h i ∈ S <;> simp [restrict, e]
  apply hm _ x ((Finset.card_le_card ?_).trans hd) hS.2.2 hd hl hs hS.2.1
  intro i hii
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hii ⊢
  exact hs i hii

end SparseSemantics



private def railStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def railGate (g : Gate) (r : ℕ → ℕ × ℕ) (z o : ℕ) : Gate × Gate :=
  let p := g.inputs.map (fun i => (r i).1)
  let q := g.inputs.map (fun i => (r i).2)
  match g.op with
  | .and => (⟨.and, p⟩, ⟨.or, q⟩)
  | .or => (⟨.or, p⟩, ⟨.and, q⟩)
  | .not => (⟨.or, [q.headD o]⟩, ⟨.or, [p.headD z]⟩)
  | _ => (⟨.or, []⟩, ⟨.and, []⟩)

private def railExtend (r : ℕ → ℕ × ℕ) (k b : ℕ) (i : ℕ) : ℕ × ℕ :=
  if i = k then (b, b + 1) else r i

private def railCompile (gs : List Gate) (k b z o : ℕ) (r : ℕ → ℕ × ℕ) (out : ℕ) :
    List Gate × ℕ × ℕ :=
  match gs with
  | [] => ([], r out)
  | g :: gs =>
    let pair := railGate g r z o
    let rest := railCompile gs (k + 1) (b + 2) z o (railExtend r k b) out
    (pair.1 :: pair.2 :: rest.1, rest.2)

private def railInitial {n : ℕ} (rails : Fin n → ℕ × ℕ) (z o : ℕ) (i : ℕ) : ℕ × ℕ :=
  if hi : i < n then rails ⟨i, hi⟩ else (z, o)

/-- Compile every source gate to two monotone gates. Missing source wires use the false rail. -/
def simulate (base : ℕ) (C : Circuit) {n : ℕ} (rails : Fin n → ℕ × ℕ) (z o : ℕ) :
    List Gate × ℕ × ℕ :=
  railCompile C.gates n base z o (railInitial rails z o) C.output

private theorem railCompile_length (gs : List Gate) (k b z o : ℕ)
    (r : ℕ → ℕ × ℕ) (out : ℕ) :
    (railCompile gs k b z o r out).1.length = 2 * gs.length := by
  induction gs generalizing k b r with
  | nil => rfl
  | cons g gs ih => simp [railCompile, ih]; omega

theorem simulate_length (base : ℕ) (C : Circuit) {n : ℕ}
    (rails : Fin n → ℕ × ℕ) (z o : ℕ) :
    (simulate base C rails z o).1.length = 2 * C.size :=
  railCompile_length _ _ _ _ _ _ _

private theorem railCompile_bounds (gs : List Gate) (k b z o : ℕ)
    (r : ℕ → ℕ × ℕ) (out : ℕ) (hr : ∀ i, (r i).1 < b ∧ (r i).2 < b) :
    (railCompile gs k b z o r out).2.1 < b + 2 * gs.length ∧
    (railCompile gs k b z o r out).2.2 < b + 2 * gs.length := by
  induction gs generalizing k b r with
  | nil => simpa [railCompile] using hr out
  | cons g gs ih =>
    have he (i : ℕ) : (railExtend r k b i).1 < b + 2 ∧ (railExtend r k b i).2 < b + 2 := by
      by_cases hi : i = k
      · simp [railExtend, hi]
      · have hh := hr i
        simp only [railExtend, ite_eq_right hi]
        omega
    have hb := ih (k + 1) (b + 2) (railExtend r k b) he
    simpa only [railCompile, List.length_cons, show b + 2 * (gs.length + 1) =
      b + 2 + 2 * gs.length by omega] using hb

/-- Output wire references are valid regardless of the values on the initial rails. -/
theorem simulate_bounds (base : ℕ) (C : Circuit) {n : ℕ}
    (rails : Fin n → ℕ × ℕ) (z o : ℕ) (hz : z < base) (ho : o < base)
    (hr : ∀ i, (rails i).1 < base ∧ (rails i).2 < base) :
    let (pg, p, q) := simulate base C rails z o
    p < base + pg.length ∧ q < base + pg.length := by
  have hi (i : ℕ) : (railInitial rails z o i).1 < base ∧ (railInitial rails z o i).2 < base := by
    by_cases h : i < n
    · simpa [railInitial, h] using hr ⟨i, h⟩
    · simpa [railInitial, h] using And.intro hz ho
  change (simulate base C rails z o).2.1 < base + (simulate base C rails z o).1.length ∧
    (simulate base C rails z o).2.2 < base + (simulate base C rails z o).1.length
  rw [simulate_length]
  exact railCompile_bounds C.gates n base z o _ C.output hi

private def railMono (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

private theorem railGate_mono (g : Gate) (r : ℕ → ℕ × ℕ) (z o : ℕ)
    (hlen : g.inputs.length ≤ 2) :
    railMono (railGate g r z o).1 ∧ railMono (railGate g r z o).2 := by
  cases g with
  | mk op ins => cases op <;> simp_all [railGate, railMono]

private theorem railCompile_mono (gs : List Gate) (k b z o : ℕ)
    (r : ℕ → ℕ × ℕ) (out : ℕ)
    (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ g ∈ (railCompile gs k b z o r out).1, railMono g := by
  induction gs generalizing k b r with
  | nil => simp [railCompile]
  | cons g gs ih =>
    have hp := railGate_mono g r z o (hlen g (by simp))
    intro a ha
    simp only [railCompile, List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · exact hp.1
    · exact hp.2
    · exact ih _ _ _ (fun i hi => hlen i (by simp [hi])) a ha

theorem simulate_mono (base : ℕ) (C : Circuit) {n : ℕ}
    (rails : Fin n → ℕ × ℕ) (z o : ℕ) (hf : FanInTwo C) :
    Monotone2 ⟨(simulate base C rails z o).1, (simulate base C rails z o).2.1⟩ :=
  railCompile_mono _ _ _ _ _ _ _ (fun g hg => (hf g hg).2)

private theorem rail_get_append {α : Type*} (w t : List α) (i : ℕ) (d : α)
    (hi : i < w.length) : (w ++ t).getD i d = w.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

private theorem rail_get_new {α : Type*} (w t : List α) (i : ℕ) (d : α) :
    (w ++ t).getD (w.length + i) d = t.getD i d := by
  simp [List.getD, List.getElem?_append_right (Nat.le_add_right _ _)]

private theorem rail_get_missing {α : Type*} (w : List α) (i : ℕ) (d : α)
    (hi : w.length ≤ i) : w.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none hi]

private def RailRep (v w : List Bool) (r : ℕ → ℕ × ℕ) : Prop :=
  ∀ i, (r i).1 < w.length ∧ (r i).2 < w.length ∧
    w.getD (r i).1 false = v.getD i false ∧
    w.getD (r i).2 false = !v.getD i false

private theorem rail_map_pos {v w : List Bool} {r : ℕ → ℕ × ℕ}
    (hr : RailRep v w r) (ins : List ℕ) :
    (ins.map (fun i => (r i).1)).map (fun i => w.getD i false) =
      ins.map (fun i => v.getD i false) := by
  simp only [List.map_map, Function.comp_def]
  exact List.map_congr_left (fun i _ => (hr i).2.2.1)

private theorem rail_map_neg {v w : List Bool} {r : ℕ → ℕ × ℕ}
    (hr : RailRep v w r) (ins : List ℕ) :
    (ins.map (fun i => (r i).2)).map (fun i => w.getD i false) =
      (ins.map (fun i => v.getD i false)).map (! ·) := by
  simp only [List.map_map, Function.comp_def]
  exact List.map_congr_left (fun i _ => (hr i).2.2.2)

private theorem rail_demorgan (xs : List Bool) :
    (xs.map (! ·)).any id = !xs.all id ∧ (xs.map (! ·)).all id = !xs.any id := by
  induction xs with
  | nil => decide
  | cons a xs ih => cases a <;> simp_all

private theorem railGate_eval {v w : List Bool} {r : ℕ → ℕ × ℕ} {z o : ℕ}
    (hr : RailRep v w r) (hz : w.getD z false = false) (ho : w.getD o false = true)
    (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    let (p, q) := railGate g r z o
    let a := g.op.eval (g.inputs.map fun i => v.getD i false)
    p.op.eval (p.inputs.map fun i => w.getD i false) = a ∧
      q.op.eval (q.inputs.map fun i => w.getD i false) = !a := by
  obtain ⟨op, ins⟩ := g
  cases op with
  | and =>
    simp only [railGate, GateOp.eval, rail_map_pos hr, rail_map_neg hr]
    exact ⟨True.intro, (rail_demorgan (ins.map fun i => v.getD i false)).1⟩
  | or =>
    simp only [railGate, GateOp.eval, rail_map_pos hr, rail_map_neg hr]
    exact ⟨True.intro, (rail_demorgan (ins.map fun i => v.getD i false)).2⟩
  | not =>
    cases ins with
    | nil => simpa [railGate, GateOp.eval] using And.intro ho hz
    | cons i is =>
      simpa [railGate, GateOp.eval] using And.intro (hr i).2.2.2 (hr i).2.2.1
  | mod m => simp at hop
  | maj => simp at hop

private theorem railGate_refs {v w : List Bool} {r : ℕ → ℕ × ℕ} {z o : ℕ}
    (hr : RailRep v w r) (hz : z < w.length) (g : Gate) :
    ∀ i ∈ (railGate g r z o).2.inputs, i < w.length := by
  obtain ⟨op, ins⟩ := g
  cases op with
  | and =>
    simpa [railGate] using fun i (_ : i ∈ ins) => (hr i).2.1
  | or =>
    simpa [railGate] using fun i (_ : i ∈ ins) => (hr i).2.1
  | not => cases ins <;> simp [railGate, hz, (hr _).1]
  | mod m => simp [railGate]
  | maj => simp [railGate]

private theorem railStep_pair {v w : List Bool} {r : ℕ → ℕ × ℕ} {z o : ℕ}
    (hr : RailRep v w r) (hz : z < w.length)
    (hzv : w.getD z false = false) (hov : w.getD o false = true)
    (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    let a := g.op.eval (g.inputs.map fun i => v.getD i false)
    let (p, q) := railGate g r z o
    railStep (railStep w p) q = w ++ [a, !a] := by
  rcases h : railGate g r z o with ⟨p, q⟩
  have he := railGate_eval hr hzv hov g hop
  rw [h] at he
  have href := railGate_refs (o := o) hr hz g
  rw [h] at href
  simp only [railStep, List.append_assoc, he.1]
  have hm : q.inputs.map (fun i => (w ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]).getD i false) =
      q.inputs.map (fun i => w.getD i false) :=
    List.map_congr_left (fun i hi => rail_get_append _ _ _ _ (href i hi))
  rw [hm, he.2]
  rfl

private theorem railRep_extend {v w : List Bool} {r : ℕ → ℕ × ℕ}
    (hr : RailRep v w r) (a : Bool) :
    RailRep (v ++ [a]) (w ++ [a, !a]) (railExtend r v.length w.length) := by
  intro i
  by_cases hi : i = v.length
  · subst i
    simp [railExtend, List.getD]
  · have hb := hr i
    have hs : (v ++ [a]).getD i false = v.getD i false := by
      by_cases hh : i < v.length
      · exact rail_get_append _ _ _ _ hh
      · rw [rail_get_missing, rail_get_missing v]
        · omega
        · simp; omega
    simp only [railExtend, ite_eq_right hi, List.length_append, List.length_cons, List.length_nil,
      rail_get_append w _ _ _ hb.1, rail_get_append w _ _ _ hb.2.1, hs, hb.2.2, and_true]
    omega

private theorem railCompile_correct (gs : List Gate) (v w : List Bool) (k b z o : ℕ)
    (r : ℕ → ℕ × ℕ) (out : ℕ) (hk : v.length = k) (hb : w.length = b)
    (hr : RailRep v w r) (hz : z < b) (ho : o < b)
    (hzv : w.getD z false = false) (hov : w.getD o false = true)
    (hf : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    let (pg, p, q) := railCompile gs k b z o r out
    let a := (gs.foldl railStep v).getD out false
    let w' := pg.foldl railStep w
    p < w'.length ∧ q < w'.length ∧ w'.getD p false = a ∧ w'.getD q false = !a := by
  induction gs generalizing v w k b r with
  | nil => exact hr out
  | cons g gs ih =>
    subst k
    subst b
    let a := g.op.eval (g.inputs.map fun i => v.getD i false)
    have hpair := railStep_pair hr hz hzv hov g (hf g (by simp))
    change railStep (railStep w (railGate g r z o).1) (railGate g r z o).2 =
      w ++ [a, !a] at hpair
    simp only [railCompile, List.foldl_cons]
    rw [hpair]
    exact ih (v ++ [a]) (w ++ [a, !a]) _ _ _ (by simp) (by simp)
      (railRep_extend hr a) (by omega) (by omega)
      (by rwa [rail_get_append _ _ _ _ hz]) (by rwa [rail_get_append _ _ _ _ ho])
      (fun gate h => hf gate (by simp [h]))

/-- Both outputs are in bounds and reproduce the source value and its complement. -/
theorem simulate_correct (C : Circuit) {n : ℕ} (rails : Fin n → ℕ × ℕ)
    (x : Fin n → Bool) (w : List Bool) (z o : ℕ) (hf : FanInTwo C)
    (hz : z < w.length) (ho : o < w.length)
    (hzv : w.getD z false = false) (hov : w.getD o false = true)
    (hr : ∀ i, (rails i).1 < w.length ∧ (rails i).2 < w.length ∧
      w.getD (rails i).1 false = x i ∧ w.getD (rails i).2 false = !x i) :
    let (pg, p, q) := simulate w.length C rails z o
    let w' := (Circuit.mk pg p).wires w
    p < w'.length ∧ q < w'.length ∧
      w'.getD p false = C.eval (List.ofFn x) ∧ w'.getD q false = !C.eval (List.ofFn x) := by
  apply railCompile_correct C.gates (List.ofFn x) w n w.length z o _ C.output (by simp) rfl
    ?_ hz ho hzv hov (fun g hg => (hf g hg).1)
  intro i
  by_cases hi : i < n
  · have hi' : i < (List.ofFn x).length := by simpa using hi
    simpa [railInitial, hi, List.getD, List.getElem?_eq_getElem hi'] using hr ⟨i, hi⟩
  · have hh : (List.ofFn x).length ≤ i := by simp; omega
    simp only [railInitial, dite_eq_right hi, rail_get_missing _ _ _ hh, Bool.not_false]
    exact ⟨hz, ho, hzv, hov⟩



lemma build_simple_or {n} {P : inp n → Prop} (T : Fin n → Prop) [DecidablePred T]
    (a : List Gate) (z o : ℕ) (hc : consts a P z o) :
    build a n P (fun x => (inds n).any fun i => if T i then x i else false) := by
  have H (b : List Gate) (i : Fin n) (_ : i ∈ inds n) (hb : consts b P z o) :
      build b 0 P (fun x => if T i then x i else false) := by
    by_cases e : T i
    · simpa [e] using build_wire (input_wire b P i)
    · simpa [e] using build_wire hb.1
  simpa [inds_len] using build_any (inds n) _ 0 z o H a hc

lemma build_occupied {n m} {P : inp n → Prop} (h : Fin n → Fin m) (S : Finset (Fin m))
    (a : List Gate) (z o : ℕ) (hc : consts a P z o) : build a (m*(n+1)) P (occupied h S) := by
  apply build_le (build_all S.toList (hasColor h) n z o (fun b j _ hb =>
    build_simple_or (fun i => h i = j) b z o hb) a hc)
  apply Nat.mul_le_mul_right
  simpa using S.card_le_univ

lemma build_collision {n m} {P : inp n → Prop} (h : Fin n → Fin m)
    (a : List Gate) (z o : ℕ) (hc : consts a P z o) : build a (2*n^2) P (collision h) := by
  have H (b : List Gate) (p : Fin n × Fin n) (_ : p ∈ pairs n) (hb : consts b P z o) :
      build b 1 P (hit h p) := by
    by_cases e : p.1 ≠ p.2 ∧ h p.1 = h p.2
    · simpa only [show hit h p = (fun x => x p.1 && x p.2) by funext x; simp [hit,e]] using
        build_and (input_wire b P p.1) (input_wire b P p.2)
    · simpa only [show hit h p = (fun _ => false) by funext x; simp [hit,e]] using
        build_le (build_wire hb.1) (Nat.zero_le 1)
  change build a (2*n^2) P (fun x => (pairs n).any fun p => hit h p x)
  simpa [pairs_len, Nat.mul_comm] using build_any (pairs n) (hit h) 1 z o H a hc

lemma compile_rails {n} {P : inp n → Prop} (a : List Gate) (z o : ℕ) (hc : consts a P z o)
    (C : Circuit) (hC : FanInTwo C) (rails : Fin n → ℕ × ℕ) (y : inp n → inp n)
    (hp : ∀ i, wire a P (rails i).1 (fun x => y x i))
    (hn : ∀ i, wire a P (rails i).2 (fun x => Bool.not (y x i))) :
    build a (2*C.size) P (fun x => C.eval (List.ofFn (y x))) := by
  let R := simulate (n+a.length) C rails z o
  refine ⟨R.1,R.2.1,simulate_mono _ C rails z o hC,(simulate_length _ C rails z o).le,?_,?_⟩
  · have hb := simulate_bounds (n+a.length) C rails z o hc.1.1 hc.2.1
        (fun i => ⟨(hp i).1,(hn i).1⟩)
    simpa [simulate,R,List.length_append,Nat.add_assoc] using hb.1
  · intro x hx
    let w := run a (List.ofFn x)
    have hw : w.length = n+a.length := by simp [w,run_len]
    have e := simulate_correct C rails (y x) w z o hC (by simpa [hw] using hc.1.1)
      (by simpa [hw] using hc.2.1) (hc.1.2 x hx) (hc.2.2 x hx)
      (fun i => ⟨by simpa [hw] using (hp i).1, by simpa [hw] using (hn i).1,
        (hp i).2 x hx, (hn i).2 x hx⟩)
    dsimp only at e
    rw [hw] at e
    rw [readW, run_app]
    exact (show (run R.1 w).getD R.2.1 false = _ from e.2.2.1)

lemma build_guarded_and {n} {a : List Gate} {P : inp n → Prop} {i j : ℕ} {f g : inp n → Bool}
    (hi : wire a P i f) (hj : wire a (fun x => P x ∧ f x = true) j g) :
    build a 1 P (fun x => f x && g x) := by
  apply build_congr (build_and hi (wire_actual hj.1))
  intro x hx
  cases he : f x
  · simp
  · simp [hj.2 x ⟨hx,he⟩]

lemma build_guarded_or {n} {a : List Gate} {P : inp n → Prop} {i j : ℕ} {f g : inp n → Bool}
    (hi : wire a P i f) (hj : wire a (fun x => P x ∧ f x = false) j g) :
    build a 1 P (fun x => f x || g x) := by
  apply build_congr (build_or hi (wire_actual hj.1))
  intro x hx
  cases he : f x
  · simp [hj.2 x ⟨hx,he⟩]
  · simp

lemma build_branch {n m g c} (f live : inp n → Bool) (h : Fin n → Fin m)
    (hf : HasCircuitSize n f g) (hl : HasCircuitSize n live c)
    (S : Finset (Fin m)) (a : List Gate) (z o : ℕ) (hc : consts a (inj h) z o) :
    build a (m*(n+1)+n^2+2*(g+c)+2) (inj h) (branch f live h S) := by
  classical
  obtain ⟨F,hF,hFs,hFe⟩ := hf
  obtain ⟨L,hL,hLs,hLe⟩ := hl
  obtain ⟨b,i,hb,hbl,hi⟩ := build_occupied h S a z o hc
  have H (a' : List Gate) (j : Fin n) (_ : j ∈ inds n) (ha' : consts a' (inj h) z o) :
      build a' n (inj h) (negative h j) := build_simple_or (fun k => k ≠ j ∧ h k = h j) a' z o ha'
  obtain ⟨d, neg, hd, hdl, hneg⟩ := build_collect (inds n) (negative h) n z o H (a++b) (consts_app hc)
  let base := (a++b)++d
  let Q := fun x => inj h x ∧ occupied h S x = true
  have hb0 : consts base Q z o := by
    have hh := consts_app (b := d) (consts_app (b := b) hc)
    exact ⟨wire_weak hh.1 (fun _ hx => hx.1), wire_weak hh.2 (fun _ hx => hx.1)⟩
  let rails (j : Fin n) : ℕ × ℕ := if h j ∈ S then (j.val, neg j) else (z,o)
  have hp (j : Fin n) : wire base Q (rails j).1 (fun x => restrict h S x j) := by
    by_cases e : h j ∈ S
    · simpa [rails,restrict,e] using input_wire base Q j
    · simpa [rails,restrict,e] using hb0.1
  have hn (j : Fin n) : wire base Q (rails j).2 (fun x => Bool.not (restrict h S x j)) := by
    by_cases e : h j ∈ S
    · have hw := wire_weak (hneg j (by simp [inds])) (Q := Q) (fun _ hx => hx.1)
      simpa [rails,e,base] using wire_congr hw (fun x hx => neg_eq h S x j e hx.1 hx.2)
    · simpa [rails,restrict,e] using hb0.2
  obtain ⟨u,ri,hu,hul,hri⟩ := build_congr (compile_rails base z o hb0 F hF rails _ hp hn)
    (g := fun x => f (restrict h S x)) (fun x _ => hFe _)
  obtain ⟨v,si,hv,hvl,hsi⟩ := build_congr
    (compile_rails (base++u) z o (consts_app hb0) L hL rails _
      (fun j => wire_app (hp j)) (fun j => wire_app (hn j)))
    (g := fun x => live (restrict h S x)) (fun x _ => hLe _)
  obtain ⟨q, qi, hq,hql,hqi⟩ := build_and (wire_app hri) hsi
  have hocc := wire_app (b := q) (wire_app (b := v) (wire_app (b := u) (wire_app (b := d) hi)))
  obtain ⟨r, j, hr, hrl, hj⟩ := build_guarded_and hocc hqi
  refine ⟨b++d++u++v++q++r,j,?_,?_,?_⟩
  · simp only [good_app]; exact ⟨⟨⟨⟨⟨hb,hd⟩,hu⟩,hv⟩,hq⟩,hr⟩
  · simp only [List.length_append] at *
    rw [inds_len] at hdl
    have h1 : u.length ≤ 2*g := hul.trans (Nat.mul_le_mul_left 2 hFs)
    have h2 : v.length ≤ 2*c := hvl.trans (Nat.mul_le_mul_left 2 hLs)
    rw [pow_two, Nat.mul_add] at *
    omega
  · change wire _ _ _ (fun x => occupied h S x && (f (restrict h S x) && live (restrict h S x)))
    simpa [base, List.append_assoc] using hj

lemma build_block {n m g c} (f live : inp n → Bool) (h : Fin n → Fin m)
    (hf : HasCircuitSize n f g) (hl : HasCircuitSize n live c)
    (a : List Gate) (z o : ℕ) (hc : consts (n := n) a (fun _ => True) z o) :
    build a (2*n^2+2^m*(m*(n+1)+n^2+2*(g+c)+3)+1) (fun _ => True) (block f live h) := by
  obtain ⟨b,i,hb,hbl,hi⟩ := build_collision h a z o hc
  have hh := consts_app (b := b) hc
  have hh' : consts (a++b) (inj h) z o :=
    ⟨wire_weak hh.1 (by simp),wire_weak hh.2 (by simp)⟩
  obtain ⟨d,j,hd,hdl,hj⟩ := build_any (subsets m) (branch f live h)
    (m*(n+1)+n^2+2*(g+c)+2) z o (fun a' s _ hs => build_branch f live h hf hl s a' z o hs)
    (a++b) hh'
  have hj' := wire_weak hj (P := inj h) (Q := fun x => True ∧ collision h x = false)
    (fun x hx => (collision_false h x).1 hx.2)
  obtain ⟨e,r,he,hel,hr⟩ := build_guarded_or (wire_app hi) hj'
  refine ⟨b++d++e,r,?_,?_,?_⟩
  · simp only [good_app]; exact ⟨⟨hb,hd⟩,he⟩
  · simp only [List.length_append]
    rw [subsets_len] at hdl
    exact Nat.add_le_add (Nat.add_le_add hbl hdl) hel
  · change wire _ _ _ (fun x => collision h x || (subsets m).any fun i => branch f live h i x)
    simpa [List.append_assoc] using hr



private noncomputable def hashHits {α : Type*} (U : Finset α) (p : α → Prop) : ℕ := by
  classical
  exact (U.filter p).card

private theorem hashHits_sum {α : Type*} (U : Finset α) (p : α → Prop) :
    hashHits U p = (by classical exact ∑ a ∈ U, if p a then 1 else 0) := by
  classical
  exact (Finset.sum_boole (R := ℕ) p U).symm

private noncomputable def hashResidual {α β : Type*} (good : α → β → Prop)
    (U : Finset α) (hs : List β) : Finset α := by
  classical
  exact U.filter (fun s => ∀ h ∈ hs, ¬ good s h)

private theorem hashResidual_append {α β : Type*} (good : α → β → Prop)
    (U : Finset α) (hs gs : List β) :
    hashResidual good U (hs ++ gs) = hashResidual good (hashResidual good U hs) gs := by
  classical
  ext s
  simp only [hashResidual, Finset.mem_filter, List.mem_append, or_imp, forall_and]
  tauto

private theorem hashResidual_card_le {α β : Type*} (good : α → β → Prop)
    (U : Finset α) (hs : List β) : (hashResidual good U hs).card ≤ U.card := by
  classical
  unfold hashResidual
  exact Finset.card_le_card (Finset.filter_subset _ _)

-- Double count the successful pairs to obtain a choice good for at least a 1/k fraction.
private theorem hashGreedy {α β : Type*} [Fintype β] [Nonempty β]
    (good : α → β → Prop) (k : ℕ)
    (hd : ∀ s, Fintype.card β ≤ k * hashHits Finset.univ (good s)) (U : Finset α) :
    ∃ h : β, U.card ≤ k * hashHits U (fun s => good s h) := by
  classical
  have hsum : (∑ _h : β, U.card) ≤ ∑ h : β, k * hashHits U (fun s => good s h) := by
    calc
      _ = ∑ _s ∈ U, Fintype.card β := by simp [Nat.mul_comm]
      _ ≤ ∑ s ∈ U, k * hashHits Finset.univ (good s) := Finset.sum_le_sum fun s _ => hd s
      _ = _ := by
        simp only [hashHits_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
  obtain ⟨h, _, hh⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨h, hh⟩

-- After q choices, (k + q) times the number left is at most k times the initial number.
private theorem hashGreedySteps {α β : Type*} [Fintype β] [Nonempty β]
    (good : α → β → Prop) (k : ℕ)
    (hd : ∀ s, Fintype.card β ≤ k * hashHits Finset.univ (good s))
    (q : ℕ) (U : Finset α) :
    ∃ hs : List β, hs.length = q ∧ (k + q) * (hashResidual good U hs).card ≤ k * U.card := by
  classical
  induction q generalizing U with
  | zero => exact ⟨[], by simp, by simp [hashResidual]⟩
  | succ q ih =>
    obtain ⟨h, hh⟩ := hashGreedy good k hd U
    let V := hashResidual good U [h]
    have hv : V = U.filter (fun s => ¬ good s h) := by
      ext s
      simp [V, hashResidual]
    have hpart : hashHits U (fun s => good s h) + V.card = U.card := by
      rw [hv]
      exact Finset.card_filter_add_card_filter_not _
    have hV : (k + 1) * V.card ≤ k * U.card := by
      calc
        _ = k * V.card + V.card := by ring
        _ ≤ k * V.card + k * hashHits U (fun s => good s h) :=
          Nat.add_le_add_left ((hashResidual_card_le good U [h]).trans hh) _
        _ = k * U.card := by rw [← Nat.mul_add, Nat.add_comm V.card, hpart]
    obtain ⟨gs, hg, hr⟩ := ih V
    let W := hashResidual good V gs
    refine ⟨h :: gs, by simp [hg], ?_⟩
    change (k + (q + 1)) * (hashResidual good U ([h] ++ gs)).card ≤ _
    rw [hashResidual_append]
    change (k + (q + 1)) * W.card ≤ _
    calc
      _ = (k + q) * W.card + W.card := by ring
      _ ≤ k * V.card + V.card := Nat.add_le_add hr (hashResidual_card_le good V gs)
      _ = (k + 1) * V.card := by ring
      _ ≤ _ := hV

private theorem hashGreedyBlocks {α β : Type*} [Fintype β] [Nonempty β]
    (good : α → β → Prop) {k : ℕ} (hk : 0 < k)
    (hd : ∀ s, Fintype.card β ≤ k * hashHits Finset.univ (good s))
    (b : ℕ) (U : Finset α) :
    ∃ hs : List β, hs.length = k * b ∧ 2 ^ b * (hashResidual good U hs).card ≤ U.card := by
  induction b generalizing U with
  | zero => exact ⟨[], by simp, by classical simp [hashResidual]⟩
  | succ b ih =>
    obtain ⟨ls, hls, hrem⟩ := hashGreedySteps good k hd k U
    let V := hashResidual good U ls
    have hhalf : 2 * V.card ≤ U.card := by
      apply Nat.le_of_mul_le_mul_left _ hk
      calc
        k * (2 * V.card) = (k + k) * V.card := by ring
        _ ≤ k * U.card := hrem
    obtain ⟨rs, hrs, hrem'⟩ := ih V
    refine ⟨ls ++ rs, by rw [List.length_append, hls, hrs]; ring, ?_⟩
    rw [hashResidual_append, pow_succ']
    calc
      _ = 2 * (2 ^ b * (hashResidual good V rs).card) := by simp [V, Nat.mul_assoc]
      _ ≤ 2 * V.card := Nat.mul_le_mul_left _ hrem'
      _ ≤ _ := hhalf

private theorem hashPowerFactorial (d : ℕ) : d ^ d ≤ 3 ^ d * d.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (d : ℝ)) (by positivity) d
  have he : Real.exp (d : ℝ) = Real.exp 1 ^ d := by rw [← Real.exp_nat_mul, mul_one]
  rw [he] at h
  have h₃ : Real.exp 1 ^ d ≤ (3 : ℝ) ^ d := by
    gcongr
    exact Real.exp_one_lt_three.le
  have h' := (div_le_iff₀ (show (0 : ℝ) < d.factorial by positivity)).mp (h.trans h₃)
  exact_mod_cast h'

-- A permutation assigns distinct colors on s; the complement has free choices.
private theorem hashDensity (n d : ℕ) (s : Finset (Fin n)) (hs : s.card = d) :
    Fintype.card (Fin n → Fin d) ≤
      3 ^ d * hashHits Finset.univ (fun h : Fin n → Fin d => Set.InjOn h (↑s : Set (Fin n))) := by
  classical
  let G := @Finset.filter (Fin n → Fin d) (fun h => Set.InjOn h (↑s : Set (Fin n)))
    (fun _ => Classical.propDecidable _) Finset.univ
  let E := Equiv.Perm (Fin d) × (↥(sᶜ : Finset (Fin n)) → Fin d)
  let e := s.equivFinOfCardEq hs
  let fn (p : E) (i : Fin n) : Fin d :=
    if hi : i ∈ s then p.1 (e ⟨i, hi⟩) else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
  have hgood (p : E) : Set.InjOn (fn p) (↑s : Set (Fin n)) := by
    intro i hi j hj hij
    change i ∈ s at hi
    change j ∈ s at hj
    simp only [fn, dite_eq_left hi, dite_eq_left hj] at hij
    exact congrArg Subtype.val (e.injective (p.1.injective hij))
  let enc (p : E) : ↥G := ⟨fn p, by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hgood p⟩
  have henc : Function.Injective enc := by
    intro p q hpq
    have hf : fn p = fn q := congrArg Subtype.val hpq
    refine Prod.ext ?_ ?_
    · apply Equiv.ext
      intro a
      let i := e.symm a
      have hi : i.val ∈ s := i.property
      have hei : e i = a := e.apply_symm_apply a
      simpa [fn, hi, hei] using congrFun hf i.val
    · funext i
      have hi : i.val ∉ s := Finset.mem_compl.mp i.property
      simpa [fn, hi] using congrFun hf i.val
  have hc : d.factorial * d ^ (n - d) ≤ G.card := by
    simpa [E, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Finset.card_compl, hs] using
      Fintype.card_le_of_injective enc henc
  have hdn : d ≤ n := hs ▸ card_finset_fin_le s
  change Fintype.card (Fin n → Fin d) ≤ 3 ^ d * G.card
  calc
    _ = d ^ n := by simp
    _ = d ^ d * d ^ (n - d) := by rw [← pow_add]; congr 1; omega
    _ ≤ (3 ^ d * d.factorial) * d ^ (n - d) := Nat.mul_le_mul_right _ (hashPowerFactorial d)
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hc

theorem hashFamily (n D : ℕ) : ∃ hs : List (Fin n → Fin (max 1 D)),
    hs.length ≤ 3 ^ D * (n + 1) ∧
    ∀ s : Finset (Fin n), s.card ≤ D → ∃ h ∈ hs, Set.InjOn h (↑s : Set (Fin n)) := by
  classical
  by_cases hp : 0 < D
  · rw [max_eq_right (show 1 ≤ D by omega)]
    by_cases hDn : D ≤ n
    · let K := {s : Finset (Fin n) // s.card = D}
      let good (s : K) (h : Fin n → Fin D) := Set.InjOn h (↑s.val : Set (Fin n))
      let _ : Nonempty (Fin n → Fin D) := ⟨fun _ => ⟨0, hp⟩⟩
      have hcard : (Finset.univ : Finset K).card ≤ 2 ^ n := by
        simpa [Fintype.card_finset] using
          Fintype.card_le_of_injective (fun s : K => s.val) Subtype.val_injective
      have hd (s : K) : Fintype.card (Fin n → Fin D) ≤ 3 ^ D * hashHits Finset.univ (good s) :=
        hashDensity n D s.val s.property
      obtain ⟨hs, hlen, hr⟩ := hashGreedyBlocks good (show 0 < 3 ^ D by positivity) hd
        (n + 1) Finset.univ
      have hz : hashResidual good Finset.univ hs = ∅ := by
        apply Finset.card_eq_zero.mp
        by_contra hn
        have hpos : 1 ≤ (hashResidual good Finset.univ hs).card := by omega
        have hb := (Nat.mul_le_mul_left (2 ^ (n + 1)) hpos).trans (hr.trans hcard)
        have hlt : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      refine ⟨hs, hlen.le, ?_⟩
      intro s hsd
      obtain ⟨t, hst, ht⟩ := s.exists_superset_card_eq hsd (by simpa using hDn)
      let T : K := ⟨t, ht⟩
      have hT : ∃ h ∈ hs, good T h := by
        by_contra! hn
        have hm : T ∈ hashResidual good Finset.univ hs := by
          simp only [hashResidual, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hn
        simp [hz] at hm
      obtain ⟨h, hh, hi⟩ := hT
      exact ⟨h, hh, hi.mono hst⟩
    · let h (i : Fin n) : Fin D := ⟨i.val, by have := i.isLt; omega⟩
      have hi : Function.Injective h := fun _ _ eq =>
        Fin.ext (congrArg (fun i : Fin D => i.val) eq)
      refine ⟨[h], ?_, fun _ _ => ⟨h, by simp, hi.injOn⟩⟩
      simp only [List.length_singleton]
      exact Nat.succ_le_of_lt (by positivity)
  · have hD : D = 0 := by omega
    subst D
    rw [max_eq_left (show 0 ≤ (1 : ℕ) by omega)]
    refine ⟨[fun _ => 0], by simp, ?_⟩
    intro s hs
    have hse : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    exact ⟨fun _ => 0, by simp, by simp⟩

end PEqualNP.Outside.L_lib_3433_aux


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
open PEqualNP.Outside.L_lib_3433_aux in
theorem PEqualNP.Outside.L_lib_3433 :
    ∀ (n D g c : ℕ) (f live : (Fin n → Bool) → Bool), D ≤ n →
      (∀ x y : Fin n → Bool, (Finset.univ.filter (fun i => x i = true)).card ≤ D → live x = true → (Finset.univ.filter (fun i => y i = true)).card ≤ D → live y = true →
        (∀ i, x i = true → y i = true) → f x = true → f y = true) →
      PEqualNP.MetaComplexity.HasCircuitSize n f g → PEqualNP.MetaComplexity.HasCircuitSize n live c →
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        C.size ≤ 3 ^ D * (n + 1) * (3 * n ^ 2 + 2 ^ (max 1 D) * ((max 1 D) * (n + 1) + n ^ 2 + 2 * (g + c + 2) + 2) + 2) ∧
        ∀ x : Fin n → Bool, (Finset.univ.filter (fun i => x i = true)).card ≤ D → live x = true → C.eval (List.ofFn x) = f x := by
  intro n D g c f live _ hm hf hl
  let m := max 1 D
  let M := 3 ^ D * (n+1)
  let A := 3*n^2 + 2^m*(m*(n+1)+n^2+2*(g+c+2)+2)+2
  let K := 2*n^2 + 2^m*(m*(n+1)+n^2+2*(g+c)+3)+1
  obtain ⟨hs,hsl,hh⟩ := hashFamily n D
  let P : inp n → Prop := fun _ => True
  obtain ⟨a,z,ha,hal,hz⟩ := build_const [] P false
  simp only [List.nil_append] at hz
  obtain ⟨b,o,hb,hbl,ho⟩ := build_const a P true
  have H (a' : List Gate) h (_ : h ∈ hs) (hc : consts a' P z o) :
      build a' K P (block f live h) := build_block f live h hf hl a' z o hc
  obtain ⟨d,r,hd,hdl,hr⟩ := build_all hs (block f live) K z o H (a++b) ⟨wire_app hz,ho⟩
  refine ⟨⟨(a++b)++d,r⟩,?_,?_,?_⟩
  · exact (good_app ..).2 ⟨(good_app ..).2 ⟨ha,hb⟩,hd⟩
  · have hM : 1 ≤ M := Nat.succ_le_of_lt (by dsimp [M]; positivity)
    have h2 : 1 ≤ 2^m := Nat.succ_le_of_lt (by positivity)
    have hKA : K+1+2 ≤ A := by
      dsimp only [K,A]
      let T := m*(n+1)+n^2+2*(g+c)+3
      have E : m*(n+1)+n^2+2*(g+c+2)+2 = T+3 := by dsimp [T]; omega
      change 2*n^2+2^m*T+1+1+2 ≤ _
      rw [E, Nat.mul_add (2^m) T 3]
      omega
    change (a++b++d).length ≤ M*A
    simp only [List.length_append]
    have hsl' : hs.length ≤ M := hsl
    calc
      _ ≤ 2 + M*(K+1) :=
        Nat.add_le_add (Nat.add_le_add hal hbl) (hdl.trans (Nat.mul_le_mul_right (K+1) hsl'))
      _ ≤ M*(K+1+2) := by
        rw [Nat.mul_add M (K+1) 2, Nat.add_comm 2 (M*(K+1))]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right 2 hM) _
      _ ≤ M*A := Nat.mul_le_mul_left M hKA
  · intro x hx hxl
    change readW ((a++b)++d) r x = f x
    rw [hr.2 x trivial]
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true]
    constructor
    · intro Hx
      obtain ⟨h,hhm,hhi⟩ := hh (support x) hx
      exact block_sound f live h x hm hx hxl hhi (Hx h hhm)
    · exact fun hxf h _ => block_positive f live h x hxl hxf

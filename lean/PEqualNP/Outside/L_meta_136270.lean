import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_136270

open PEqualNP.MetaComplexity renaming HasCircuitSize → Aa
open Bool renaming and_comm → Azz
open Bool renaming or_comm → Ac
open Bool renaming or_eq_false_iff → Ad
open Bool renaming or_false → Ae
open Bool renaming true_bne → Af
open Equiv renaming swap → Ag
open Equiv renaming swap_apply_right → Ah
open Equiv renaming swap_apply_self → Ai
open Fin renaming insertNth → Aj
open Fin renaming last → Ak
open Fin renaming snoc → Al
open Fin renaming val → Am
open Finset renaming card_insert_of_notMem → An
open Finset renaming card_singleton → Ao
open Finset renaming mem_insert → Ap
open Finset renaming mem_singleton → Aq
open Function renaming Bijective → Ar
open Function renaming Injective → As
open Function renaming bijective_id → At
open Function renaming comp_apply → Au
open Function renaming update → Av
open Function renaming update_comp_equiv → Aw
open Function renaming update_of_ne → Ax
open Function renaming update_self → Ay
open List renaming any_cons → Az
open List renaming any_nil → AA
open List renaming append_of_mem → AB
open List renaming contains_eq_mem → AC
open List renaming drop_eq_getElem_cons → AD
open List renaming finRange → AE
open List renaming foldl_append → AF
open List renaming getD_append → AG
open List renaming getD_eq_default → AH
open List renaming getD_eq_getElem → AI
open List renaming getElem?_append_left → AJ
open List renaming getElem?_append_right → AK
open List renaming getElem?_drop → AL
open List renaming getElem?_eq_getElem → AM
open List renaming getElem?_eq_none → AN
open List renaming getElem_drop → AO
open List renaming getElem_of_mem → AP
open List renaming length → AQ
open List renaming length_append → AR
open List renaming length_cons → AS
open List renaming length_nil → AT
open List renaming length_singleton → AU
open List renaming length_take → AV
open List renaming map_congr_left → AW
open List renaming map_cons → AX
open List renaming map_map → AY
open List renaming map_nil → AZ
open List renaming mem_append_left → Ba
open List renaming mem_append_right → Bb
open List renaming mem_cons_of_mem → Bc
open List renaming mem_cons_self → Bd
open List renaming mem_finRange → Be
open List renaming mem_of_mem_erase → Bf
open List renaming mem_singleton → Bg
open List renaming not_mem_nil → Bh
open List renaming ofFn → Bi
open List renaming perm_cons_erase → Bj
open List renaming perm_ext_iff_of_nodup → Bk
open List renaming range → Bl
open List renaming sum_cons → Bm
open List renaming take_append_drop → Bn
open List renaming take_of_length_le → Bo
open List renaming take_succ_eq_append_getElem → Bp
open Nat renaming add → Bq
open Nat renaming add_div_right → Br
open Nat renaming add_mul_div_right → Bs
open Nat renaming add_sub_cancel' → Bt
open Nat renaming beq → Bu
open Nat renaming beq_eq → Bv
open Nat renaming ble → Bw
open Nat renaming ble_eq → Bx
open Nat renaming div_add_mod → By
open Nat renaming div_div_eq_div_mul → Bz
open Nat renaming div_eq_of_lt → BA
open Nat renaming exists_eq_add_of_le' → BB
open Nat renaming find_min' → BC
open Nat renaming find_spec → BD
open Nat renaming land → BE
open Nat renaming lor → BF
open Nat renaming lt_pow_two_of_testBit → BG
open Nat renaming mod_lt → BH
open Nat renaming mul_comm → BI
open Nat renaming pow_add → BJ
open Nat renaming pow_le_pow_right → BK
open Nat renaming pow_succ → BL
open Nat renaming shiftRight → BM
open Nat renaming strong_induction_on → BN
open Nat renaming sub → BO
open Nat renaming sub_add_cancel → BP
open Nat renaming testBit_div_two_pow → BQ
open Nat renaming testBit_eq_decide_div_mod_eq → BR
open Nat renaming testBit_lt_two_pow → BS
open Nat renaming testBit_mod_two_pow → BT
open Nat renaming testBit_one_zero → BU
open Nat renaming testBit_shiftLeft → BV
open Nat renaming testBit_succ → BW
open Nat renaming testBit_two_pow → BX
open Nat renaming xor → BY
open Nat renaming zero_lt_succ → BZ
open Or renaming inl → Ca
open Or renaming inr → Cb
open Prod renaming fst → Cc
open Sum renaming inl → Cd
open Sum renaming inr → Ce

-- Deep-set elimination from lean/PEqualNP/Outside/L_meta_10424.lean at 02c2c86863f3c077e9d87eda90e5c4708ca2e1c1.
-- Cofactor certificates from lean/PEqualNP/Outside/L_meta_10428.lean at the same pin.
-- Namespaces are relocated, unused declarations are omitted, and the final restrictions are specialized.

open PEqualNP.MetaComplexity

-- The deep triangle restriction is adapted from L_meta_8437 and its credited sources.
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def Gn (gs : List Gate) (w : List Bool) : List Bool :=
 gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
theorem Go (gs gs' : List Gate) (w : List Bool) :
  Gn (gs ++ gs') w = Gn gs' (Gn gs w) := by
 simp [Gn, AF]
theorem Gq (gs : List Gate) : ∀ w : List Bool,
  ∃ t : List Bool, Gn gs w = w ++ t ∧ t.length = gs.length := by
 induction gs with
 | nil => intro w; exact ⟨[], by simp [Gn], rfl⟩
 | cons g gs ih =>
  intro w
  obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
  refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
  have : Gn (g :: gs) w
   = Gn gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
  rw [this, ht]; simp
theorem Ey (gs : List Gate) (w : List Bool) :
  (Gn gs w).length = w.length + gs.length := by
 obtain ⟨t, ht, hl⟩ := Gq gs w
 rw [ht]; simp [hl]
theorem Ef (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
  (Gn gs w).getD i false = w.getD i false := by
 obtain ⟨t, ht, _⟩ := Gq gs w
 rw [ht, AG _ _ _ _ h]
def Ok (g : Gate) : Prop :=
 g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
variable {n : ℕ}
theorem Ee {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
   (L ++ [S]).getD j d = L.getD j d := by
 by_cases hj : j < L.length
 · exact AG _ _ _ _ hj
 · rw [AH _ _ (by simp; omega), AH _ _ (by omega)]
theorem Ec {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
 simp
def DW (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
theorem EA (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
  i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
theorem EB (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
  i ∈ DW L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
 EA _ _ _
def FU (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
 gs.foldl (fun L g => L ++ [DW L g]) L
def Ej (n : ℕ) : List (Finset (Fin n)) := Bi fun i : Fin n => {i}
def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
 L.length = w.length ∧ w.length = w'.length ∧
  ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false
theorem CG (x y : Fin n → Bool) (gs : List Gate) :
  ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
    Agree x y (FU gs L) (Gn gs w) (Gn gs w') := by
 induction gs with
 | nil => intro L w w' h; exact h
 | cons g gs ih =>
  intro L w w' h
  obtain ⟨h1, h2, h3⟩ := h
  apply ih (L ++ [DW L g])
    (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
  refine ⟨by simp [h1], by simp [h2], ?_⟩
  intro j hj
  by_cases hjl : j = L.length
  · subst hjl
    rw [Ec] at hj
    rw [h1, Ec, h2, Ec]
    congr 1
    apply AW
    intro a ha
    exact h3 a (fun i hi => hj i ((EB L g i).2 ⟨a, ha, hi⟩))
  · rw [Ee _ _ _ _ hjl] at hj
    rw [Ee _ _ _ _ (by omega), Ee _ _ _ _ (by omega)]
    exact h3 j hj
theorem CF (x y : Fin n → Bool) :
   Agree x y (Ej n) (Bi x) (Bi y) := by
 refine ⟨by simp [Ej], by simp, ?_⟩
 intro j hj
 by_cases hjn : j < n
 · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [Ej, hjn])
   simp [hjn, hx]
 · rw [AH _ _ (by simp; omega), AH _ _ (by simp; omega)]
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def EC (g : Gate) : Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
 | _ => g
theorem ED (g : Gate) (F : ℕ → Bool) :
  (EC g).op.eval ((EC g).inputs.map F) = g.op.eval (g.inputs.map F) := by
 obtain ⟨op, inputs⟩ := g
 cases op <;> simp only [EC]
 cases inputs <;> simp [GateOp.eval]
def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)
theorem EE (g : Gate) (h : Ok g) : NOk (EC g) := by
 obtain ⟨op, inputs⟩ := g
 obtain ⟨hop, hlen⟩ := h
 rcases hop with h | h | h
 · have : op = GateOp.and := h
   subst this; exact ⟨⟨Ca rfl, hlen⟩, by simp [EC]⟩
 · have : op = GateOp.or := h
   subst this; exact ⟨⟨Cb (Ca rfl), hlen⟩, by simp [EC]⟩
 · have : op = GateOp.not := h
   subst this
   refine ⟨⟨Cb (Cb rfl), ?_⟩, fun _ => ?_⟩ <;> simp [EC] <;> omega
theorem Gp (gs : List Gate) : ∀ w : List Bool,
  Gn (gs.map EC) w = Gn gs w := by
 induction gs with
 | nil => intro w; rfl
 | cons g gs ih =>
  intro w
  have s1 : Gn ((g :: gs).map EC) w = Gn (gs.map EC)
   (w ++ [(EC g).op.eval ((EC g).inputs.map fun i => w.getD i false)]) := rfl
  have s2 : Gn (g :: gs) w
   = Gn gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
  rw [s1, s2, ED, ih]
inductive Stat : Type
 | const (c : Bool)
 | wire (j : ℕ)
def Stat.val (w : List Bool) : Stat → Bool
 | Stat.const c => c
 | Stat.wire j => w.getD j false
def Stat.Valid (m : ℕ) : Stat → Prop
 | Stat.const _ => True
 | Stat.wire j => j < m
def Fl (m : ℕ) : List Stat → Option Gate × Stat
 | [] => (none, Stat.const true)
 | Stat.const c :: _ => (none, Stat.const (!c))
 | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)
def Fk (m : ℕ) : List Stat → Option Gate × Stat
 | [] => (none, Stat.const true)
 | [Stat.const c] => (none, Stat.const c)
 | [Stat.wire j] => (none, Stat.wire j)
 | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
 | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
 | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
 | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
 | _ => (none, Stat.const false)
def Fm (m : ℕ) : List Stat → Option Gate × Stat
 | [] => (none, Stat.const false)
 | [Stat.const c] => (none, Stat.const c)
 | [Stat.wire j] => (none, Stat.wire j)
 | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
 | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
 | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
 | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
 | _ => (none, Stat.const false)
def Fo (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
 match op with
 | GateOp.and => Fk m ins
 | GateOp.or => Fm m ins
 | GateOp.not => Fl m ins
 | _ => (none, Stat.const false)
theorem Fs (op : GateOp) (m : ℕ) (ins : List Stat) :
   ∀ g ∈ (Fo op m ins).1, Ok g := by
 intro g hg
 cases op <;> simp only [Fo] at hg
 · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
    simp [Fk] at hg <;> (subst hg; simp [Ok])
 · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
    simp [Fm] at hg <;> (subst hg; simp [Ok])
 · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
    simp [Fl] at hg <;> (subst hg; simp [Ok])
 · simp at hg
 · simp at hg
theorem Fr (op : GateOp) (m : ℕ) (ins : List Stat)
   (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
   (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
   (Fo op m ins).1 = none := by
 obtain ⟨c, hc⟩ := hc
 rcases hop with rfl | rfl | rfl
 · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
    simp_all [Fo, Fk]
 · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
    simp_all [Fo, Fm]
 · have := hnot rfl
   rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [Fo, Fl]
theorem Ft (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
   (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
   (hv : ∀ s ∈ ins, s.Valid w.length) :
   ((Fo op w.length ins).2).Valid (w.length + (Fo op w.length ins).1.toList.length) ∧
   ((Fo op w.length ins).2).val (Gn (Fo op w.length ins).1.toList w)
     = op.eval (ins.map (Stat.val w)) := by
 rcases hop with rfl | rfl | rfl
 · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
   · simp [Fo, Fk, Stat.Valid, Stat.val, GateOp.eval]
   · cases a <;> simp_all [Fo, Fk, Stat.Valid, Stat.val, GateOp.eval, Gn]
   · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
      simp_all [Fo, Fk, Stat.Valid, Stat.val, GateOp.eval, Gn]
   · simp at hlen
 · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
   · simp [Fo, Fm, Stat.Valid, Stat.val, GateOp.eval]
   · cases a <;> simp_all [Fo, Fm, Stat.Valid, Stat.val, GateOp.eval, Gn]
   · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
      simp_all [Fo, Fm, Stat.Valid, Stat.val, GateOp.eval, Gn]
   · simp at hlen
 · rcases ins with _ | ⟨a, l⟩
   · simp [Fo, Fl, Stat.Valid, Stat.val, GateOp.eval]
   · cases a <;> simp_all [Fo, Fl, Stat.Valid, Stat.val, GateOp.eval, Gn]
def Dn (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
 (acc.1 ++ [(Fo g.op (n + acc.2.length)
   (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
  acc.2 ++ (Fo g.op (n + acc.2.length)
   (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)
def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
 gs.foldl (Dn n) acc
theorem Ed {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
  (L ++ [S]).getD k d = S := by
 subst h; simp
theorem Du (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
  k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
 induction gs with
 | nil => intro acc _; rfl
 | cons g gs ih =>
  intro acc hk
  have h3 : elim n (g :: gs) acc = elim n gs (Dn n acc g) := rfl
  rw [h3, ih (Dn n acc g) (by simp [Dn]; omega)]
  exact Ee _ _ _ _ (by omega)
theorem FX {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
 cases o <;> simp
theorem Dx (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
  (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
 induction gs with
 | nil => intro acc h; exact h
 | cons g gs ih =>
  intro acc h
  apply ih (Dn n acc g)
  intro g' hg'
  rcases List.mem_append.1 hg' with h1 | h1
  · exact h g' h1
  · exact Fs _ _ _ g' (by simpa using h1)
theorem Dv (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
  (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
 induction gs with
 | nil => intro acc; simp [elim]
 | cons g gs ih =>
  intro acc
  have h1 := ih (Dn n acc g)
  have h2 : (Dn n acc g).2.length ≤ acc.2.length + 1 := by
   simp only [Dn, AR]
   have := FX (Fo g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
   omega
  have h3 : elim n (g :: gs) acc = elim n gs (Dn n acc g) := rfl
  rw [h3, AS]; omega
theorem Dw (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
  (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
  (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
 induction gs with
 | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
 | cons g gs ih =>
  intro acc hok hk hc hex
  have h3 : elim n (g :: gs) acc = elim n gs (Dn n acc g) := rfl
  rw [h3, AS]
  by_cases hkg : k ∈ g.inputs
  · obtain ⟨c, hc⟩ := hc
    have hnok := hok g Bd
    have hnone : (Fo g.op (n + acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
     apply Fr
     · exact hnok.1.1
     · simpa using hnok.1.2
     · intro h; simpa using hnok.2 h
     · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
    have h2 : (Dn n acc g).2.length = acc.2.length := by
     show (acc.2 ++ (Fo g.op (n + acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
     rw [hnone]; simp
    have := Dv n gs (Dn n acc g)
    omega
  · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
     obtain ⟨g', hg', hk'⟩ := hex
     rcases List.mem_cons.1 hg' with rfl | h
     · exact absurd hk' hkg
     · exact ⟨g', h, hk'⟩
    have h1 := ih (Dn n acc g) (fun g' hg' => hok g' (Bc _ hg'))
     (by simp [Dn]; omega)
     (by
       obtain ⟨c, hc⟩ := hc
       refine ⟨c, ?_⟩
       simp only [Dn]
       rw [Ee _ _ _ _ (by omega)]; exact hc)
     hex'
    have h2 : (Dn n acc g).2.length ≤ acc.2.length + 1 := by
     simp only [Dn, AR]
     have := FX (Fo g.op (n + acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
     omega
    omega
theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
 | Stat.const _, _ => trivial
 | Stat.wire _, hj => lt_of_lt_of_le hj h
theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
  s.val (w ++ t) = s.val w
 | Stat.const _, _ => rfl
 | Stat.wire _, hj => AG _ _ _ _ hj
def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
 acc.1.length = w.length ∧ ∀ i : ℕ,
  (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
  (acc.1.getD i (Stat.const false)).val (Gn acc.2 y) = w.getD i false
theorem En (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
  ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
    Inv n y (Gn gs w) (elim n gs acc) := by
 induction gs with
 | nil => intro w acc _ h; exact h
 | cons g gs ih =>
  intro w acc hok h
  apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (Dn n acc g)
    (fun g' hg' => hok g' (Bc _ hg'))
  obtain ⟨hl, hi⟩ := h
  set w' := Gn acc.2 y with hw'
  have lw' : w'.length = n + acc.2.length := by rw [hw', Ey, hy]
  set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
  have hgok := hok g Bd
  have hs := Ft g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
    (by
     intro s hs
     obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
     rw [lw']; exact (hi a).1)
  rw [lw'] at hs
  set r := Fo g.op (n + acc.2.length) ins with hr
  have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
    rw [hins, AY]
    apply AW
    intro a _
    exact (hi a).2
  have hnew : Gn (acc.2 ++ r.1.toList) y = Gn r.1.toList w' := by
    rw [Go]
  obtain ⟨t, ht, htl⟩ := Gq r.1.toList w'
  refine ⟨by simp [Dn, hl], ?_⟩
  intro i
  show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
    ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (Gn (acc.2 ++ r.1.toList) y) = _
  rw [hnew, AR, ← Nat.add_assoc]
  by_cases hil : i = acc.1.length
  · subst hil
    rw [Ec, hl, Ec]
    exact ⟨hs.1, by rw [hs.2, hvals]⟩
  · rw [Ee _ _ _ _ hil, Ee _ _ _ _ (by omega)]
    refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
    rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
    exact (hi i).2
def Ei (n : ℕ) (b : Bool) : List Stat :=
 Bi (fun i : Fin n => Stat.wire i) ++ [Stat.const b]
theorem Ep (n : ℕ) (b : Bool) (y : Fin n → Bool) :
   Inv n (Bi y) (Bi y ++ [b]) (Ei n b, []) := by
 refine ⟨by simp [Ei], ?_⟩
 intro i
 have l1 : (Bi (fun i : Fin n => Stat.wire i)).length = n := by simp
 have l2 : (Bi y).length = n := by simp
 by_cases hin : i = n
 · subst hin
   simp only [Ei]
   rw [Ed _ _ _ _ l1, Ed _ _ _ _ l2]
   exact ⟨trivial, rfl⟩
 · simp only [Ei]
   rw [Ee _ _ _ _ (by omega), Ee _ _ _ _ (by omega)]
   by_cases hlt : i < n
   · simp [hlt, Stat.Valid, Stat.val, Gn]
   · rw [AH _ _ (by omega), AH _ _ (by omega)]
     exact ⟨trivial, rfl⟩
theorem EH (n : ℕ) (y : Fin n → Bool) (b : Bool) :
  Bi (Al y b : Fin (n + 1) → Bool) = Bi y ++ [b] := by
 rw [List.ofFn_succ']
 simp
theorem FT (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
  (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Ak n ∉ L.getD j ∅) →
  ∀ j : ℕ, j ≠ n → Ak n ∉ (FU gs L).getD j ∅ := by
 induction gs with
 | nil => intro L _ h; exact h
 | cons g gs ih =>
  intro L hno h
  apply ih (L ++ [DW L g]) (fun g' hg' => hno g' (Bc _ hg'))
  intro j hj
  by_cases hjl : j = L.length
  · subst hjl
    rw [Ec]
    intro hmem
    obtain ⟨a, ha, hia⟩ := (EB L g _).1 hmem
    exact h a (fun e => hno g Bd (e ▸ ha)) hia
  · rw [Ee _ _ _ _ hjl]; exact h j hj
theorem Ek (m j : ℕ) (h : j < m) :
  (Ej m).getD j ∅ = {⟨j, h⟩} := by
 simp [Ej, h]
theorem El (n : ℕ) : ∀ j : ℕ, j ≠ n →
   Ak n ∉ (Ej (n + 1)).getD j ∅ := by
 intro j hj
 by_cases hlt : j < n + 1
 · have e : (Ej (n + 1)).getD j ∅ = {⟨j, hlt⟩} := Ek (n + 1) j hlt
   rw [e, Aq]
   intro e'
   exact hj (by have := congrArg Am e'; simpa using this.symm)
 · rw [AH _ _ (by simp [Ej]; omega)]; simp
theorem DY (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
  (hdep : ∃ x : Fin (n + 1) → Bool, f (Av x (Ak n) (!x (Ak n))) ≠ f x)
  (hnc : ∃ y y' : Fin n → Bool, f (Al y b) ≠ f (Al y' b))
  (h : Aa (n + 1) f (s + 1)) :
  Aa n (fun y : Fin n → Bool => f (Al y b)) s := by
 obtain ⟨C, ok, hsz, hev⟩ := h
 have hsz' : C.gates.length ≤ s + 1 := hsz
 set gs := C.gates.map EC with hgs
 have hnok : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact EE g0 (ok g0 hg0)
 have hevg : ∀ x : Fin (n + 1) → Bool, (Gn gs (Bi x)).getD C.output false = f x := by
  intro x
  rw [hgs, Gp, ← hev x]; rfl
 set acc := elim n gs (Ei n b, []) with hacc
 have hinv : ∀ y : Fin n → Bool,
   Inv n (Bi y) (Gn gs (Bi (Al y b : Fin (n + 1) → Bool))) acc := by
  intro y
  rw [EH]
  exact En n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (Ep n b y)
 have hval : ∀ y : Fin n → Bool,
   (acc.1.getD C.output (Stat.const false)).val (Gn acc.2 (Bi y))
     = f (Al y b) := by
  intro y
  rw [((hinv y).2 C.output).2, hevg]
 have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
  obtain ⟨y, _, _⟩ := hnc
  exact ((hinv y).2 C.output).1
 cases hst : acc.1.getD C.output (Stat.const false) with
 | const c =>
  exfalso
  obtain ⟨y, y', hne⟩ := hnc
  apply hne
  rw [← hval y, ← hval y', hst]; rfl
 | wire j =>
  have hlen : acc.2.length ≤ s := by
   by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
   · have := Dw n n gs (Ei n b, []) hnok (by simp [Ei])
      ⟨b, Ed _ _ _ _ (by simp)⟩ hread
     rw [← hacc] at this
     have hl : gs.length = C.gates.length := by simp [hgs]
     simp only [AT, zero_add] at this
     omega
   · exfalso
     push Not at hread
     have hout : C.output ≠ n := by
      intro e
      rw [e, hacc, Du n n _ gs _ (by simp [Ei])] at hst
      have hb : (Ei n b).getD n (Stat.const false) = Stat.const b :=
       Ed _ _ _ _ (by simp)
      rw [show ((Ei n b, ([] : List Gate))).1 = Ei n b from rfl, hb] at hst
      cases hst
     obtain ⟨x, hx⟩ := hdep
     apply hx
     have hns := FT n gs (Ej (n + 1)) hread (El n) C.output hout
     have hag := (CG (Av x (Ak n) (!x (Ak n))) x gs _ _ _
      (CF _ _)).2.2 C.output (by
       intro k hk
       have : k ≠ Ak n := fun e => hns (e ▸ hk)
       simp [Ax this])
     rw [← hevg, ← hevg]
     exact hag
  refine ⟨⟨acc.2, j⟩, Dx n gs _ (by simp), hlen, ?_⟩
  intro y
  have := hval y
  rw [hst] at this
  exact this
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
theorem Dr (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
 elim n (g :: gs) acc = elim n gs (Dn n acc g) := rfl
theorem Dq (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
  elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
 simp [elim, AF]
theorem Dt (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
  (elim n gs acc).1.length = acc.1.length + gs.length := by
 induction gs with
 | nil => intro acc; rfl
 | cons g gs ih =>
  intro acc
  rw [Dr, ih]
  simp only [Dn, AR, AS, AT]
  omega
theorem Fq (op : GateOp) (m : ℕ) (ins : List Stat)
   (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
   (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
   (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
   (hc : Stat.const b ∈ ins) : ∃ c, (Fo op m ins).2 = Stat.const c := by
 rcases hop with rfl | rfl | rfl
 · have := hand rfl
   subst this
   rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
    simp_all [Fo, Fk]
 · have := hor rfl
   subst this
   rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
    simp_all [Fo, Fm]
 · have := hnot rfl
   rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [Fo, Fl]
theorem Dp (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
  (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
  (Dn n acc g).2.length = acc.2.length := by
 have hnone : (Fo g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
  apply Fr
  · exact hg.1.1
  · simpa using hg.1.2
  · intro h; simpa using hg.2 h
  · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
 show (acc.2 ++ (Fo g.op (n + acc.2.length)
  (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
 rw [hnone]; simp
def DK (g : Gate) : Bool :=
 match g.op with
 | GateOp.or => true
 | _ => false
theorem Do (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
   (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (DK g)) :
   ∃ c, (Dn n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
 have e : (Dn n acc g).1.getD acc.1.length (Stat.const false)
    = (Fo g.op (n + acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := Ec _ _ _
 rw [e]
 apply Fq _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
   (DK g)
 · intro h; simp [DK, h]
 · intro h; simp [DK, h]
 · exact List.mem_map.2 ⟨k, hk, hc⟩
theorem FV {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
  FU (pre ++ post) L = FU post (FU pre L) := by
 simp [FU, AF]
theorem Ex {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
  (FU gs L).length = L.length + gs.length := by
 induction gs with
 | nil => intro L; rfl
 | cons g gs ih =>
  intro L
  have h : FU (g :: gs) L = FU gs (L ++ [DW L g]) := rfl
  rw [h, ih]
  simp only [AR, AS, AT]
  omega
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def Ci (m : ℕ) (g : Gate) : Prop :=
 (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
 ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])
def Cj (m : ℕ) (gs : List Gate) : Prop :=
 ∀ (p : ℕ) (g : Gate), gs[p]? = some g → Ci (m + p) g
theorem Ci.nok {m : ℕ} {g : Gate} (h : Ci m g) : NOk g := by
 rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
 · refine ⟨⟨?_, ?_⟩, ?_⟩
   · rw [h1]; exact Cb (Cb rfl)
   · rw [h2]; simp
   · intro _; rw [h2]; simp
 · refine ⟨⟨?_, ?_⟩, ?_⟩
   · rw [h1]; exact Ca rfl
   · rw [h2]; simp
   · intro h; rw [h1] at h; cases h
 · refine ⟨⟨?_, ?_⟩, ?_⟩
   · rw [h1]; exact Cb (Ca rfl)
   · rw [h2]; simp
   · intro h; rw [h1] at h; cases h
theorem Ci.lt {m : ℕ} {g : Gate} (h : Ci m g) : ∀ a ∈ g.inputs, a < m := by
 intro a ha
 rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
 · rw [h2] at ha
   simp at ha
   subst ha; exact hj
 · rw [h2] at ha
   simp at ha
   rcases ha with rfl | rfl
   · exact hj
   · exact hk
theorem Da (m : ℕ) (gs : List Gate) (h : Cj m gs) : ∀ g ∈ gs, NOk g := by
 intro g hg
 obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
 exact (h p g hp).nok
theorem Fp (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, s.Valid m) :
   ∀ g ∈ (Fo op m ins).1, Ci m g := by
 intro g hg
 cases op <;> simp only [Fo] at hg
 · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp [Fk] at hg
   subst hg
   refine Cb ⟨Ca rfl, _, _, ?_, ?_, rfl⟩
   · exact hv _ Bd
   · exact hv _ (Bc _ Bd)
 · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp [Fm] at hg
   subst hg
   refine Cb ⟨Cb rfl, _, _, ?_, ?_, rfl⟩
   · exact hv _ Bd
   · exact hv _ (Bc _ Bd)
 · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [Fl] at hg
   subst hg
   refine Ca ⟨rfl, _, ?_, rfl⟩
   exact hv _ Bd
 · simp at hg
 · simp at hg
theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
  (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
 cases o with
 | none => simp at h
 | some b =>
  cases k with
  | zero => simp at h; simp [h]
  | succ k => simp at h
theorem CZ (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
  ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
    Cj n acc.2 → Cj n (elim n gs acc).2 := by
 induction gs with
 | nil => intro w acc _ _ h; exact h
 | cons g gs ih =>
  intro w acc hok hinv hcl
  have hinv' : Inv n y (Gn [g] w) (Dn n acc g) :=
    En n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
  refine ih _ (Dn n acc g) (fun g' hg' => hok g' (Bc _ hg')) hinv' ?_
  intro p g' hp
  have hp' : (acc.2 ++ (Fo g.op (n + acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)[p]? = some g' := hp
  by_cases hlt : p < acc.2.length
  · rw [AJ hlt] at hp'
    exact hcl p g' hp'
  · rw [AK (by omega)] at hp'
    obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
    have hpl : p = acc.2.length := by omega
    rw [hpl]
    exact Fp _ _ _ (fun s hs => by
     obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
     exact (hinv.2 a).1) g' hmem
def Ck (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
 ∃ (gs : List Gate) (o : ℕ), Cj n gs ∧ gs.length ≤ s ∧
  ∀ x : Fin n → Bool, (Gn gs (Bi x)).getD o false = f x
def Eh (n : ℕ) : List Stat := Bi (fun i : Fin n => Stat.wire i)
theorem Eo (n : ℕ) (y : Fin n → Bool) :
   Inv n (Bi y) (Bi y) (Eh n, []) := by
 refine ⟨by simp [Eh], ?_⟩
 intro i
 by_cases hlt : i < n
 · simp [Eh, hlt, Stat.Valid, Stat.val, Gn]
 · rw [AH _ _ (by simp [Eh]; omega),
    AH _ _ (by simp; omega)]
   exact ⟨trivial, rfl⟩
theorem Db (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ)
  (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : Aa n f s) : Ck n f s := by
 obtain ⟨C, ok, hsz, hev⟩ := h
 have hsz' : C.gates.length ≤ s := hsz
 have hok : ∀ g ∈ C.gates, Ok g := ok
 set acc := elim n C.gates (Eh n, []) with hacc
 have hinv : ∀ y : Fin n → Bool,
    Inv n (Bi y) (Gn C.gates (Bi y)) acc :=
  fun y => En n _ (by simp) C.gates _ _ hok (Eo n y)
 have hval : ∀ y : Fin n → Bool,
    (acc.1.getD C.output (Stat.const false)).val (Gn acc.2 (Bi y)) = f y := by
  intro y
  rw [((hinv y).2 C.output).2, ← hev y]; rfl
 cases hst : acc.1.getD C.output (Stat.const false) with
 | const c =>
  exfalso
  obtain ⟨y, y', hne⟩ := hnc
  apply hne
  rw [← hval y, ← hval y', hst]; rfl
 | wire j =>
  refine ⟨acc.2, j, ?_, ?_, ?_⟩
  · exact CZ n (Bi fun _ : Fin n => false) (by simp) C.gates _ _ hok
     (Eo n _) (by intro p g hp; simp at hp)
  · have := Dv n C.gates (Eh n, [])
    rw [← hacc] at this
    simp only [AT, zero_add] at this
    omega
  · intro y
    have := hval y
    rw [hst] at this
    exact this
theorem Ea {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
  (Bi F).getD j d = F j := by
 simp
def FF (n : ℕ) (i : Fin (n + 1)) (b : Bool) : List Stat :=
 Bi (Aj i (Stat.const b) (fun k : Fin n => Stat.wire k) : Fin (n + 1) → Stat)
theorem FI (n : ℕ) (i : Fin (n + 1)) (b : Bool) : (FF n i b).length = n + 1 := by
 simp [FF]
theorem FH (n : ℕ) (i : Fin (n + 1)) (b : Bool) :
  (FF n i b).getD i (Stat.const false) = Stat.const b := by
 rw [FF, Ea, Fin.insertNth_apply_same]
theorem FG (n : ℕ) (i : Fin (n + 1)) (b : Bool) (k : Fin n) :
  (FF n i b).getD (i.succAbove k) (Stat.const false) = Stat.wire k := by
 rw [FF, Ea, Fin.insertNth_apply_succAbove]
theorem Em (n : ℕ) (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
   Inv n (Bi y) (Bi (Aj i b y : Fin (n + 1) → Bool))
     (FF n i b, []) := by
 refine ⟨by simp [FF], ?_⟩
 have key : ∀ j : Fin (n + 1),
     ((FF n i b).getD j (Stat.const false)).Valid (n + 0) ∧
     ((FF n i b).getD j (Stat.const false)).val (Bi y)
       = (Bi (Aj i b y : Fin (n + 1) → Bool)).getD j false := by
   intro j
   rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
   · rw [FH, Ea, Fin.insertNth_apply_same]
     exact ⟨trivial, rfl⟩
   · rw [FG, Ea, Fin.insertNth_apply_succAbove]
     refine ⟨?_, ?_⟩
     · show (k : ℕ) < n + 0
       have := k.isLt
       omega
     · show (Bi y).getD k false = y k
       exact Ea n y false k
 intro j
 by_cases hlt : j < n + 1
 · exact key ⟨j, hlt⟩
 · show ((FF n i b).getD j (Stat.const false)).Valid (n + 0) ∧
     ((FF n i b).getD j (Stat.const false)).val (Bi y)
       = (Bi (Aj i b y : Fin (n + 1) → Bool)).getD j false
   rw [AH _ _ (by rw [FI]; omega),
     AH _ _ (by simp; omega)]
   exact ⟨trivial, rfl⟩
def stF (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Stat :=
 (elim n gs (FF n i b, [])).1.getD a (Stat.const false)
theorem Fy (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) :
  stF n gs i b i = Stat.const b := by
 show (elim n gs (FF n i b, [])).1.getD i (Stat.const false) = _
 rw [Du n i _ gs _ (by
  show (i : ℕ) < (FF n i b).length
  rw [FI]; exact i.isLt)]
 exact FH n i b
theorem Fx {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
  ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
 intro l
 induction l with
 | nil => intro p g h; simp at h
 | cons x l ih =>
  intro p g h
  cases p with
  | zero =>
   simp at h
   subst h
   exact ⟨[], l, rfl, rfl⟩
  | succ p =>
   simp at h
   obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
   exact ⟨x :: pre, post, rfl, rfl⟩
theorem Dz (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
  (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a ≤ acc.1.length + pre.length) :
  (elim n (pre ++ g :: post) acc).1.getD a d = (Dn n (elim n pre acc) g).1.getD a d := by
 rw [Dq, Dr, Du n a d post _ (by
  show a < ((elim n pre acc).1 ++ [_]).length
  rw [AR, Dt, AU]; omega)]
theorem DA (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
  (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a < acc.1.length + pre.length) :
  (elim n (pre ++ g :: post) acc).1.getD a d = (elim n pre acc).1.getD a d := by
 rw [Dz n pre g post acc a d (le_of_lt h)]
 show ((elim n pre acc).1 ++ [_]).getD a d = _
 exact Ee _ _ _ _ (by rw [Dt]; omega)
theorem Dd (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (g : Gate)
  (hp : gs[p]? = some g) (hg : NOk g) (a : ℕ) (ha : a ∈ g.inputs)
  (hlt : a < acc.1.length + p)
  (hc : (elim n gs acc).1.getD a (Stat.const false) = Stat.const (DK g)) :
  ∃ c, (elim n gs acc).1.getD (acc.1.length + p) (Stat.const false) = Stat.const c := by
 obtain ⟨pre, post, rfl, rfl⟩ := Fx gs p g hp
 rw [DA n pre g post acc a _ hlt] at hc
 obtain ⟨c, hc'⟩ := Do n (elim n pre acc) g hg a ha hc
 refine ⟨c, ?_⟩
 rw [Dz n pre g post acc _ _ (le_refl _)]
 rw [Dt] at hc'
 exact hc'
theorem Ds (n : ℕ) (acc : List Stat × List Gate) : ∀ gs : List Gate,
  (∀ g ∈ gs, NOk g) → ∀ S : Finset ℕ,
  (∀ p ∈ S, ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, a < acc.1.length + p ∧
     ∃ c, (elim n gs acc).1.getD a (Stat.const false) = Stat.const c) →
    (elim n gs acc).2.length + S.card ≤ acc.2.length + gs.length := by
 intro gs
 induction gs using List.reverseRecOn with
 | nil =>
  intro _ S hS
  have hE : S = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨g, hg, _⟩ := hS p hp
    simp at hg
  subst hE
  simp [elim]
 | append_singleton gs g ih =>
  intro hok S hS
  have hstep : elim n (gs ++ [g]) acc = Dn n (elim n gs acc) g := by
    rw [Dq]; rfl
  have hpre : ∀ (a : ℕ) (d : Stat), a < acc.1.length + gs.length →
     (elim n (gs ++ [g]) acc).1.getD a d = (elim n gs acc).1.getD a d :=
    fun a d h => DA n gs g [] acc a d h
  have hok' : ∀ g' ∈ gs, NOk g' := fun g' h => hok g' (Ba _ h)
  have ih' := ih hok' (S.erase gs.length) (by
    intro p hp
    obtain ⟨hne, hpS⟩ := Finset.mem_erase.1 hp
    obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS p hpS
    have hpl : p < gs.length := by
     obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.1 hg'
     rw [AR, AU] at h1
     omega
    rw [AJ hpl] at hg'
    rw [hpre a _ (by omega)] at hc
    exact ⟨g', hg', a, ha, hlt, c, hc⟩)
  rw [hstep, AR, AU]
  by_cases hin : gs.length ∈ S
  · obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS _ hin
    have hgg : g' = g := by
     rw [List.getElem?_concat_length] at hg'
     exact (Option.some.inj hg').symm
    subst hgg
    rw [hpre a _ hlt] at hc
    have h2 := Dp n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
    have hcard := Finset.card_erase_of_mem hin
    have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨_, hin⟩
    omega
  · have h2 : (Dn n (elim n gs acc) g).2.length ≤ (elim n gs acc).2.length + 1 := by
     simp only [Dn, AR]
     have := FX (Fo g.op (n + (elim n gs acc).2.length)
      (g.inputs.map fun i => (elim n gs acc).1.getD i (Stat.const false))).1
     omega
    rw [Finset.erase_eq_of_notMem hin] at ih'
    omega
theorem CE (k : ℕ) (gs : List Gate) : ∀ w w' : List Bool,
  (∀ g ∈ gs, k ∉ g.inputs) → w.length = w'.length →
  (∀ j, j ≠ k → w.getD j false = w'.getD j false) →
  ∀ j, j ≠ k → (Gn gs w).getD j false = (Gn gs w').getD j false := by
 induction gs with
 | nil => intro w w' _ _ h; exact h
 | cons g gs ih =>
  intro w w' hno hl h
  have hno' := hno g Bd
  have e : (g.inputs.map fun i => w.getD i false) = g.inputs.map fun i => w'.getD i false :=
    AW (fun a ha => h a (fun e => hno' (e ▸ ha)))
  apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    (fun g' hg' => hno g' (Bc _ hg')) (by simp [hl])
  intro j hj
  by_cases hjl : j = w.length
  · rw [hjl, Ec, hl, Ec, e]
  · rw [Ee _ _ _ _ hjl, Ee _ _ _ _ (by omega)]
    exact h j hj
def RC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (p : ℕ) : Prop :=
 ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, ∃ c, stF n gs i b a = Stat.const c
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def vl {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) : Bool :=
 (Gn gs (Bi u)).getD j false
theorem Gj {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) (h : j < k) :
  vl gs u j = u ⟨j, h⟩ := by
 unfold vl
 rw [Ef gs _ j (by simpa using h)]
 exact Ea k u false ⟨j, h⟩
theorem Gi {k : ℕ} (gs : List Gate) (hcl : Cj k gs) (u : Fin k → Bool) (p : ℕ)
  (g : Gate) (hp : gs[p]? = some g) :
  vl gs u (k + p) = g.op.eval (g.inputs.map (vl gs u)) := by
 have hlt := (hcl p g hp).lt
 obtain ⟨pre, post, rfl, rfl⟩ := Fx gs p g hp
 have hwl : (Gn pre (Bi u)).length = k + pre.length := by
  rw [Ey]; simp
 have e : Gn (pre ++ g :: post) (Bi u)
   = Gn post (Gn pre (Bi u) ++
    [g.op.eval (g.inputs.map fun i => (Gn pre (Bi u)).getD i false)]) := by
  rw [Go]; rfl
 have full : ∀ j, j < k + pre.length →
   (Gn (pre ++ g :: post) (Bi u)).getD j false
    = (Gn pre (Bi u)).getD j false := by
  intro j hj
  rw [e, Ef _ _ j (by simp [hwl]; omega), Ee _ _ _ _ (by omega)]
 have top : (Gn (pre ++ g :: post) (Bi u)).getD (k + pre.length) false
   = g.op.eval (g.inputs.map fun i => (Gn pre (Bi u)).getD i false) := by
  rw [e, Ef _ _ _ (by simp [hwl]), Ed _ _ _ _ hwl]
 show (Gn (pre ++ g :: post) (Bi u)).getD (k + pre.length) false
  = g.op.eval (g.inputs.map fun j => (Gn (pre ++ g :: post) (Bi u)).getD j false)
 rw [top]
 congr 1
 apply AW
 intro a ha
 exact (full a (hlt a ha)).symm
theorem Gg {k : ℕ} (gs : List Gate) (hcl : Cj k gs) (u u' : Fin k → Bool) (p : ℕ)
  (g : Gate) (hp : gs[p]? = some g) (h : ∀ a ∈ g.inputs, vl gs u a = vl gs u' a) :
  vl gs u (k + p) = vl gs u' (k + p) := by
 rw [Gi gs hcl u p g hp, Gi gs hcl u' p g hp]
 congr 1
 exact AW h
theorem Gb {k : ℕ} (gs : List Gate) (hcl : Cj k gs) (u : Fin k → Bool) (p : ℕ) (g : Gate)
   (hp : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (w : ℕ)
   (hw : w ∈ g.inputs) (hv : vl gs u w = DK g) : vl gs u (k + p) = DK g := by
 rw [Gi gs hcl u p g hp]
 rcases hop with h | h
 · have hf : DK g = false := by simp [DK, h]
   rw [hf] at hv ⊢
   rw [h]
   show (g.inputs.map (vl gs u)).all id = false
   rw [List.all_eq_false]
   exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩
 · have hf : DK g = true := by simp [DK, h]
   rw [hf] at hv ⊢
   rw [h]
   show (g.inputs.map (vl gs u)).any id = true
   rw [List.any_eq_true]
   exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩
theorem CD {k : ℕ} (gs : List Gate) (hcl : Cj k gs) (u u' : Fin k → Bool)
  (B : ℕ → Prop) (L : ℕ) (hin : ∀ j, j < k → ¬ B j → vl gs u j = vl gs u' j)
  (hstep : ∀ p g, gs[p]? = some g → k + p < L → ¬ B (k + p) → (∃ a ∈ g.inputs, B a) →
    (∀ j, j < k + p → ¬ B j → vl gs u j = vl gs u' j) → vl gs u (k + p) = vl gs u' (k + p)) :
  ∀ j, j < L → ¬ B j → vl gs u j = vl gs u' j := by
 intro j
 induction j using BN with
 | _ j ih =>
  intro hjL hB
  by_cases hjk : j < k
  · exact hin j hjk hB
  · obtain ⟨p, rfl⟩ : ∃ p, j = k + p := ⟨j - k, by omega⟩
    cases hp : gs[p]? with
    | none =>
     have hlen : gs.length ≤ p := List.getElem?_eq_none_iff.1 hp
     have h1 : ∀ v : Fin k → Bool, vl gs v (k + p) = false := by
       intro v
       unfold vl
       exact AH _ _ (by rw [Ey]; simp; omega)
     rw [h1, h1]
    | some g =>
     by_cases hr : ∃ a ∈ g.inputs, B a
     · exact hstep p g hp hjL hB hr (fun j' hj' hB' => ih j' hj' (by omega) hB')
     · exact Gg gs hcl u u' p g hp (fun a ha =>
        ih a ((hcl p g hp).lt a ha) (by have := (hcl p g hp).lt a ha; omega)
         (fun hBa => hr ⟨a, ha, hBa⟩))
theorem DZ {gs : List Gate} {p q : ℕ} {g g' : Gate} (h : gs[p]? = some g)
  (h' : gs[q]? = some g') (e : p = q) : g = g' := by
 subst e
 rw [h] at h'
 exact Option.some.inj h'
theorem FY {m : ℕ} {g : Gate} (hg : Ci m g) (a b w : ℕ) (ha : a ∈ g.inputs)
  (hb : b ∈ g.inputs) (hab : a ≠ b) (hw : w ∈ g.inputs) : w = a ∨ w = b := by
 rcases hg with ⟨_, j, _, hin⟩ | ⟨_, j, k, _, _, hin⟩ <;> rw [hin] at ha hb hw <;>
  simp at ha hb hw <;> omega
theorem Dl (k : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
  (hcl : Cj k (pre ++ g :: post)) (o : ℕ) (S : Stat)
  (hS : ∀ y : Fin k → Bool, S.Valid (k + (elim k pre (Eh k, [])).2.length) ∧
    S.val (Gn (elim k pre (Eh k, [])).2 (Bi y))
     = vl (pre ++ g :: post) y (k + pre.length))
  (hnc : ∃ y y' : Fin k → Bool, vl (pre ++ g :: post) y o ≠ vl (pre ++ g :: post) y' o) :
  ∃ gs' o', Cj k gs' ∧ gs'.length + 1 ≤ (pre ++ g :: post).length ∧
    ∀ y : Fin k → Bool, vl gs' y o' = vl (pre ++ g :: post) y o := by
 have hok : ∀ g' ∈ pre ++ g :: post, Ok g' := fun g' hg' => (Da _ _ hcl g' hg').1
 have hokpre : ∀ g' ∈ pre, Ok g' := fun g' h => hok g' (Ba _ h)
 have hokpost : ∀ g' ∈ post, Ok g' :=
  fun g' h => hok g' (Bb _ (Bc _ h))
 have inv1 : ∀ y : Fin k → Bool, Inv k (Bi y) (Gn pre (Bi y))
    (elim k pre (Eh k, [])) :=
  fun y => En k _ (by simp) pre _ _ hokpre (Eo k y)
 have hwl : ∀ y : Fin k → Bool, (Gn pre (Bi y)).length = k + pre.length := by
  intro y; rw [Ey]; simp
 have hfull : ∀ y : Fin k → Bool, Gn (pre ++ g :: post) (Bi y)
    = Gn post (Gn pre (Bi y) ++
     [g.op.eval (g.inputs.map fun a => (Gn pre (Bi y)).getD a false)]) := by
  intro y; rw [Go]; rfl
 have hgv : ∀ y : Fin k → Bool, vl (pre ++ g :: post) y (k + pre.length)
    = g.op.eval (g.inputs.map fun a => (Gn pre (Bi y)).getD a false) := by
  intro y
  show (Gn (pre ++ g :: post) (Bi y)).getD (k + pre.length) false = _
  rw [hfull, Ef _ _ _ (by simp [hwl y]), Ed _ _ _ _ (hwl y)]
 have inv2 : ∀ y : Fin k → Bool, Inv k (Bi y)
    (Gn pre (Bi y) ++
     [g.op.eval (g.inputs.map fun a => (Gn pre (Bi y)).getD a false)])
    ((elim k pre (Eh k, [])).1 ++ [S], (elim k pre (Eh k, [])).2) := by
  intro y
  obtain ⟨hl, hi⟩ := inv1 y
  refine ⟨by simp [hl], ?_⟩
  intro a
  show (((elim k pre (Eh k, [])).1 ++ [S]).getD a (Stat.const false)).Valid
     (k + (elim k pre (Eh k, [])).2.length) ∧
    (((elim k pre (Eh k, [])).1 ++ [S]).getD a (Stat.const false)).val
     (Gn (elim k pre (Eh k, [])).2 (Bi y)) = _
  by_cases hal : a = (elim k pre (Eh k, [])).1.length
  · rw [hal, Ec, hl, Ec]
    exact ⟨(hS y).1, by rw [(hS y).2, hgv]⟩
  · rw [Ee _ _ _ _ hal, Ee _ _ _ _ (by omega)]
    exact hi a
 have inv3 : ∀ y : Fin k → Bool, Inv k (Bi y)
    (Gn (pre ++ g :: post) (Bi y))
    (elim k post ((elim k pre (Eh k, [])).1 ++ [S], (elim k pre (Eh k, [])).2)) := by
  intro y
  rw [hfull]
  exact En k _ (by simp) post _ _ hokpost (inv2 y)
 have hc1 : Cj k (elim k pre (Eh k, [])).2 :=
  CZ k (Bi fun _ : Fin k => false) (by simp) pre _ _ hokpre (Eo k _)
    (by intro p g' hp; simp at hp)
 have hc3 : Cj k
    (elim k post ((elim k pre (Eh k, [])).1 ++ [S], (elim k pre (Eh k, [])).2)).2 :=
  CZ k (Bi fun _ : Fin k => false) (by simp) post _ _ hokpost (inv2 _) hc1
 have hlen : (elim k post ((elim k pre (Eh k, [])).1 ++ [S],
    (elim k pre (Eh k, [])).2)).2.length + 1 ≤ (pre ++ g :: post).length := by
  have h1 : (elim k post ((elim k pre (Eh k, [])).1 ++ [S],
     (elim k pre (Eh k, [])).2)).2.length
     ≤ (elim k pre (Eh k, [])).2.length + post.length := Dv k post _
  have h2 : (elim k pre (Eh k, [])).2.length ≤ 0 + pre.length :=
    Dv k pre (Eh k, [])
  simp only [AR, AS]
  omega
 have hval : ∀ y : Fin k → Bool,
    ((elim k post ((elim k pre (Eh k, [])).1 ++ [S],
     (elim k pre (Eh k, [])).2)).1.getD o (Stat.const false)).val
     (Gn (elim k post ((elim k pre (Eh k, [])).1 ++ [S],
      (elim k pre (Eh k, [])).2)).2 (Bi y))
    = vl (pre ++ g :: post) y o := fun y => ((inv3 y).2 o).2
 cases hst : (elim k post ((elim k pre (Eh k, [])).1 ++ [S],
    (elim k pre (Eh k, [])).2)).1.getD o (Stat.const false) with
 | const c =>
  exfalso
  obtain ⟨y, y', hne⟩ := hnc
  apply hne
  rw [← hval y, ← hval y', hst]
  rfl
 | wire j =>
  refine ⟨_, j, hc3, hlen, ?_⟩
  intro y
  have h := hval y
  rw [hst] at h
  exact h
theorem Dj (k : ℕ) (gs : List Gate) (hcl : Cj k gs) (o p j : ℕ) (hp : p < gs.length)
  (hj : j < k + p) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = vl gs y j)
  (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
  ∃ gs' o', Cj k gs' ∧ gs'.length + 1 ≤ gs.length ∧
   ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
 obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], AM hp⟩
 obtain ⟨pre, post, rfl, rfl⟩ := Fx gs p g hg
 apply Dl k pre g post hcl o ((elim k pre (Eh k, [])).1.getD j (Stat.const false))
  ?_ hnc
 intro y
 have hokpre : ∀ g' ∈ pre, Ok g' :=
  fun g' h => (Da _ _ hcl g' (Ba _ h)).1
 have inv1 := En k (Bi y) (by simp) pre _ _ hokpre (Eo k y)
 refine ⟨(inv1.2 j).1, ?_⟩
 rw [(inv1.2 j).2, heq y]
 show (Gn pre (Bi y)).getD j false
  = (Gn (pre ++ g :: post) (Bi y)).getD j false
 rw [Go, Ef (g :: post) (Gn pre (Bi y)) j
  (by rw [Ey]; simp; omega)]
theorem Dk (k : ℕ) (gs : List Gate) (hcl : Cj k gs) (o p : ℕ) (c : Bool)
  (hp : p < gs.length) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = c)
  (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
  ∃ gs' o', Cj k gs' ∧ gs'.length + 1 ≤ gs.length ∧
   ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
 obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], AM hp⟩
 obtain ⟨pre, post, rfl, rfl⟩ := Fx gs p g hg
 exact Dl k pre g post hcl o (Stat.const c) (fun y => ⟨trivial, (heq y).symm⟩) hnc
abbrev ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
 Aj i b y
def passG (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) : List Gate :=
 (elim n gs (FF n i b, [])).2
def IsC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Prop :=
 ∃ c, stF n gs i b a = Stat.const c
theorem Er (n : ℕ) (gs : List Gate) (hcl : Cj (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
  (y : Fin n → Bool) :
  Inv n (Bi y) (Gn gs (Bi (ins i b y))) (elim n gs (FF n i b, [])) :=
 En n _ (by simp) gs _ _ (fun g hg => (Da _ gs hcl g hg).1) (Em n i b y)
theorem FB (n : ℕ) (gs : List Gate) (hcl : Cj (n + 1) gs) (i : Fin (n + 1))
  (b : Bool) (j : ℕ) (c : Bool) (h : stF n gs i b j = Stat.const c) (y : Fin n → Bool) :
  vl gs (ins i b y) j = c := by
 have h1 := ((Er n gs hcl i b y).2 j).2
 rw [show (elim n gs (FF n i b, [])).1.getD j (Stat.const false) = Stat.const c from h] at h1
 exact h1.symm
theorem FC (n : ℕ) (gs : List Gate) (hcl : Cj (n + 1) gs) (i : Fin (n + 1))
  (b : Bool) (j q : ℕ) (h : stF n gs i b j = Stat.wire q) (y : Fin n → Bool) :
  vl gs (ins i b y) j = vl (passG n gs i b) y q := by
 have h1 := ((Er n gs hcl i b y).2 j).2
 rw [show (elim n gs (FF n i b, [])).1.getD j (Stat.const false) = Stat.wire q from h] at h1
 exact h1.symm
theorem FA (n : ℕ) (gs : List Gate) (hcl : Cj (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
  (p : ℕ) (g : Gate) (hp : gs[p]? = some g) :
  ∃ t, stF n gs i b (n + 1 + p)
   = (Fo g.op (n + t) (g.inputs.map (stF n gs i b))).2 := by
 have hlt := (hcl p g hp).lt
 obtain ⟨pre, post, rfl, rfl⟩ := Fx gs p g hp
 have hL : (FF n i b, ([] : List Gate)).1.length = n + 1 := FI n i b
 refine ⟨(elim n pre (FF n i b, [])).2.length, ?_⟩
 have e1 : stF n (pre ++ g :: post) i b (n + 1 + pre.length)
   = (Dn n (elim n pre (FF n i b, [])) g).1.getD (n + 1 + pre.length)
    (Stat.const false) :=
  Dz n pre g post _ _ _ (by rw [hL])
 have e2 : (Dn n (elim n pre (FF n i b, [])) g).1.getD (n + 1 + pre.length)
    (Stat.const false)
   = (Fo g.op (n + (elim n pre (FF n i b, [])).2.length)
     (g.inputs.map fun a => (elim n pre (FF n i b, [])).1.getD a (Stat.const false))).2 :=
  Ed _ _ _ _ (by rw [Dt, hL])
 have e3 : (g.inputs.map fun a => (elim n pre (FF n i b, [])).1.getD a (Stat.const false))
   = g.inputs.map (stF n (pre ++ g :: post) i b) :=
  AW (fun a ha =>
   (DA n pre g post _ a _ (by rw [hL]; exact hlt a ha)).symm)
 rw [e1, e2, e3]
theorem Fn (op : GateOp) (t : ℕ) (ins : List Stat)
   (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
   (h : ∀ s ∈ ins, ∃ c, s = Stat.const c) : ∃ c, (Fo op t ins).2 = Stat.const c := by
 rcases hop with rfl | rfl | rfl
 · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
   · exact ⟨_, rfl⟩
   · obtain ⟨c, rfl⟩ := h a (by simp)
     exact ⟨_, rfl⟩
   · obtain ⟨c, rfl⟩ := h a (by simp)
     obtain ⟨c', rfl⟩ := h d (by simp)
     exact ⟨_, rfl⟩
   · simp at hlen
 · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
   · exact ⟨_, rfl⟩
   · obtain ⟨c, rfl⟩ := h a (by simp)
     exact ⟨_, rfl⟩
   · obtain ⟨c, rfl⟩ := h a (by simp)
     obtain ⟨c', rfl⟩ := h d (by simp)
     exact ⟨_, rfl⟩
   · simp at hlen
 · rcases ins with _ | ⟨a, l⟩
   · exact ⟨_, rfl⟩
   · obtain ⟨c, rfl⟩ := h a (by simp)
     exact ⟨_, rfl⟩
theorem Fz (n : ℕ) (gs : List Gate) (hcl : Cj (n + 1) gs) (i : Fin (n + 1))
  (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
  (h : ∀ a ∈ g.inputs, IsC n gs i b a) : IsC n gs i b (n + 1 + p) := by
 obtain ⟨t, ht⟩ := FA n gs hcl i b p g hp
 have hn := (hcl p g hp).nok
 obtain ⟨c, hc⟩ := Fn g.op (n + t) (g.inputs.map (stF n gs i b)) hn.1.1
  (by simpa using hn.1.2) (by
   intro s hs
   obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
   exact h a ha)
 exact ⟨c, by rw [ht]; exact hc⟩
theorem De (n : ℕ) (gs : List Gate) (hcl : Cj (n + 1) gs) (i : Fin (n + 1))
  (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (a : ℕ) (ha : a ∈ g.inputs)
  (hc : stF n gs i b a = Stat.const (DK g)) : IsC n gs i b (n + 1 + p) := by
 have hL : (FF n i b, ([] : List Gate)).1.length = n + 1 := FI n i b
 have h := Dd n gs (FF n i b, []) p g hp ((hcl p g hp).nok) a ha
  (by rw [hL]; exact (hcl p g hp).lt a ha) hc
 rw [hL] at h
 exact h
section
variable {n : ℕ} {gs : List Gate} {o : ℕ}
end
end Maj.Helpers
namespace Maj.Helpers.PermInputs
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
 if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m
def EZ (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
 ⟨g.op, g.inputs.map (wmap n m π)⟩
def Fd (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
 ⟨C.gates.map (EZ n m π), wmap n m π C.output⟩
def step (w : List Bool) (g : Gate) : List Bool :=
 w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
 n ≤ W.length ∧ W'.length + n = W.length + m ∧
  ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false
theorem Fc (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
   (h : Rel n m π W W') : Rel n m π (step W g) (step W' (EZ n m π g)) := by
 obtain ⟨h1, h2, h3⟩ := h
 have hv : (EZ n m π g).op.eval
    ((EZ n m π g).inputs.map fun i => W'.getD i false)
    = g.op.eval (g.inputs.map fun i => W.getD i false) := by
   simp only [EZ, AY]
   congr 1
   apply AW
   intro a _
   exact h3 a
 refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
 intro w
 simp only [step, hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 · have hlt : wmap n m π w < W'.length := by
    unfold wmap
    split
    · have := (π ⟨w, by assumption⟩).2; omega
    · omega
   rw [AG _ _ _ _ hlt, AG _ _ _ _ hw]
   exact h3 w
 · have he : wmap n m π w = W'.length := by
    unfold wmap
    split
    · omega
    · omega
   rw [he, hw, Ec, Ec]
 · have hge : W'.length + 1 ≤ wmap n m π w := by
    unfold wmap
    split
    · omega
    · omega
   rw [AH _ _ (by simp; omega), AH _ _ (by simp; omega)]
theorem Fa (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
  ∀ W W' : List Bool, Rel n m π W W' →
   Rel n m π (gs.foldl step W) ((gs.map (EZ n m π)).foldl step W') := by
 induction gs with
 | nil => intro W W' h; exact h
 | cons g gs ih =>
  intro W W' h
  exact ih _ _ (Fc n m π W W' g h)
theorem Fb (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
   Rel n m π (Bi (x ∘ π)) (Bi x) := by
 refine ⟨by simp, by simp; omega, ?_⟩
 intro w
 unfold wmap
 split
 · rename_i hw
   rw [AI _ _ (by simp), AI _ _ (by simpa using hw)]
   simp
 · rename_i hw
   rw [AH _ _ (by simp), AH _ _ (by simp; omega)]
theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
   (hc : Aa n h s) : Aa m (fun x => h (x ∘ π)) s := by
 obtain ⟨C, ok, hsz, hev⟩ := hc
 refine ⟨Fd n m π C, ?_, ?_, ?_⟩
 · intro g hg
   obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1, by simpa [EZ] using (ok g0 hg0).2⟩
 · simpa [Fd, Circuit.size] using hsz
 · intro x
   show _ = h (x ∘ π)
   rw [← hev (x ∘ π)]
   have := (Fa n m π C.gates _ _ (Fb n m π x)).2.2 C.output
   exact this
theorem Fu (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
   (Al (fun j : Fin n => x (Ag p (Ak n) j.castSucc)) b :
     Fin (n + 1) → Bool) ∘ (Ag p (Ak n))
    = Av x p b := by
 funext j
 simp only [Au]
 by_cases hj : j = p
 · subst hj
   rw [Equiv.swap_apply_left, Fin.snoc_last, Ay]
 · have hl : Ag p (Ak n) j ≠ Ak n := by
    intro e
    apply hj
    have := congrArg (Ag p (Ak n)) e
    rwa [Ai, Ah] at this
   obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
   rw [← ht, Fin.snoc_castSucc, ht, Ai, Ax hj]
end Maj.Helpers.PermInputs
namespace Maj.Helpers.Forest
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Maj.Helpers.PermInputs
theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool)
  (s : ℕ)
  (hdep : ∃ x : Fin (n + 1) → Bool, f (Av x p (!x p)) ≠ f x)
  (hnc : ∃ x y : Fin (n + 1) → Bool,
   f (Av x p b) ≠ f (Av y p b))
  (h : Aa (n + 1) f (s + 1)) :
  Aa (n + 1) (fun x => f (Av x p b)) s := by
 set σ : Equiv.Perm (Fin (n + 1)) := Ag p (Ak n) with hσ
 have hg : Aa (n + 1) (fun x => f (x ∘ σ)) (s + 1) := relabel_size (⇑σ) f _ h
 have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
  intro x; funext j; simp [hσ, Ai]
 have hsl : σ.symm (Ak n) = p := by
  rw [hσ, Equiv.symm_swap, Ah]
 have hdep' : ∃ x : Fin (n + 1) → Bool,
   (fun x => f (x ∘ σ)) (Av x (Ak n) (!x (Ak n)))
    ≠ (fun x => f (x ∘ σ)) x := by
  obtain ⟨x0, hx0⟩ := hdep
  refine ⟨x0 ∘ σ, ?_⟩
  simp only
  rw [Aw, hsl, hss]
  have : (x0 ∘ ⇑σ) (Ak n) = x0 p := by
   simp [hσ, Ah]
  rw [this]
  exact hx0
 have hnc' : ∃ y y' : Fin n → Bool,
   (fun x => f (x ∘ σ)) (Al y b) ≠ (fun x => f (x ∘ σ)) (Al y' b) := by
  obtain ⟨x, y, hxy⟩ := hnc
  refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
  simp only
  rw [Fu, Fu]
  exact hxy
 have h' := Maj.Helpers.DY n _ b s hdep' hnc' hg
 have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s h'
 have e : (fun x : Fin (n + 1) → Bool =>
   (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Al y b))
    (x ∘ fun j : Fin n => σ j.castSucc))
   = fun x => f (Av x p b) := by
  funext x
  simp only
  exact congrArg f (Fu n p x b)
 rw [e] at h''
 exact h''
end Maj.Helpers.Forest
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.PermInputs
def Dep {m : ℕ} (f : (Fin m → Bool) → Bool) (p : Fin m) : Prop :=
 ∃ x : Fin m → Bool, f (Av x p (!x p)) ≠ f x
abbrev set2 {m : ℕ} (x : Fin m → Bool) (p : Fin m) (a : Bool) (q : Fin m) (b : Bool) :
  Fin m → Bool :=
 Av (Av x p a) q b
def Co {m : ℕ} (f : (Fin m → Bool) → Bool) (p q : Fin m) : Prop :=
 ∃ a b : Bool, ∀ x : Fin m → Bool,
  f (set2 x p (!a) q b) = f (set2 x p a q (!b)) ∧
  f (set2 x p a q (!b)) = f (set2 x p (!a) q (!b))
def Drop {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (b : Bool) (k s : ℕ) : Prop :=
 ∃ s' : ℕ, s' + k ≤ s ∧ Aa m (fun x => f (Av x y b)) s'
def Pays {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (s : ℕ) : Prop :=
 (Drop f y false 3 s ∧ Drop f y true 3 s) ∨ (Drop f y false 4 s ∧ Drop f y true 2 s) ∨
  (Drop f y false 2 s ∧ Drop f y true 4 s)
def Cp {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
 ∀ p : Fin m, Dep f p → ∀ b : Bool, ∃ x y : Fin m → Bool,
  f (Av x p b) ≠ f (Av y p b)
structure Least (m : ℕ) (f : (Fin m → Bool) → Bool) (gs : List Gate) (o : ℕ) : Prop where
 hcl : Cj m gs
 hev : ∀ x : Fin m → Bool, vl gs x o = f x
 hmin : ∀ (gs' : List Gate) (o' : ℕ), Cj m gs' → (∀ x : Fin m → Bool, vl gs' x o' = f x) →
  gs.length ≤ gs'.length
def Reads (gs : List Gate) (p w : ℕ) : Prop := ∃ g, gs[p]? = some g ∧ w ∈ g.inputs
theorem Di {m : ℕ} {f : (Fin m → Bool) → Bool} {p : Fin m} (h : Dep f p) :
  ∃ x y : Fin m → Bool, f x ≠ f y := by
 obtain ⟨x, hx⟩ := h
 exact ⟨_, _, hx⟩
theorem Drop.mono {m : ℕ} {f : (Fin m → Bool) → Bool} {y : Fin m} {b : Bool} {k s k' s' : ℕ}
  (h : Drop f y b k s) (hk : k' ≤ k) (hs : s ≤ s') : Drop f y b k' s' := by
 obtain ⟨t, ht, hc⟩ := h
 exact ⟨t, by omega, hc⟩
theorem Eg (k : ℕ) (gs : List Gate) (o : ℕ) (hcl : Cj k gs) :
  Aa k (fun y => vl gs y o) gs.length := by
 refine ⟨⟨gs, o⟩, ?_, le_refl _, fun y => rfl⟩
 intro g hg
 exact (Da k gs hcl g hg).1
theorem EY {k : ℕ} {gs : List Gate} (hcl : Cj k gs) {q w : ℕ} (h : Reads gs q w) :
  w < k + q := by
 obtain ⟨g, hg, hw⟩ := h
 exact (hcl q g hg).lt w hw
theorem EX {gs : List Gate} {q w : ℕ} (h : Reads gs q w) : q < gs.length := by
 obtain ⟨g, hg, _⟩ := h
 exact (List.getElem?_eq_some_iff.1 hg).1
theorem Ge {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (w : ℕ) (h : k + gs.length ≤ w) :
  vl gs u w = false := by
 unfold vl
 exact AH _ _ (by rw [Ey]; simp; omega)
theorem Gk {k : ℕ} (gs : List Gate) (hcl : Cj k gs) (u : Fin k → Bool) (q : ℕ) (g : Gate)
  (hq : gs[q]? = some g) (j : ℕ) (hop : g.op = GateOp.not) (hin : g.inputs = [j]) :
  vl gs u (k + q) = !vl gs u j := by
 rw [Gi gs hcl u q g hq, hop, hin]
 rfl
theorem DF (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ)
  (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (h : Aa m f s) :
  ∃ (gs : List Gate) (o : ℕ), Least m f gs o ∧ gs.length ≤ s := by
 classical
 have hc := Db m f s hnc h
 have hex : ∃ t, Ck m f t := ⟨s, hc⟩
 obtain ⟨gs, o, hcl, hsz, hev⟩ := BD hex
 have hfs : Nat.find hex ≤ s := BC hex hc
 refine ⟨gs, o, ⟨hcl, hev, ?_⟩, by omega⟩
 intro gs' o' hc' he'
 have := BC hex ⟨gs', o', hc', le_refl _, he'⟩
 omega
theorem Dm (k : ℕ) (gs : List Gate) (hcl : Cj k gs) (o p : ℕ) (hp : p < gs.length)
  (ho : o ≠ k + p) (hno : ∀ q, ¬ Reads gs q (k + p))
  (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
  ∃ gs' o', Cj k gs' ∧ gs'.length + 1 ≤ gs.length ∧
    ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
 obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], AM hp⟩
 have hpos : 0 < k + p := by
  rcases hcl p g hg with ⟨_, j, hj, _⟩ | ⟨_, j, _, hj, _, _⟩ <;> omega
 let g0 : Gate := ⟨GateOp.and, [0, 0]⟩
 let gs' := gs.set p g0
 have hlen : gs'.length = gs.length := by simp [gs']
 have hget_p : gs'[p]? = some g0 := by simp [gs', hp]
 have hget_ne : ∀ r, r ≠ p → gs'[r]? = gs[r]? := by
  intro r hr
  simp [gs', Ne.symm hr]
 have hcl' : Cj k gs' := by
  intro r g' hr'
  by_cases hrp : r = p
  · subst hrp
    rw [hget_p] at hr'
    cases hr'
    exact Cb ⟨Ca rfl, 0, 0, hpos, hpos, rfl⟩
  · rw [hget_ne r hrp] at hr'
    exact hcl r g' hr'
 have hagree : ∀ y : Fin k → Bool, ∀ w, w ≠ k + p → vl gs' y w = vl gs y w := by
  intro y w
  induction w using BN with
  | _ w ih =>
    intro hw
    by_cases hwk : w < k
    · rw [Gj gs' y w hwk, Gj gs y w hwk]
    · obtain ⟨r, rfl⟩ : ∃ r, w = k + r := ⟨w - k, by omega⟩
      have hrp : r ≠ p := fun e => hw (by rw [e])
      cases hr : gs[r]? with
      | none =>
       have hl : gs.length ≤ r := List.getElem?_eq_none_iff.1 hr
       rw [Ge gs' y _ (by omega), Ge gs y _ (by omega)]
      | some g' =>
       have hr' : gs'[r]? = some g' := by rw [hget_ne r hrp]; exact hr
       rw [Gi gs' hcl' y r g' hr', Gi gs hcl y r g' hr]
       congr 1
       apply AW
       intro a ha
       have hlt := (hcl r g' hr).lt a ha
       exact ih a hlt (fun e => hno r ⟨g', hr, e ▸ ha⟩)
 have halias : ∀ y : Fin k → Bool, vl gs' y (k + p) = vl gs' y 0 := by
  intro y
  rw [Gi gs' hcl' y p g0 hget_p]
  simp [g0, GateOp.eval]
 have hnc' : ∃ y y' : Fin k → Bool, vl gs' y o ≠ vl gs' y' o := by
  obtain ⟨y, y', h⟩ := hnc
  exact ⟨y, y', by rw [hagree y o ho, hagree y' o ho]; exact h⟩
 obtain ⟨gs'', o'', hc'', hl'', he''⟩ :=
  Dj k gs' hcl' o p 0 (by omega) hpos halias hnc'
 exact ⟨gs'', o'', hc'', by omega, fun y => by rw [he'' y, hagree y o ho]⟩
section
variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.ncv (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) :
  ∃ y y' : Fin m → Bool, vl gs y o ≠ vl gs y' o := by
 obtain ⟨x, y, h⟩ := hnc
 exact ⟨x, y, by rw [L.hev, L.hev]; exact h⟩
theorem Least.lower (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (s : ℕ)
  (h : Aa m f s) : gs.length ≤ s := by
 obtain ⟨gs', o', hc', hl', he'⟩ := Db m f s hnc h
 have := L.hmin gs' o' hc' he'
 omega
theorem Least.no_const (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
  (hp : p < gs.length) (c : Bool) : ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = c := by
 intro hall
 obtain ⟨gs', o', hc', hl', he'⟩ := Dk m gs L.hcl o p c hp hall (L.ncv hnc)
 have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
 omega
theorem Least.no_alias (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
  (hp : p < gs.length) (j : ℕ) (hj : j < m + p) :
  ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = vl gs u j := by
 intro hall
 obtain ⟨gs', o', hc', hl', he'⟩ := Dj m gs L.hcl o p j hp hj hall (L.ncv hnc)
 have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
 omega
theorem Least.live (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
  (hp : p < gs.length) (ho : o ≠ m + p) : ∃ q, p < q ∧ Reads gs q (m + p) := by
 by_contra hno
 have hno' : ∀ q, ¬ Reads gs q (m + p) := by
  intro q hq
  by_cases hpq : p < q
  · exact hno ⟨q, hpq, hq⟩
  · have := EY L.hcl hq
    omega
 obtain ⟨gs', o', hc', hl', he'⟩ := Dm m gs L.hcl o p hp ho hno' (L.ncv hnc)
 have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
 omega
theorem Least.dep_read (L : Least m f gs o) (i : Fin m) (hd : Dep f i)
   (hnc : ∀ b : Bool, ∃ x y : Fin m → Bool,
    f (Av x i b) ≠ f (Av y i b)) : ∃ q, Reads gs q i := by
 by_contra hno
 have hno' : ∀ g ∈ gs, (i : ℕ) ∉ g.inputs := by
   intro g hg hi
   obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg
   exact hno ⟨q, g, hq, hi⟩
 have hoi : o ≠ i := by
   intro e
   obtain ⟨x, y, hxy⟩ := hnc false
   apply hxy
   rw [← L.hev, ← L.hev, e, Gj gs _ i i.isLt, Gj gs _ i i.isLt]
   simp
 obtain ⟨x, hx⟩ := hd
 apply hx
 rw [← L.hev, ← L.hev]
 refine CE i gs _ _ hno' (by simp) ?_ o hoi
 intro j hj
 by_cases hjm : j < m
 · rw [show (Bi (Av x i (!x i))).getD j false
     = Av x i (!x i) ⟨j, hjm⟩ from Ea m _ false ⟨j, hjm⟩,
    show (Bi x).getD j false = x ⟨j, hjm⟩ from Ea m x false ⟨j, hjm⟩]
   exact Ax (fun e => hj (congrArg Am e)) _ _
 · rw [AH _ _ (by simp; omega), AH _ _ (by simp; omega)]
end
theorem FZ {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → Bool) :
  Av x i b = ins i b (Fin.removeNth i x) :=
 (Fin.insertNth_removeNth i b x).symm
theorem Fe {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
  (hcl : Cj (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
  (i : Fin (n + 1)) (b c : Bool) (h : stF n gs i b o = Stat.const c) (x : Fin (n + 1) → Bool) :
  f (Av x i b) = c := by
 rw [FZ, ← hev]
 exact FB n gs hcl i b o c h _
theorem save (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o : ℕ)
  (hcl : Cj (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
  (i : Fin (n + 1)) (b : Bool)
  (hnc : ∃ x y : Fin (n + 1) → Bool, f (Av x i b) ≠ f (Av y i b))
  (S : Finset ℕ) (hS : ∀ p ∈ S, RC n gs i b p) : Drop f i b S.card gs.length := by
 have hL : (FF n i b, ([] : List Gate)).1.length = n + 1 := FI n i b
 have hcount := Ds n (FF n i b, []) gs (Da _ gs hcl) S (by
  intro p hp
  obtain ⟨g, hg, a, ha, c, hc⟩ := hS p hp
  refine ⟨g, hg, a, ha, ?_, c, hc⟩
  rw [hL]
  exact (hcl p g hg).lt a ha)
 simp only [AT, zero_add] at hcount
 cases hst : stF n gs i b o with
 | const c =>
  exfalso
  obtain ⟨x, y, hxy⟩ := hnc
  exact hxy ((Fe hcl hev i b c hst x).trans (Fe hcl hev i b c hst y).symm)
 | wire j =>
  have hc : Cj n (passG n gs i b) :=
   CZ n (Bi fun _ : Fin n => false) (by simp) gs _ _
    (fun g hg => (Da _ gs hcl g hg).1) (Em n i b _) (by intro p g hp; simp at hp)
  have h2 := relabel_size (Fin.succAbove i) _ _ (Eg n (passG n gs i b) j hc)
  have e : (fun x : Fin (n + 1) → Bool => f (Av x i b))
    = fun x => vl (passG n gs i b) (x ∘ Fin.succAbove i) j := by
   funext x
   rw [FZ, ← hev, FC n gs hcl i b o j hst]
   rfl
  refine ⟨(passG n gs i b).length, hcount, ?_⟩
  rw [e]
  exact h2
section
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.save (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
  (hnc : ∃ x y : Fin (n + 1) → Bool, f (Av x i b) ≠ f (Av y i b))
  (S : Finset ℕ) (hS : ∀ p ∈ S, RC n gs i b p) : Drop f i b S.card gs.length :=
 Maj.Helpers.Readers.save n f gs o L.hcl L.hev i b hnc S hS
theorem Least.save2 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
  (hnc : ∃ x y : Fin (n + 1) → Bool, f (Av x i b) ≠ f (Av y i b))
  (p1 p2 : ℕ) (h12 : p1 ≠ p2) (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) :
  Drop f i b 2 gs.length := by
 have := L.save i b hnc {p1, p2} (by
  intro p hp
  simp only [Ap, Aq] at hp
  rcases hp with rfl | rfl <;> assumption)
 rwa [Finset.card_pair h12] at this
theorem Least.save3 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
  (hnc : ∃ x y : Fin (n + 1) → Bool, f (Av x i b) ≠ f (Av y i b))
  (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
  (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) :
  Drop f i b 3 gs.length := by
 have := L.save i b hnc {p1, p2, p3} (by
  intro p hp
  simp only [Ap, Aq] at hp
  rcases hp with rfl | rfl | rfl <;> assumption)
 rwa [Finset.card_eq_three.2 ⟨p1, p2, p3, h12, h13, h23, rfl⟩] at this
theorem Least.save4 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
  (hnc : ∃ x y : Fin (n + 1) → Bool, f (Av x i b) ≠ f (Av y i b))
  (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
  (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
  (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
  Drop f i b 4 gs.length := by
 have := L.save i b hnc {p1, p2, p3, p4} (by
  intro p hp
  simp only [Ap, Aq] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption)
 have hcard : ({p1, p2, p3, p4} : Finset ℕ).card = 4 := by
  rw [An (by simp [h12, h13, h14]),
   Finset.card_eq_three.2 ⟨p2, p3, p4, h23, h24, h34, rfl⟩]
 rwa [hcard] at this
theorem EP {gs : List Gate} {q : ℕ} {i : Fin (n + 1)} (b : Bool) (h : Reads gs q i) :
  RC n gs i b q := by
 obtain ⟨g, hg, hin⟩ := h
 exact ⟨g, hg, i, hin, b, Fy n gs i b⟩
theorem EQ {gs : List Gate} {q w : ℕ} {i : Fin (n + 1)} {b : Bool} (h : Reads gs q w)
  (hc : IsC n gs i b w) : RC n gs i b q := by
 obtain ⟨g, hg, hin⟩ := h
 obtain ⟨c, hc⟩ := hc
 exact ⟨g, hg, w, hin, c, hc⟩
theorem Least.read_dep (L : Least (n + 1) f gs o) (hnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y)
  (i : Fin (n + 1)) (q : ℕ) (hq : Reads gs q i) : Dep f i := by
 by_contra hnd
 have hnd' : ∀ x : Fin (n + 1) → Bool, f (Av x i (!x i)) = f x := by
  intro x
  by_contra h
  exact hnd ⟨x, h⟩
 have hfix : ∀ x : Fin (n + 1) → Bool, f (Av x i false) = f x := by
  intro x
  by_cases hx : x i = false
  · have e : Av x i false = x := by
     rw [← hx]
     exact Function.update_eq_self i x
    rw [e]
  · have e : (!x i) = false := by simpa using hx
    have := hnd' x
    rwa [e] at this
 have hnc' : ∃ x y : Fin (n + 1) → Bool,
    f (Av x i false) ≠ f (Av y i false) := by
  obtain ⟨x, y, h⟩ := hnc
  exact ⟨x, y, by rw [hfix, hfix]; exact h⟩
 obtain ⟨s', hs', hc⟩ := L.save i false hnc' {q} (by
  intro p hp
  rw [Aq] at hp
  subst hp
  exact EP false hq)
 rw [Ao] at hs'
 have e : (fun x : Fin (n + 1) → Bool => f (Av x i false)) = f := funext hfix
 rw [e] at hc
 have := L.lower hnc s' hc
 omega
theorem Least.next (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
  (hnc : ∃ x y : Fin (n + 1) → Bool, f (Av x i b) ≠ f (Av y i b))
  (p : ℕ) (hp : p < gs.length) (hc : IsC n gs i b (n + 1 + p)) :
  ∃ q, p < q ∧ Reads gs q (n + 1 + p) ∧ RC n gs i b q := by
 have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
  obtain ⟨x, y, h⟩ := hnc
  exact ⟨_, _, h⟩
 have ho : o ≠ n + 1 + p := by
  intro e
  obtain ⟨c, hc'⟩ := hc
  obtain ⟨x, y, hxy⟩ := hnc
  rw [← e] at hc'
  exact hxy ((Fe L.hcl L.hev i b c hc' x).trans (Fe L.hcl L.hev i b c hc' y).symm)
 obtain ⟨q, hpq, hr⟩ := L.live hfnc p hp ho
 exact ⟨q, hpq, hr, EQ hr hc⟩
end
end Maj.Helpers.Readers
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
theorem DX {k : ℕ} (gs : List Gate) (hcl : Cj k gs) (q : ℕ) (g : Gate)
   (hq : gs[q]? = some g) (a : ℕ) (ha : a ∈ g.inputs) :
   (g.op = GateOp.not ∧ g.inputs = [a] ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = !vl gs u a) ∨
   ∃ w, (g.inputs = [a, w] ∨ g.inputs = [w, a]) ∧
     ((g.op = GateOp.and ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = (vl gs u a && vl gs u w)) ∨
      (g.op = GateOp.or ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = (vl gs u a || vl gs u w))) := by
 rcases hcl q g hq with ⟨hop, j, _, hin⟩ | ⟨hop, j, j', _, _, hin⟩
 · left
   have e : a = j := by rw [hin] at ha; simpa using ha
   subst e
   exact ⟨hop, hin, fun u => Gk gs hcl u q g hq a hop hin⟩
 · right
   have e : a = j ∨ a = j' := by rw [hin] at ha; simpa using ha
   rcases e with e | e
   · subst e
     refine ⟨j', Ca hin, ?_⟩
     rcases hop with hop | hop
     · exact Ca ⟨hop, fun u => by rw [Gi gs hcl u q g hq, hop, hin]; simp [GateOp.eval]⟩
     · exact Cb ⟨hop, fun u => by rw [Gi gs hcl u q g hq, hop, hin]; simp [GateOp.eval]⟩
   · subst e
     refine ⟨j, Cb hin, ?_⟩
     rcases hop with hop | hop
     · refine Ca ⟨hop, fun u => ?_⟩
       rw [Gi gs hcl u q g hq, hop, hin]
       simp only [GateOp.eval, AX, AZ, List.all_cons, List.all_nil, id,
        Bool.and_true]
       exact Azz _ _
     · refine Cb ⟨hop, fun u => ?_⟩
       rw [Gi gs hcl u q g hq, hop, hin]
       simp only [GateOp.eval, AX, AZ, Az, AA, id,
        Ae]
       exact Ac _ _
section
variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.no_tri (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p q a : ℕ)
   (hpa : Reads gs p a) (hqa : Reads gs q a) (hqp : Reads gs q (m + p)) : False := by
 obtain ⟨gp, hgp, hap⟩ := hpa
 obtain ⟨gq, hgq, haq⟩ := hqa
 obtain ⟨gq', hgq', hpq⟩ := hqp
 have e : gq' = gq := by rw [hgq] at hgq'; exact (Option.some.inj hgq').symm
 subst e
 have hlt_a : a < m + p := (L.hcl p gp hgp).lt a hap
 have hlt_p : m + p < m + q := (L.hcl q gq' hgq).lt _ hpq
 have hqlen : q < gs.length := (List.getElem?_eq_some_iff.1 hgq).1
 rcases DX gs L.hcl q gq' hgq a haq with ⟨_, hin, _⟩ | ⟨w, hin, hq⟩
 · rw [hin] at hpq
   simp at hpq
   omega
 · have hw : w = m + p := by
     rcases hin with hin | hin <;> rw [hin] at hpq <;> simp at hpq <;> omega
   subst hw
   rcases DX gs L.hcl p gp hgp a hap with ⟨_, _, hp⟩ | ⟨w', _, hp⟩
   · rcases hq with ⟨_, hq⟩ | ⟨_, hq⟩
     · exact L.no_const hnc q hqlen false (fun u => by
       rw [hq u, hp u]; cases vl gs u a <;> rfl)
     · exact L.no_const hnc q hqlen true (fun u => by
       rw [hq u, hp u]; cases vl gs u a <;> rfl)
   · rcases hq with ⟨_, hq⟩ | ⟨_, hq⟩ <;> rcases hp with ⟨_, hp⟩ | ⟨_, hp⟩
     · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u => by
       rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
     · exact L.no_alias hnc q hqlen a (by omega) (fun u => by
       rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
     · exact L.no_alias hnc q hqlen a (by omega) (fun u => by
       rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
     · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u => by
       rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
end
section
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Et (hcl : Cj (n + 1) gs) (i : Fin (n + 1)) (p : ℕ) (gp : Gate)
   (hgp : gs[p]? = some gp) (hip : (i : ℕ) ∈ gp.inputs) (b : Bool)
   (h : gp.op = GateOp.not ∨ b = DK gp) : IsC n gs i b (n + 1 + p) := by
 rcases h with h | rfl
 · apply Fz n gs hcl i b p gp hgp
   intro a ha
   rcases hcl p gp hgp with ⟨_, j, _, hin⟩ | ⟨hop, _⟩
   · rw [hin] at ha hip
     simp at ha hip
     rw [ha, ← hip]
     exact ⟨b, Fy n gs i b⟩
   · rcases hop with hop | hop <;> rw [hop] at h <;> cases h
 · exact De n gs hcl i _ p gp hgp i hip (Fy n gs i _)
theorem Least.third (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
  (hnc : ∃ x y : Fin (n + 1) → Bool, f (Av x i b) ≠ f (Av y i b))
  (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i)
  (hc : IsC n gs i b (n + 1 + p)) : Drop f i b 3 gs.length := by
 have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
  obtain ⟨x, y, h⟩ := hnc
  exact ⟨_, _, h⟩
 obtain ⟨J, hJp, hJr, hJrc⟩ := L.next i b hnc p (EX hp) hc
 have hJq : J ≠ q := by
  rintro rfl
  exact L.no_tri hfnc p J i hp hq hJr
 exact L.save3 i b hnc p q J hpq (by omega) (Ne.symm hJq) (EP b hp) (EP b hq) hJrc
theorem Least.fourth (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
   (hnc : ∃ x y : Fin (n + 1) → Bool, f (Av x i b) ≠ f (Av y i b))
   (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i)
   (hcp : IsC n gs i b (n + 1 + p)) (hcq : IsC n gs i b (n + 1 + q)) :
   Drop f i b 4 gs.length := by
 have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
   obtain ⟨x, y, h⟩ := hnc
   exact ⟨_, _, h⟩
 obtain ⟨J1, h1p, h1r, h1rc⟩ := L.next i b hnc p (EX hp) hcp
 obtain ⟨J2, h2q, h2r, h2rc⟩ := L.next i b hnc q (EX hq) hcq
 have h1q : J1 ≠ q := by
   rintro rfl
   exact L.no_tri hfnc p J1 i hp hq h1r
 have h2p : J2 ≠ p := by
   rintro rfl
   exact L.no_tri hfnc q J2 i hq hp h2r
 by_cases h12 : J1 = J2
 · have h2r' : Reads gs J1 (n + 1 + q) := by rw [h12]; exact h2r
   have h2q' : q < J1 := by rw [h12]; exact h2q
   obtain ⟨gJ, hgJ, hinp⟩ := h1r
   obtain ⟨gJ', hgJ', hinq⟩ := h2r'
   have e : gJ' = gJ := DZ hgJ' hgJ rfl
   subst e
   have hcJ : IsC n gs i b (n + 1 + J1) := Fz n gs L.hcl i b J1 gJ' hgJ (fun a ha => by
    rcases FY (L.hcl J1 gJ' hgJ) (n + 1 + p) (n + 1 + q) a hinp hinq (by omega) ha
      with e | e
    · rw [e]; exact hcp
    · rw [e]; exact hcq)
   obtain ⟨K, hKJ, _, hKrc⟩ := L.next i b hnc J1 (List.getElem?_eq_some_iff.1 hgJ).1 hcJ
   exact L.save4 i b hnc p q J1 K hpq (by omega) (by omega) (Ne.symm h1q) (by omega) (by omega)
    (EP b hp) (EP b hq) h1rc hKrc
 · exact L.save4 i b hnc p q J1 J2 hpq (by omega) (Ne.symm h2p) (Ne.symm h1q) (by omega) h12
    (EP b hp) (EP b hq) h1rc h2rc
theorem Least.two_readers (L : Least (n + 1) f gs o) (i : Fin (n + 1))
   (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
     f (Av x i b) ≠ f (Av y i b))
   (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i) : Pays f i gs.length := by
 obtain ⟨gp, hgp, hip⟩ := hp
 obtain ⟨gq, hgq, hiq⟩ := hq
 have hp : Reads gs p i := ⟨gp, hgp, hip⟩
 have hq : Reads gs q i := ⟨gq, hgq, hiq⟩
 have cp := Et L.hcl i p gp hgp hip
 have cq := Et L.hcl i q gq hgq hiq
 by_cases hnp : gp.op = GateOp.not
 · exact Ca ⟨L.third i false (hnc false) p q hpq hp hq (cp false (Ca hnp)),
     L.third i true (hnc true) p q hpq hp hq (cp true (Ca hnp))⟩
 by_cases hnq : gq.op = GateOp.not
 · exact Ca ⟨L.third i false (hnc false) q p (Ne.symm hpq) hq hp (cq false (Ca hnq)),
     L.third i true (hnc true) q p (Ne.symm hpq) hq hp (cq true (Ca hnq))⟩
 by_cases hfb : DK gp = DK gq
 · cases hc : DK gp
   · exact Cb (Ca ⟨L.fourth i false (hnc false) p q hpq hp hq
       (cp false (Cb hc.symm)) (cq false (Cb (by rw [← hfb, hc]))),
       L.save2 i true (hnc true) p q hpq (EP true hp) (EP true hq)⟩)
   · exact Cb (Cb ⟨L.save2 i false (hnc false) p q hpq (EP false hp)
       (EP false hq), L.fourth i true (hnc true) p q hpq hp hq
       (cp true (Cb hc.symm)) (cq true (Cb (by rw [← hfb, hc])))⟩)
 · have key : ∀ b, Drop f i b 3 gs.length := by
     intro b
     by_cases hb : b = DK gp
     · exact L.third i b (hnc b) p q hpq hp hq (cp b (Cb hb))
     · have hb' : b = DK gq := by
        revert hb hfb
        cases b <;> cases DK gp <;> cases DK gq <;> simp
       exact L.third i b (hnc b) q p (Ne.symm hpq) hq hp (cq b (Cb hb'))
   exact Ca ⟨key false, key true⟩
theorem Least.not_two_readers (L : Least (n + 1) f gs o) (i : Fin (n + 1))
  (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
   f (Av x i b) ≠ f (Av y i b))
  (r : ℕ) (g : Gate) (hr : gs[r]? = some g) (hop : g.op = GateOp.not)
  (hin : (i : ℕ) ∈ g.inputs) (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p (n + 1 + r))
  (hq : Reads gs q (n + 1 + r)) : Drop f i false 3 gs.length ∧ Drop f i true 3 gs.length := by
 have key : ∀ b, Drop f i b 3 gs.length := by
  intro b
  have hc := Et L.hcl i r g hr hin b (Ca hop)
  have hpr := EY L.hcl hp
  have hqr := EY L.hcl hq
  exact L.save3 i b (hnc b) r p q (by omega) (by omega) hpq (EP b ⟨g, hr, hin⟩)
   (EQ hp hc) (EQ hq hc)
 exact ⟨key false, key true⟩
end
end Maj.Helpers.Readers
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
theorem Ez {m : ℕ} {f : (Fin m → Bool) → Bool} (hnc : Cp f) (v : Fin m) (c : Bool)
  (h : ∀ u, f u = xor (u v) c) : False := by
 have hd : Dep f v := ⟨fun _ => false, by rw [h, h]; cases c <;> simp⟩
 obtain ⟨x, y, hxy⟩ := hnc v hd false
 apply hxy
 rw [h, h]
 simp
theorem Fi {m : ℕ} (x : Fin m → Bool) {p q : Fin m} (h : p ≠ q) (a b : Bool) :
  set2 x p a q b p = a := by
 simp [set2, Ax h]
theorem Fj {m : ℕ} (x : Fin m → Bool) (p q : Fin m) (a b : Bool) :
  set2 x p a q b q = b := by
 simp [set2]
theorem Fh {m : ℕ} (x : Fin m → Bool) (p q : Fin m) (a b : Bool) (i : Fin m) (hp : i ≠ p)
  (hq : i ≠ q) : set2 x p a q b i = x i := by
 simp [set2, Ax hp, Ax hq]
section
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.not_input (L : Least (n + 1) f gs o) (hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y)
   (t : ℕ) (ht : ∀ r < t, ∀ g, gs[r]? = some g → g.op = GateOp.not) (r : ℕ) (hr : r < t)
   (g : Gate) (hg : gs[r]? = some g) : ∃ v : Fin (n + 1), g.inputs = [(v : ℕ)] := by
 rcases L.hcl r g hg with ⟨hop, j, hj, hin⟩ | ⟨hop, _⟩
 · by_cases hjn : j < n + 1
   · exact ⟨⟨j, hjn⟩, hin⟩
   · exfalso
     obtain ⟨r', rfl⟩ : ∃ r', j = n + 1 + r' := ⟨j - (n + 1), by omega⟩
     have hrl : r < gs.length := (List.getElem?_eq_some_iff.1 hg).1
     obtain ⟨g', hg'⟩ : ∃ g', gs[r']? = some g' :=
       ⟨gs[r'], AM (by omega)⟩
     have hop' := ht r' (by omega) g' hg'
     rcases L.hcl r' g' hg' with ⟨_, j', hj', hin'⟩ | ⟨hop2, _⟩
     · exact L.no_alias hfnc r hrl j' (by omega) (fun u => by
        rw [Gk gs L.hcl u r g hg _ hop hin, Gk gs L.hcl u r' g' hg' _ hop' hin']
        simp)
     · rcases hop2 with h | h <;> rw [h] at hop' <;> cases hop'
 · rcases hop with h | h <;> rw [ht r hr g hg] at h <;> cases h
theorem Least.lit_wire (L : Least (n + 1) f gs o) (hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y)
   (t : ℕ) (ht : ∀ r < t, ∀ g, gs[r]? = some g → g.op = GateOp.not) (w : ℕ)
   (hw : w < n + 1 + t) (hwl : w < n + 1 + gs.length) :
   ∃ (v : Fin (n + 1)) (c : Bool), (∀ u, vl gs u w = xor (u v) c) ∧
    (w = v ∨ ∃ r g, r < t ∧ w = n + 1 + r ∧ gs[r]? = some g ∧ g.op = GateOp.not ∧
     g.inputs = [(v : ℕ)]) := by
 by_cases hwn : w < n + 1
 · exact ⟨⟨w, hwn⟩, false, fun u => by rw [Gj gs u w hwn]; simp, Ca rfl⟩
 · obtain ⟨r, rfl⟩ : ∃ r, w = n + 1 + r := ⟨w - (n + 1), by omega⟩
   obtain ⟨g, hg⟩ : ∃ g, gs[r]? = some g := ⟨gs[r], AM (by omega)⟩
   have hop := ht r (by omega) g hg
   obtain ⟨v, hin⟩ := L.not_input hfnc t ht r (by omega) g hg
   exact ⟨v, true, fun u => by
    rw [Gk gs L.hcl u r g hg _ hop hin, Gj gs u v v.isLt]; simp,
    Cb ⟨r, g, by omega, rfl, hg, hop, hin⟩⟩
theorem Least.funnel (L : Least (n + 1) f gs o) (hdep : ∃ p, Dep f p) (hnc : Cp f)
   (h1 : ∀ (i : Fin (n + 1)) (p q : ℕ), Reads gs p i → Reads gs q i → p = q)
   (h2 : ∀ (i : Fin (n + 1)) (r : ℕ) (g : Gate), gs[r]? = some g → g.op = GateOp.not →
     (i : ℕ) ∈ g.inputs → ∀ p q : ℕ, Reads gs p (n + 1 + r) → Reads gs q (n + 1 + r) → p = q) :
   ∃ p q : Fin (n + 1), p ≠ q ∧ Dep f p ∧ Dep f q ∧ Co f p q := by
 classical
 have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
   obtain ⟨p, hp⟩ := hdep
   exact Di hp
 by_cases hex : ∃ (t : ℕ) (g : Gate), gs[t]? = some g ∧ g.op ≠ GateOp.not
 swap
 · exfalso
   push Not at hex
   have ht : ∀ r < gs.length, ∀ g, gs[r]? = some g → g.op = GateOp.not :=
     fun r _ g hg => hex r g hg
   by_cases hol : o < n + 1 + gs.length
   · obtain ⟨v, c, hv, _⟩ := L.lit_wire hfnc gs.length ht o hol hol
     exact Ez hnc v c (fun u => by rw [← L.hev, hv])
   · obtain ⟨x, y, hxy⟩ := hfnc
     apply hxy
     rw [← L.hev, ← L.hev, Ge gs x o (by omega), Ge gs y o (by omega)]
 obtain ⟨g, hg, hgop⟩ := BD hex
 set t := Nat.find hex with htdef
 have ht : ∀ r < t, ∀ g', gs[r]? = some g' → g'.op = GateOp.not := by
   intro r hr g' hg'
   by_contra hne
   exact Nat.find_min hex hr ⟨g', hg', hne⟩
 have htl : t < gs.length := (List.getElem?_eq_some_iff.1 hg).1
 rcases L.hcl t g hg with ⟨hop, _⟩ | ⟨hop, j, k, hj, hk, hin⟩
 · exact absurd hop hgop
 obtain ⟨vj, cj, hvj, hsj⟩ := L.lit_wire hfnc t ht j hj (by omega)
 obtain ⟨vk, ck, hvk, hsk⟩ := L.lit_wire hfnc t ht k hk (by omega)
 have hRj : Reads gs t j := ⟨g, hg, by rw [hin]; simp⟩
 have hRk : Reads gs t k := ⟨g, hg, by rw [hin]; simp⟩
 have hRv : ∀ (w : ℕ) (v : Fin (n + 1)), Reads gs t w →
     (w = v ∨ ∃ r g', r < t ∧ w = n + 1 + r ∧ gs[r]? = some g' ∧ g'.op = GateOp.not ∧
       g'.inputs = [(v : ℕ)]) → ∃ r, Reads gs r v := by
   intro w v hw hs
   rcases hs with e | ⟨r, g', _, _, hg', _, hin'⟩
   · exact ⟨t, by rw [← e]; exact hw⟩
   · exact ⟨r, g', hg', by rw [hin']; simp⟩
 have hopnd : ∀ (w : ℕ) (v : Fin (n + 1)), Reads gs t w →
     (w = v ∨ ∃ r g', r < t ∧ w = n + 1 + r ∧ gs[r]? = some g' ∧ g'.op = GateOp.not ∧
       g'.inputs = [(v : ℕ)]) →
     ∀ p' a, (a = (v : ℕ) ∨ a = w) → Reads gs p' a → n + 1 + p' ≠ w → p' = t := by
   intro w v hw hs p' a ha hr hne
   rcases hs with e | ⟨r, g', _, er, hg', hop', hin'⟩
   · have ha' : a = v := by
       rcases ha with ha | ha
       · exact ha
       · rw [ha, e]
     rw [ha'] at hr
     exact h1 v p' t hr (by rw [← e]; exact hw)
   · have hrv : Reads gs r v := ⟨g', hg', by rw [hin']; simp⟩
     rcases ha with ha | ha
     · rw [ha] at hr
       have := h1 v p' r hr hrv
       exact (hne (by rw [this, er])).elim
     · rw [ha, er] at hr
       rw [er] at hw
       exact h2 v r g' hg' hop' (by rw [hin']; simp) p' t hr hw
 have hvjk : vj ≠ vk := by
   intro e
   have hjk : j ≠ k := by
     intro e'
     subst e'
     exact L.no_alias hfnc t htl j hj (fun u => by
       rw [Gi gs L.hcl u t g hg, hin]
       rcases hop with h | h <;> rw [h] <;> simp [GateOp.eval])
   rcases hsj with ej | ⟨r1, g1, hr1, ej, hg1, hop1, hin1⟩ <;>
     rcases hsk with ek | ⟨r2, g2, hr2, ek, hg2, hop2, hin2⟩
   · exact hjk (by rw [ej, ek, e])
   · have := h1 vj t r2 (by rw [← ej]; exact hRj) ⟨g2, hg2, by rw [hin2, ← e]; simp⟩
     omega
   · have := h1 vk t r1 (by rw [← ek]; exact hRk) ⟨g1, hg1, by rw [hin1, e]; simp⟩
     omega
   · have := h1 vj r1 r2 ⟨g1, hg1, by rw [hin1]; simp⟩ ⟨g2, hg2, by rw [hin2, ← e]; simp⟩
     exact hjk (by rw [ej, ek, this])
 obtain ⟨rj, hrj⟩ := hRv j vj hRj hsj
 obtain ⟨rk, hrk⟩ := hRv k vk hRk hsk
 have hdj := L.read_dep hfnc vj rj hrj
 have hdk := L.read_dep hfnc vk rk hrk
 have KC : ∀ u u' : Fin (n + 1) → Bool, (∀ i, i ≠ vj → i ≠ vk → u i = u' i) →
     vl gs u (n + 1 + t) = vl gs u' (n + 1 + t) → f u = f u' := by
   intro u u' hagr hgv
   rw [← L.hev, ← L.hev]
   refine CD gs L.hcl u u' (fun a => a = (vj : ℕ) ∨ a = (vk : ℕ) ∨ a = j ∨ a = k) (o + 1)
     ?_ ?_ o (by omega) ?_
   · intro a ha hBa
     have hBa' : ¬ (a = (vj : ℕ) ∨ a = (vk : ℕ) ∨ a = j ∨ a = k) := hBa
     rw [Gj gs u a ha, Gj gs u' a ha]
     apply hagr
     · intro e
       exact hBa' (Ca (congrArg Am e))
     · intro e
       exact hBa' (Cb (Ca (congrArg Am e)))
   · intro p' g' hp' _ hB' hr _
     have hB'' : ¬ (n + 1 + p' = (vj : ℕ) ∨ n + 1 + p' = (vk : ℕ) ∨ n + 1 + p' = j ∨
         n + 1 + p' = k) := hB'
     obtain ⟨a, ha, hBa⟩ := hr
     have hBa' : a = (vj : ℕ) ∨ a = (vk : ℕ) ∨ a = j ∨ a = k := hBa
     have hR : Reads gs p' a := ⟨g', hp', ha⟩
     have hpt : p' = t := by
       rcases hBa' with e | e | e | e
       · exact hopnd j vj hRj hsj p' a (Ca e) hR
          (fun e' => hB'' (Cb (Cb (Ca e'))))
       · exact hopnd k vk hRk hsk p' a (Ca e) hR
          (fun e' => hB'' (Cb (Cb (Cb e'))))
       · exact hopnd j vj hRj hsj p' a (Cb e) hR
          (fun e' => hB'' (Cb (Cb (Ca e'))))
       · exact hopnd k vk hRk hsk p' a (Cb e) hR
          (fun e' => hB'' (Cb (Cb (Cb e'))))
     rw [hpt]
     exact hgv
   · intro hB
     have hB' : o = (vj : ℕ) ∨ o = (vk : ℕ) ∨ o = j ∨ o = k := hB
     rcases hB' with e | e | e | e
     · exact Ez hnc vj false (fun x => by
         rw [← L.hev, e, Gj gs x vj vj.isLt]; simp)
     · exact Ez hnc vk false (fun x => by
         rw [← L.hev, e, Gj gs x vk vk.isLt]; simp)
     · exact Ez hnc vj cj (fun x => by rw [← L.hev, e, hvj])
     · exact Ez hnc vk ck (fun x => by rw [← L.hev, e, hvk])
 have hag : ∀ (x : Fin (n + 1) → Bool) (a b a' b' : Bool), ∀ i, i ≠ vj → i ≠ vk →
     set2 x vj a vk b i = set2 x vj a' vk b' i := by
   intro x a b a' b' i e1 e2
   rw [Fh x vj vk a b i e1 e2, Fh x vj vk a' b' i e1 e2]
 have hval : ∀ (x : Fin (n + 1) → Bool) (a b : Bool),
     vl gs (set2 x vj a vk b) (n + 1 + t) = g.op.eval [xor a cj, xor b ck] := by
   intro x a b
   rw [Gi gs L.hcl _ t g hg, hin]
   simp only [AX, AZ]
   rw [hvj, hvk, Fi x hvjk, Fj x]
 refine ⟨vj, vk, hvjk, hdj, hdk, ?_⟩
 rcases hop with hop | hop
 · refine ⟨!cj, !ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
     rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl
 · refine ⟨cj, ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
     rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl
end
end Maj.Helpers.Readers
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
end Maj.Helpers.Readers
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
def rd (N p a w : ℕ) : ℕ := if w < N + p then w else if w = N + p then a else w - 1
def rdel (N p a : ℕ) (gs : List Gate) : List Gate :=
 gs.take p ++ (gs.drop (p + 1)).map fun g => ⟨g.op, g.inputs.map (rd N p a)⟩
def CC (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (j : ℕ) : Prop :=
 ∃ g, gs[j]? = some g ∧ (g.op = GateOp.not ∨
  (g.op = GateOp.or ∧ ∀ x : Fin N → Bool, vl gs x (N + j) = true → F x = true))
def CB (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (t : ℕ) : Prop :=
 t ≤ gs.length ∧ ∀ j, gs.length ≤ j + t → j < gs.length → CC N F gs j
def Cv : Prop :=
 ∀ (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (o p l h : ℕ) (g : Gate),
  Least N F gs o → (∃ x y : Fin N → Bool, F x ≠ F y) →
  gs[p]? = some g → g.op = GateOp.or → (g.inputs = [l, h] ∨ g.inputs = [h, l]) →
  (∀ x : Fin N → Bool, vl gs x h = true → F x = true) →
  Least N F (rdel N p l gs ++ [⟨GateOp.or, [rd N p l o, h]⟩]) (N + (gs.length - 1)) ∧
  (¬ CC N F gs p → ∀ t, CB N F gs t →
   CB N F (rdel N p l gs ++ [⟨GateOp.or, [rd N p l o, h]⟩]) (t + 1))
def Cz : Prop :=
 ∀ (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (o p p' l q h : ℕ) (g g' : Gate),
  Least N F gs o → (∃ x y : Fin N → Bool, F x ≠ F y) → p < p' →
  gs[p]? = some g → g.op = GateOp.and → (g.inputs = [l, h] ∨ g.inputs = [h, l]) →
  gs[p']? = some g' → g'.op = GateOp.and → (g'.inputs = [q, h] ∨ g'.inputs = [h, q]) →
  (∀ x : Fin N → Bool, vl gs x h = false → F x = true) →
  ∃ (gs' : List Gate) (o' : ℕ), Least N F gs' o' ∧
   ∀ t, CB N F gs t → CB N F gs' (t + 2)
def Cs : Prop :=
 ∀ (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (o h : ℕ) (T : Finset ℕ),
  Cj N gs → (∀ x : Fin N → Bool, vl gs x o = F x) → (∃ x y : Fin N → Bool, F x ≠ F y) →
  (∀ x : Fin N → Bool, vl gs x h = false → F x = true) →
  (∀ t ∈ T, Reads gs t h ∨ ∃ (r : ℕ) (g : Gate), gs[r]? = some g ∧
   (g.op = GateOp.or ∨ g.op = GateOp.not) ∧ Reads gs r h ∧ Reads gs t (N + r)) →
  ∃ (gs' : List Gate) (o' : ℕ), Cj N gs' ∧ (∀ x : Fin N → Bool, vl gs' x o' = F x) ∧
   gs'.length + T.card ≤ gs.length + 2
def zeroOn {N : ℕ} (D : Finset (Fin N)) (x : Fin N → Bool) : Fin N → Bool :=
 fun i => if i ∈ D then false else x i
structure DeepHyp {N : ℕ} (F : (Fin N → Bool) → Bool) (D : Finset (Fin N)) : Prop where
 nc : ∀ y ∈ D, ∀ b : Bool, ∃ x x' : Fin N → Bool,
  F (Av x y b) ≠ F (Av x' y b)
 nf : ∀ y ∈ D, ∀ y' ∈ D, y ≠ y' → ¬ Co F y y'
 win : ∀ y ∈ D, ∀ x : Fin N → Bool, F (zeroOn D x) = false →
  ∃ x' : Fin N → Bool, (∀ i, i ∉ D → x' i = x i) ∧ x' y = false ∧ F x' = false ∧
   F (Av x' y true) = true
 mono : ∀ x : Fin N → Bool, F (zeroOn D x) = true → F x = true
 zero : F (fun _ => false) = false
def IsLit (N : ℕ) (gs : List Gate) (y : Fin N) (l : ℕ) : Prop :=
 l = (y : ℕ) ∨ ∃ pn, l = N + pn ∧ gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩
def DFree {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) (h : ℕ) : Prop :=
 ∀ y ∈ D, y ∉ (FU gs (Ej N)).getD h ∅
def Cm {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) : Prop :=
 (∀ y ∈ D, ∀ p q : ℕ, Reads gs p (y : ℕ) → Reads gs q (y : ℕ) → p = q) ∧
 (∀ y ∈ D, ∀ pn : ℕ, gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩ →
  ∀ p q : ℕ, Reads gs p (N + pn) → Reads gs q (N + pn) → p = q)
def Front {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) (p : ℕ) (g : Gate) (y : Fin N)
  (l h : ℕ) : Prop :=
 gs[p]? = some g ∧ (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
  (g.inputs = [l, h] ∨ g.inputs = [h, l]) ∧ y ∈ D ∧ IsLit N gs y l ∧ DFree D gs h
def Cu : Prop :=
 ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (gs : List Gate)
  (o : ℕ), DeepHyp F D → D.Nonempty → Least (n + 1) F gs o → Cm D gs →
  ∃ (p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ), Front D gs p g y l h ∧ o ≠ n + 1 + p
def Cy : Prop :=
 ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (gs : List Gate)
  (o p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ),
  DeepHyp F D → Least (n + 1) F gs o → Cm D gs → Front D gs p g y l h →
  (g.op = GateOp.or → ∀ x : Fin (n + 1) → Bool, vl gs x h = true → F x = true) ∧
  (g.op = GateOp.and →
   (∀ x : Fin (n + 1) → Bool, vl gs x h = false → F x = true) ∧ n + 1 ≤ h)
def Cx : Prop :=
 ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (gs : List Gate)
  (o p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ),
  DeepHyp F D → Least (n + 1) F gs o → Cm D gs → Front D gs p g y l h →
  g.op = GateOp.and → (∃ r, r ≠ p ∧ Reads gs r h) →
  ∃ (r : ℕ) (g' : Gate) (q : ℕ), r ≠ p ∧ gs[r]? = some g' ∧ g'.op = GateOp.and ∧
   (g'.inputs = [q, h] ∨ g'.inputs = [h, q]) ∧
   ∀ t, Reads gs t h → t = p ∨ t = r
def Cr : Prop :=
 ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o p ph l : ℕ) (g : Gate)
  (y : Fin (n + 1)),
  Least (n + 1) F gs o →
  (∀ b : Bool, ∃ x x' : Fin (n + 1) → Bool,
   F (Av x y b) ≠ F (Av x' y b)) →
  Dep F y → gs[p]? = some g → g.op = GateOp.and →
  (g.inputs = [l, n + 1 + ph] ∨ g.inputs = [n + 1 + ph, l]) → IsLit (n + 1) gs y l →
  ph < gs.length → (∀ t, Reads gs t (n + 1 + ph) → t = p) →
  o ≠ n + 1 + p → o ≠ n + 1 + ph →
  (l = (y : ℕ) → Drop F y false 3 gs.length) ∧
  (l ≠ (y : ℕ) → Drop F y true 4 gs.length)
def Ct : Prop :=
 ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (s : ℕ),
  DeepHyp F D → D.Nonempty → Aa (n + 1) F s →
  ∃ (gs : List Gate) (o : ℕ), Least (n + 1) F gs o ∧ gs.length ≤ s ∧
   (¬ Cm D gs ∨
    ∃ (p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ), Front D gs p g y l h ∧
     g.op = GateOp.and ∧ n + 1 ≤ h ∧ o ≠ n + 1 + p ∧ ∀ t, Reads gs t h → t = p)
def Cw : Prop :=
 ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (s : ℕ),
  DeepHyp F D → D.Nonempty → Aa (n + 1) F s →
  ∃ y ∈ D,
   (∃ s' : ℕ, s' + 3 ≤ s ∧
    Aa (n + 1) (fun x => F (Av x y false)) s') ∨
   (∃ s' : ℕ, s' + 4 ≤ s ∧
    Aa (n + 1) (fun x => F (Av x y true)) s')
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem EV (N p a : ℕ) (gs : List Gate) (hp : p < gs.length) :
  (rdel N p a gs).length + 1 = gs.length := by
 simp [rdel]; omega
theorem EU (N p a : ℕ) (gs : List Gate) (hp : p < gs.length) (j : ℕ) (hj : j < p) :
  (rdel N p a gs)[j]? = gs[j]? := by
 unfold rdel
 rw [AJ (by simp; omega), List.getElem?_take_of_lt hj]
theorem ET (N p a : ℕ) (gs : List Gate) (hp : p < gs.length) (j : ℕ) (hj : p ≤ j) :
  (rdel N p a gs)[j]? =
   (gs[j + 1]?).map fun g => (⟨g.op, g.inputs.map (rd N p a)⟩ : Gate) := by
 unfold rdel
 rw [AK (by simp; omega)]
 simp only [AV, List.getElem?_map, AL]
 congr 2
 omega
theorem Gd {N : ℕ} (gs gs' : List Gate) (x : Fin N → Bool) (w : ℕ)
  (hw : w < N + gs.length) : vl (gs ++ gs') x w = vl gs x w := by
 unfold vl
 rw [Go, Ef _ _ w (by rw [Ey]; simp; omega)]
theorem rd_lt (N p a w : ℕ) (hw : w < N + p) : rd N p a w = w := by
 simp [rd, hw]
theorem rd_eq (N p a : ℕ) : rd N p a (N + p) = a := by
 simp [rd]
theorem rd_gt (N p a w : ℕ) (hw : N + p < w) : rd N p a w = w - 1 := by
 unfold rd
 split_ifs <;> omega
theorem ES (N p a : ℕ) (gs : List Gate) (hcl : Cj N gs) (hp : p < gs.length)
   (ha : a < N + p) : Cj N (rdel N p a gs) := by
 intro j g hj
 by_cases hjp : j < p
 · rw [EU N p a gs hp j hjp] at hj
   exact hcl j g hj
 · rw [ET N p a gs hp j (by omega)] at hj
   obtain ⟨g0, hg0, rfl⟩ := Option.map_eq_some_iff.1 hj
   have hc := hcl (j + 1) g0 hg0
   have hmap : ∀ i, i < N + (j + 1) → rd N p a i < N + j := by
     intro i hi
     unfold rd
     split_ifs <;> omega
   rcases hc with ⟨h1, i, hi, h2⟩ | ⟨h1, i, k, hi, hk, h2⟩
   · exact Ca ⟨h1, rd N p a i, hmap i hi, by simp [h2]⟩
   · exact Cb ⟨h1, rd N p a i, rd N p a k, hmap i hi, hmap k hk, by simp [h2]⟩
theorem EW (N p a : ℕ) (gs : List Gate) (hcl : Cj N gs) (hp : p < gs.length)
  (ha : a < N + p) (x : Fin N → Bool) :
  ∀ w : ℕ, w < N + p → vl (rdel N p a gs) x w = vl gs x w := by
 have hcl' := ES N p a gs hcl hp ha
 intro w
 induction w using BN with
 | _ w ih =>
  intro hw
  by_cases hwN : w < N
  · rw [Gj _ x w hwN, Gj _ x w hwN]
  · obtain ⟨j, rfl⟩ : ∃ j, w = N + j := ⟨w - N, by omega⟩
    have hj : j < p := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[j]? = some g := ⟨gs[j], AM (by omega)⟩
    have hg' : (rdel N p a gs)[j]? = some g := by rw [EU N p a gs hp j hj, hg]
    rw [Gi _ hcl' x j g hg', Gi _ hcl x j g hg]
    congr 1
    apply AW
    intro i hi
    exact ih i ((hcl j g hg).lt i hi) (by have := (hcl j g hg).lt i hi; omega)
theorem ER (N p a : ℕ) (gs : List Gate) (hcl : Cj N gs) (hp : p < gs.length)
  (ha : a < N + p) (x : Fin N → Bool) (hx : vl gs x (N + p) = vl gs x a) :
  ∀ w : ℕ, vl (rdel N p a gs) x (rd N p a w) = vl gs x w := by
 have hcl' := ES N p a gs hcl hp ha
 have hlen := EV N p a gs hp
 intro w
 induction w using BN with
 | _ w ih =>
  rcases lt_trichotomy w (N + p) with hw | rfl | hw
  · rw [rd_lt N p a w hw]
    exact EW N p a gs hcl hp ha x w hw
  · rw [rd_eq, hx]
    exact EW N p a gs hcl hp ha x a ha
  · rw [rd_gt N p a w hw]
    obtain ⟨j, rfl⟩ : ∃ j, w = N + (j + 1) := ⟨w - N - 1, by omega⟩
    have e : N + (j + 1) - 1 = N + j := by omega
    rw [e]
    by_cases hjl : j + 1 < gs.length
    · obtain ⟨g, hg⟩ : ∃ g, gs[j + 1]? = some g := ⟨gs[j + 1], AM hjl⟩
      have hg' : (rdel N p a gs)[j]? = some ⟨g.op, g.inputs.map (rd N p a)⟩ := by
       rw [ET N p a gs hp j (by omega), hg]; rfl
      rw [Gi _ hcl' x j _ hg', Gi _ hcl x (j + 1) g hg]
      simp only [AY]
      congr 1
      apply AW
      intro i hi
      exact ih i ((hcl (j + 1) g hg).lt i hi)
    · rw [Ge _ x _ (by omega), Ge _ x _ (by omega)]
theorem CB.zero (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) : CB N F gs 0 :=
 ⟨Nat.zero_le _, fun j h1 h2 => absurd h2 (by omega)⟩
theorem CB.mono {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {t t' : ℕ}
  (h : CB N F gs t) (ht : t' ≤ t) : CB N F gs t' :=
 ⟨le_trans ht h.1, fun j h1 h2 => h.2 j (by omega) h2⟩
theorem CB.le {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {t : ℕ}
 (h : CB N F gs t) : t ≤ gs.length := h.1
theorem CB.lt_of_not {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {t p : ℕ}
  (h : CB N F gs t) (hp : p < gs.length) (hn : ¬ CC N F gs p) : p + t < gs.length := by
 by_contra hc
 exact hn (h.2 p (by omega) hp)
theorem FW (N : ℕ) (F : (Fin N → Bool) → Bool) (gs new : List Gate) (p a t : ℕ)
   (S : (Fin N → Bool) → Prop) (hcl : Cj N gs) (hp : p < gs.length) (ha : a < N + p)
   (ht : CB N F gs t) (hpt : p + t < gs.length)
   (hS : ∀ x, S x → vl gs x (N + p) = vl gs x a) (hF : ∀ x, ¬ S x → F x = true)
   (hnew : ∀ i, i < new.length → CC N F (rdel N p a gs ++ new) (gs.length - 1 + i)) :
   CB N F (rdel N p a gs ++ new) (t + new.length) := by
 have hlen := EV N p a gs hp
 have hl' : (rdel N p a gs ++ new).length = gs.length - 1 + new.length := by
   simp; omega
 refine ⟨by rw [hl']; omega, ?_⟩
 intro j h1 h2
 rw [hl'] at h1 h2
 by_cases hj : gs.length - 1 ≤ j
 · have := hnew (j - (gs.length - 1)) (by omega)
   rwa [show gs.length - 1 + (j - (gs.length - 1)) = j by omega] at this
 · have hok := ht.2 (j + 1) (by omega) (by omega)
   obtain ⟨g, hg, hop⟩ := hok
   have hj' : (rdel N p a gs ++ new)[j]? = some ⟨g.op, g.inputs.map (rd N p a)⟩ := by
     rw [AJ (by omega), ET N p a gs hp j (by omega), hg]; rfl
   refine ⟨_, hj', ?_⟩
   rcases hop with hop | ⟨hop, hbel⟩
   · exact Ca hop
   · refine Cb ⟨hop, fun x hx => ?_⟩
     by_cases hSx : S x
     · apply hbel x
       rw [← ER N p a gs hcl hp ha x (hS x hSx) (N + (j + 1)),
        rd_gt N p a _ (by omega), show N + (j + 1) - 1 = N + j by omega,
        ← Gd (rdel N p a gs) new x (N + j) (by omega)]
       exact hx
     · exact hF x hSx
theorem Ew {N : ℕ} {F : (Fin N → Bool) → Bool} {gs gs0 : List Gate} {o o0 : ℕ}
  (h0 : Least N F gs0 o0) (hcl : Cj N gs) (hev : ∀ x, vl gs x o = F x)
  (hle : gs.length ≤ gs0.length) : Least N F gs o :=
 ⟨hcl, hev, fun gs' o' hc he => le_trans hle (h0.hmin gs' o' hc he)⟩
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem Dg {N : ℕ} {F : (Fin N → Bool) → Bool} {D : Finset (Fin N)}
  (hD : DeepHyp F D) (hne : D.Nonempty) : ∃ x y : Fin N → Bool, F x ≠ F y := by
 obtain ⟨y, hy⟩ := hne
 obtain ⟨x, x', h⟩ := hD.nc y hy false
 exact ⟨_, _, h⟩
theorem Df {N : ℕ} {F : (Fin N → Bool) → Bool} {D : Finset (Fin N)}
  (hD : DeepHyp F D) {y : Fin N} (hy : y ∈ D) : Dep F y := by
 have h0 : F (zeroOn D (fun _ => false)) = false := by
  have : zeroOn D (fun _ : Fin N => false) = fun _ => false := by
   funext i; simp [zeroOn]
  rw [this]; exact hD.zero
 obtain ⟨x', -, hx'y, hF, hF'⟩ := hD.win y hy _ h0
 refine ⟨x', ?_⟩
 rw [hx'y, hF, show (!false) = true from rfl, hF']
 simp
theorem Ev {N : ℕ} {F : (Fin N → Bool) → Bool} {gs gs' : List Gate} {o o' : ℕ}
  (L : Least N F gs o) (L' : Least N F gs' o') : gs.length = gs'.length :=
 le_antisymm (L.hmin gs' o' L'.hcl L'.hev) (L'.hmin gs o L.hcl L.hev)
theorem Gf {N : ℕ} (gs : List Gate) (hcl : Cj N gs) (x : Fin N → Bool) (p l h : ℕ)
  (g : Gate) (hg : gs[p]? = some g) (hin : g.inputs = [l, h] ∨ g.inputs = [h, l]) :
  (g.op = GateOp.or → vl gs x (N + p) = (vl gs x l || vl gs x h)) ∧
  (g.op = GateOp.and → vl gs x (N + p) = (vl gs x l && vl gs x h)) := by
 rw [Gi gs hcl x p g hg]
 constructor <;> intro hop <;> rw [hop] <;>
  rcases hin with e | e <;> rw [e] <;> simp [GateOp.eval, Ac, Azz]
theorem EG {n : ℕ} {F : (Fin (n + 1) → Bool) → Bool} {D : Finset (Fin (n + 1))}
   {gs : List Gate} {o p : ℕ} {g : Gate} {y : Fin (n + 1)} {l h : ℕ}
   (hD : DeepHyp F D) (L : Least (n + 1) F gs o) (hf : Front D gs p g y l h)
   (hop : g.op = GateOp.or) : ¬ CC (n + 1) F gs p := by
 obtain ⟨hg, -, hin, hy, hlit, -⟩ := hf
 rintro ⟨g', hg', hop' | ⟨-, hbel⟩⟩
 · rw [hg] at hg'; cases hg'; rw [hop] at hop'; cases hop'
 · rw [hg] at hg'; cases hg'
   have key : ∀ b : Bool, (∀ x : Fin (n + 1) → Bool, x y = b → vl gs x l = true) → False := by
     intro b hb
     obtain ⟨x, x', hne⟩ := hD.nc y hy b
     have : ∀ z : Fin (n + 1) → Bool, F (Av z y b) = true := by
      intro z
      apply hbel
      rw [(Gf gs L.hcl _ p l h g hg hin).1 hop, hb _ (by simp)]
      rfl
     exact hne (by rw [this, this])
   rcases hlit with rfl | ⟨pn, rfl, hpn⟩
   · apply key true
     intro x hx
     rw [Gj gs x y y.isLt]
     simpa using hx
   · apply key false
     intro x hx
     rw [Gk gs L.hcl x pn _ hpn y rfl rfl, Gj gs x y y.isLt]
     simpa using hx
theorem FM (hLift : Cv) (hX : Cz) (hFront : Cu) (hWin : Cy)
   (hTwo : Cx) : Ct := by
 classical
 intro n F D s hD hne hs
 have hnc := Dg hD hne
 obtain ⟨gs0, o0, L0, hl0⟩ := DF (n + 1) F s hnc hs
 let P : ℕ → Prop := fun t => ∃ (gs : List Gate) (o : ℕ), Least (n + 1) F gs o ∧
   CB (n + 1) F gs t
 have hP0 : P 0 := ⟨gs0, o0, L0, CB.zero _ _ _⟩
 have hbound : ∀ t, P t → t ≤ gs0.length := by
   rintro t ⟨gs, o, L, ht⟩
   exact (Ev L L0) ▸ ht.le
 set M := Nat.findGreatest P gs0.length with hM
 obtain ⟨gs, o, L, ht⟩ : P M := Nat.findGreatest_spec (Nat.zero_le _) hP0
 have hmax : ∀ t, P t → t ≤ M := fun t h => Nat.le_findGreatest (hbound t h) h
 refine ⟨gs, o, L, by rw [Ev L L0]; exact hl0, ?_⟩
 by_contra hstop
 push Not at hstop
 obtain ⟨hone, hnoand⟩ := hstop
 obtain ⟨p, g, y, l, h, hf, hop⟩ := hFront n F D gs o hD hne L hone
 have hw := hWin n F D gs o p g y l h hD L hone hf
 obtain ⟨hg, hor, hin, -, -, -⟩ := id hf
 rcases hor with hand | hor
 ·
   obtain ⟨hbel, hhN⟩ := hw.2 hand
   obtain ⟨t, htr, htp⟩ := hnoand p g y l h hf hand hhN hop
   obtain ⟨r, g', q, hrp, hg', hand', hin', -⟩ :=
    hTwo n F D gs o p g y l h hD L hone hf hand ⟨t, htp, htr⟩
   obtain ⟨gs', o', L', ht'⟩ : P (M + 2) := by
    rcases lt_or_gt_of_ne hrp with hlt | hlt
    · obtain ⟨gs', o', L', ht'⟩ :=
       hX (n + 1) F gs o r p q l h g' g L hnc hlt hg' hand' hin' hg hand hin hbel
      exact ⟨gs', o', L', ht' M ht⟩
    · obtain ⟨gs', o', L', ht'⟩ :=
       hX (n + 1) F gs o p r l q h g g' L hnc hlt hg hand hin hg' hand' hin' hbel
      exact ⟨gs', o', L', ht' M ht⟩
   have := hmax _ ⟨gs', o', L', ht'⟩
   omega
 ·
   have hbel := hw.1 hor
   obtain ⟨L', ht'⟩ := hLift (n + 1) F gs o p l h g L hnc hg hor hin hbel
   have := hmax _ ⟨_, _, L', ht' (EG hD L hf hor) M ht⟩
   omega
theorem FP (hAnd : Cr) (hExt : Ct) : Cw := by
 intro n F D s hD hne hs
 have hnc := Dg hD hne
 obtain ⟨gs, o, L, hls, halt⟩ := hExt n F D s hD hne hs
 rcases halt with hone | ⟨p, g, y, l, h, hf, hand, hhN, hop, honly⟩
 · simp only [Cm, not_and_or] at hone
   push Not at hone
   rcases hone with ⟨y, hy, p, q, hp, hq, hpq⟩ | ⟨y, hy, pn, hpn, p, q, hp, hq, hpq⟩
   · refine ⟨y, hy, ?_⟩
     rcases L.two_readers y (hD.nc y hy) p q hpq hp hq with
       ⟨h3, -⟩ | ⟨h4, -⟩ | ⟨-, h4⟩
     · exact Ca (h3.mono le_rfl hls)
     · exact Ca (h4.mono (by omega) hls)
     · exact Cb (h4.mono le_rfl hls)
   · refine ⟨y, hy, Ca ?_⟩
     exact (L.not_two_readers y (hD.nc y hy) pn _ hpn rfl (by simp) p q hpq hp hq).1.mono
       le_rfl hls
 · obtain ⟨hg, -, hin, hy, hlit, hfree⟩ := hf
   refine ⟨y, hy, ?_⟩
   have hrd : Reads gs p h := ⟨g, hg, by rcases hin with e | e <;> rw [e] <;> simp⟩
   have hhlt := EY L.hcl hrd
   have hplt := EX hrd
   have hdep := Df hD hy
   have hoh : o ≠ h := by
     rintro rfl
     obtain ⟨x, hx⟩ := hdep
     apply hx
     rw [← L.hev, ← L.hev]
     exact (CG (Av x y (!x y)) x gs _ _ _
       (CF _ _)).2.2 o (by
        intro k hk
        have : k ≠ y := fun e => hfree y hy (e ▸ hk)
        simp [Ax this])
   obtain ⟨ph, rfl⟩ : ∃ ph, h = n + 1 + ph := ⟨h - (n + 1), by omega⟩
   have hA := hAnd n F gs o p ph l g y L (hD.nc y hy) hdep hg hand hin hlit (by omega)
     honly hop hoh
   by_cases hl : l = (y : ℕ)
   · exact Ca ((hA.1 hl).mono le_rfl hls)
   · exact Cb ((hA.2 hl).mono le_rfl hls)
end Maj.EdgeFn
namespace Maj.Helpers.TableSearch
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def cands (M : ℕ) (S : List ℕ) : List ℕ :=
 M :: 0 :: ((0 :: S).map (fun a => M ^^^ a) ++ (0 :: S) ++
  ((0 :: S).flatMap fun a => (0 :: S).map fun b => a &&& b) ++
  ((0 :: S).flatMap fun a => (0 :: S).map fun b => a ||| b))
def nub : List ℕ → List ℕ
 | [] => []
 | a :: l => if (nub l).contains a then nub l else a :: nub l
def next (M : ℕ) (S : List ℕ) : List ℕ :=
 nub ((cands M S).filter fun t => !(S.contains t))
end Maj.Helpers.TableSearch
namespace Maj.Exchange
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
end Maj.Exchange
namespace Maj.Exchange
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
theorem Dy (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
  ∃ t : List Gate, (elim n gs acc).2 = acc.2 ++ t := by
 induction gs with
 | nil => intro acc; exact ⟨[], by simp [elim]⟩
 | cons g gs ih =>
  intro acc
  obtain ⟨t, ht⟩ := ih (Dn n acc g)
  refine ⟨(Fo g.op (n + acc.2.length)
   (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList ++ t, ?_⟩
  have h3 : elim n (g :: gs) acc = elim n gs (Dn n acc g) := rfl
  rw [h3, ht]
  simp [Dn]
theorem Ds (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
  (∀ g ∈ gs, NOk g) → k < acc.1.length →
  (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
  (elim n gs acc).2.length + gs.countP (fun g => g.inputs.contains k)
    ≤ acc.2.length + gs.length := by
 induction gs with
 | nil => intro acc _ _ _; simp [elim]
 | cons g gs ih =>
  intro acc hok hk hc
  have h3 : elim n (g :: gs) acc = elim n gs (Dn n acc g) := rfl
  rw [h3, AS, List.countP_cons]
  have h1 := ih (Dn n acc g) (fun g' hg' => hok g' (Bc _ hg'))
    (by simp [Dn]; omega)
    (by
     obtain ⟨c, hc⟩ := hc
     refine ⟨c, ?_⟩
     simp only [Dn]
     rw [Ee _ _ _ _ (by omega)]; exact hc)
  by_cases hkg : k ∈ g.inputs
  · obtain ⟨c, hc⟩ := hc
    have hnok := hok g Bd
    have hnone : (Fo g.op (n + acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
     apply Fr
     · exact hnok.1.1
     · simpa using hnok.1.2
     · intro h; simpa using hnok.2 h
     · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
    have h2 : (Dn n acc g).2.length = acc.2.length := by
     show (acc.2 ++ (Fo g.op (n + acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
     rw [hnone]; simp
    have hct : g.inputs.contains k = true := by simpa using hkg
    simp only [hct, ↓reduceIte]
    omega
  · have h2 : (Dn n acc g).2.length ≤ acc.2.length + 1 := by
     simp only [Dn, AR]
     have := FX (Fo g.op (n + acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
     omega
    have hct : g.inputs.contains k = false := by simpa using hkg
    simp only [hct, Bool.false_eq_true, ↓reduceIte]
    omega
def FD (m h : ℕ) : List Stat :=
 (Bl m).map fun i => if i = h then Stat.const true else Stat.wire i
theorem FE (m h i : ℕ) :
   (FD m h).getD i (Stat.const false) =
    if i < m then (if i = h then Stat.const true else Stat.wire i) else Stat.const false := by
 unfold FD
 by_cases hi : i < m
 · simp [hi]
 · rw [AH _ _ (by simp; omega)]; simp [hi]
theorem Es (n h : ℕ) (pre : List Gate) (y : List Bool) (hy : y.length = n)
   (hh : (Gn pre y).getD h false = true) :
   Inv n y (Gn pre y) (FD (n + pre.length) h, pre) := by
 have lw : (Gn pre y).length = n + pre.length := by rw [Ey, hy]
 refine ⟨by simp [FD, lw], ?_⟩
 intro i
 rw [FE]
 by_cases hi : i < n + pre.length
 · by_cases hih : i = h
   · subst hih; simp only [hi, ite_true]; exact ⟨trivial, hh.symm⟩
   · simp only [hi, hih, ite_true, ite_false]; exact ⟨hi, rfl⟩
 · simp only [hi, ite_false]
   exact ⟨trivial, by rw [AH _ _ (by omega)]; rfl⟩
end Maj.Exchange
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem DE (m h : ℕ) : (Exchange.FD m h).length = m := by
 simp [Exchange.FD]
theorem DC (N k : ℕ) (gs : List Gate) (hcl : Cj N gs) :
   Cj N (gs.take k) := by
 intro p g hp
 rw [List.getElem?_take] at hp
 by_cases hpk : p < k
 · rw [if_pos hpk] at hp; exact hcl p g hp
 · rw [if_neg hpk] at hp; cases hp
theorem DD (N : ℕ) (post : List Gate) (acc : List Stat × List Gate)
   (hok : ∀ g ∈ post, NOk g) (h q : ℕ) (g : Gate) (hq : post[q]? = some g)
   (hop : g.op = GateOp.or ∨ g.op = GateOp.not) (hh : h ∈ g.inputs) (hlt : h < acc.1.length)
   (hst : acc.1.getD h (Stat.const false) = Stat.const true) :
   ∃ c, (elim N post acc).1.getD (acc.1.length + q) (Stat.const false) = Stat.const c := by
 obtain ⟨pre, post', rfl, rfl⟩ := Fx post q g hq
 rw [Dz N pre g post' acc _ _ (le_refl _)]
 have hgok : NOk g := hok g (by simp)
 have hl : (elim N pre acc).1.length = acc.1.length + pre.length := Dt N pre acc
 simp only [Dn]
 rw [Ed _ _ _ _ hl]
 apply Fq _ _ _ hgok.1.1 (by simpa using hgok.1.2)
   (fun h' => by simpa using hgok.2 h') true
 · intro h'; rcases hop with h2 | h2 <;> rw [h2] at h' <;> cases h'
 · intro _; rfl
 · refine List.mem_map.2 ⟨h, hh, ?_⟩
   rw [Du N h _ pre acc hlt]; exact hst
theorem FK : Cs := by
 intro N F gs o h T hcl hev hnc hcov hT
 have hyl : ∀ x : Fin N → Bool, (Bi x).length = N := by simp
 have hnotT : ¬ ∀ x : Fin N → Bool, F x = true := by
  intro hT'
  obtain ⟨x, y, hxy⟩ := hnc
  exact hxy (by rw [hT' x, hT' y])
 have hex : ∃ x0 : Fin N → Bool, vl gs x0 h = true := by
  by_contra hne
  push Not at hne
  exact hnotT fun x => hcov x (by simpa using hne x)
 obtain ⟨x0, hx0⟩ := hex
 have hhs : h < N + gs.length := by
  by_contra hlt
  rw [Ge gs x0 h (by omega)] at hx0
  cases hx0
 set k := h + 1 - N with hk
 have hks : k ≤ gs.length := by omega
 have hhk : h < N + k := by omega
 set pre := gs.take k with hpre
 set post := gs.drop k with hpost
 have hlpre : pre.length = k := by simp [hpre]; omega
 have hlpost : post.length = gs.length - k := by simp [hpost]
 have hnok : ∀ g ∈ gs, NOk g := Da N gs hcl
 have hnokpost : ∀ g ∈ post, NOk g := fun g hg => hnok g (List.mem_of_mem_drop hg)
 have hclpre : Cj N pre := DC N k gs hcl
 have hwg : ∀ y : List Bool, Gn gs y = Gn post (Gn pre y) := by
  intro y
  rw [← Go, hpre, hpost, Bn]
 have hwh : ∀ x : Fin N → Bool, vl gs x h = (Gn pre (Bi x)).getD h false := by
  intro x
  show (Gn gs (Bi x)).getD h false = _
  rw [hwg, Ef _ _ _ (by rw [Ey, hyl, hlpre]; exact hhk)]
 set acc0 : List Stat × List Gate := (Exchange.FD (N + pre.length) h, pre) with hacc0
 have hl0 : acc0.1.length = N + k := by
  rw [hacc0, DE, hlpre]
 set acc := elim N post acc0 with hacc
 have hinv : ∀ x : Fin N → Bool, vl gs x h = true →
    Inv N (Bi x) (Gn gs (Bi x)) acc := by
  intro x hx
  rw [hwg, hacc]
  exact En N _ (hyl x) post _ _ (fun g hg => (hnokpost g hg).1)
    (Exchange.Es N h pre _ (hyl x) (by rw [← hwh]; exact hx))
 obtain ⟨tl, htl⟩ := Exchange.Dy N post acc0
 rw [← hacc] at htl
 have hLk : acc.2.length = k + tl.length := by rw [htl]; simp [hacc0, hlpre]
 have hclacc : Cj N acc.2 :=
  CZ N (Bi x0) (hyl x0) post _ _ (fun g hg => (hnokpost g hg).1)
    (Exchange.Es N h pre _ (hyl x0) (by rw [← hwh]; exact hx0)) hclpre
 have hsth0 : acc0.1.getD h (Stat.const false) = Stat.const true := by
  rw [hacc0, Exchange.FE]; simp [hlpre, hhk]
 have hsth : acc.1.getD h (Stat.const false) = Stat.const true := by
  rw [hacc, Du N h _ post acc0 (by omega)]; exact hsth0
 have hTk : ∀ t ∈ T, k ≤ t := by
  intro t ht
  rcases hT t ht with hr | ⟨r, g, _, _, hrh, htr⟩
  · have := EY hcl hr; omega
  · have := EY hcl hrh; have := EY hcl htr; omega
 have hcount := Helpers.Ds N acc0 post hnokpost (T.image fun t => t - k) (by
  intro p hp
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
  have htk := hTk t ht
  have hpt : post[t - k]? = gs[t]? := by
    rw [hpost, AL]; congr 1; omega
  rcases hT t ht with ⟨g, hg, hhg⟩ | ⟨r, g', hg', hop, hrh, ⟨g, hg, hrg⟩⟩
  · refine ⟨g, by rw [hpt]; exact hg, h, hhg, ?_, true, ?_⟩
    · have := (hcl t g hg).lt h hhg; omega
    · rw [← hacc]; exact hsth
  · refine ⟨g, by rw [hpt]; exact hg, N + r, hrg, ?_, ?_⟩
    · have := (hcl t g hg).lt _ hrg; omega
    · have hrk : k ≤ r := by have := EY hcl hrh; omega
      obtain ⟨g'', hg'', hhg''⟩ := hrh
      rw [hg'] at hg''
      cases hg''
      have hpr : post[r - k]? = some g' := by
        rw [hpost, AL]
        have e : k + (r - k) = r := by omega
        rw [e]; exact hg'
      obtain ⟨c, hc⟩ := DD N post acc0 hnokpost h (r - k) g' hpr hop hhg''
        (by omega) hsth0
      refine ⟨c, ?_⟩
      have e : acc0.1.length + (r - k) = N + r := by omega
      rw [e] at hc; exact hc)
 have hcard : (T.image fun t => t - k).card = T.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have := hTk a ha; have := hTk b hb
  simp only at hab; omega
 rw [hcard, ← hacc] at hcount
 have hsize : acc.2.length + T.card ≤ gs.length := by
  have : acc0.2.length = k := by simp [hacc0, hlpre]
  omega
 have hwhA : ∀ x : Fin N → Bool, (Gn acc.2 (Bi x)).getD h false = vl gs x h := by
  intro x
  rw [htl, Go, hwh, Ef _ _ _ (by
    rw [Ey, hyl]; simp [hacc0, hlpre]; exact hhk)]
 have hval : ∀ x : Fin N → Bool, vl gs x h = true →
    (acc.1.getD o (Stat.const false)).val (Gn acc.2 (Bi x)) = F x := by
  intro x hx
  rw [((hinv x hx).2 o).2, ← hev x]; rfl
 have hvalid : (acc.1.getD o (Stat.const false)).Valid (N + acc.2.length) :=
  ((hinv x0 hx0).2 o).1
 cases hst : acc.1.getD o (Stat.const false) with
 | const c =>
  cases c with
  | true =>
    exfalso
    apply hnotT
    intro x
    by_cases hx : vl gs x h = true
    · rw [← hval x hx, hst]; rfl
    · exact hcov x (by simpa using hx)
  | false =>
    refine ⟨pre ++ [⟨GateOp.not, [h]⟩], N + k, ?_, ?_, ?_⟩
    · intro p g hp
      by_cases hlt : p < pre.length
      · rw [AJ hlt] at hp; exact hclpre p g hp
      · rw [AK (by omega)] at hp
        have hp0 : p - pre.length = 0 := by
          by_contra hne
          rw [List.getElem?_singleton, if_neg hne] at hp; cases hp
        rw [hp0, List.getElem?_singleton, if_pos rfl] at hp
        cases hp
        have hpl : p = k := by omega
        rw [hpl]
        exact Ca ⟨rfl, h, by omega, rfl⟩
    · intro x
      show (Gn (pre ++ [⟨GateOp.not, [h]⟩]) (Bi x)).getD (N + k) false = _
      rw [Go]
      have hl : (Gn pre (Bi x)).length = N + k := by
        rw [Ey, hyl, hlpre]
      show ((Gn pre (Bi x)) ++ [GateOp.not.eval
        ([h].map fun i => (Gn pre (Bi x)).getD i false)]).getD (N + k) false = _
      rw [Ed _ _ _ _ hl]
      simp only [AX, AZ, GateOp.eval, List.headD_cons]
      rw [← hwh]
      by_cases hx : vl gs x h = true
      · rw [hx, ← hval x hx, hst]; rfl
      · rw [hcov x (by simpa using hx)]; simpa using hx
    · simp only [AR, AS, AT, hlpre]
      omega
 | wire j =>
  rw [hst] at hvalid
  have hj : j < N + acc.2.length := hvalid
  set L := acc.2.length with hL
  refine ⟨acc.2 ++ [⟨GateOp.not, [h]⟩, ⟨GateOp.or, [j, N + L]⟩], N + L + 1, ?_, ?_, ?_⟩
  · intro p g hp
    by_cases hlt : p < L
    · rw [AJ hlt] at hp; exact hclacc p g hp
    · rw [AK (by omega)] at hp
      by_cases h0 : p - L = 0
      · rw [h0] at hp
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        have hpl : p = L := by omega
        rw [hpl]
        exact Ca ⟨rfl, h, by omega, rfl⟩
      · by_cases h1 : p - L = 1
        · rw [h1] at hp
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
           Option.some.injEq] at hp
          subst hp
          have hpl : p = L + 1 := by omega
          rw [hpl]
          exact Cb ⟨Cb rfl, j, N + L, by omega, by omega, rfl⟩
        · obtain ⟨d, hd⟩ : ∃ d, p - L = d + 2 := ⟨p - L - 2, by omega⟩
          rw [hd] at hp
          simp at hp
  · intro x
    show (Gn (acc.2 ++ [⟨GateOp.not, [h]⟩, ⟨GateOp.or, [j, N + L]⟩])
      (Bi x)).getD (N + L + 1) false = _
    rw [Go]
    set W := Gn acc.2 (Bi x) with hW
    have hl : W.length = N + L := by rw [hW, Ey, hyl]
    set W' := W ++ [GateOp.not.eval ([h].map fun i => W.getD i false)] with hW'
    have hl' : W'.length = N + L + 1 := by simp [hW', hl]
    show (W' ++ [GateOp.or.eval ([j, N + L].map fun i => W'.getD i false)]).getD
      (N + L + 1) false = _
    rw [Ed _ _ _ _ hl']
    have e1 : W'.getD j false = W.getD j false := AG _ _ _ _ (by omega)
    have e2 : W'.getD (N + L) false = !(W.getD h false) := by
      rw [hW', Ed _ _ _ _ hl]; simp [GateOp.eval]
    simp only [AX, AZ, GateOp.eval, Az, AA,
      id, Ae, e1, e2]
    rw [hW, hwhA]
    by_cases hx : vl gs x h = true
    · rw [hx, ← hval x hx, hst]; simp [Stat.val]
    · have hx' : vl gs x h = false := by simpa using hx
      rw [hcov x hx', hx']; simp
  · simp only [AR, AS, AT]
    omega
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem EI {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {o : ℕ}
  (hev : ∀ x, vl gs x o = F x) (hnc : ∃ x y : Fin N → Bool, F x ≠ F y) :
  o < N + gs.length := by
 by_contra hc
 obtain ⟨x, y, hxy⟩ := hnc
 apply hxy
 rw [← hev x, ← hev y, Ge _ x o (by omega), Ge _ y o (by omega)]
theorem FO : Cv := by
 intro N F gs o p l h g hle hnc hg hop hin hbel
 have hcl := hle.hcl
 have hp : p < gs.length := (List.getElem?_eq_some_iff.1 hg).1
 have hlen := EV N p l gs hp
 have ho := EI hle.hev hnc
 have hlh : l < N + p ∧ h < N + p := by
   rcases hcl p g hg with ⟨h1, _⟩ | ⟨_, j, k, hj, hk, h2⟩
   · rw [hop] at h1; cases h1
   · rcases hin with e | e <;> rw [e] at h2 <;> simp at h2 <;> omega
 obtain ⟨hl, hh⟩ := hlh
 have hS : ∀ x : Fin N → Bool, vl gs x h = false → vl gs x (N + p) = vl gs x l := by
   intro x hx
   rw [Gi _ hcl x p g hg, hop]
   rcases hin with e | e <;> rw [e] <;> simp [hx, GateOp.eval]
 have hro : rd N p l o < N + (gs.length - 1) := by
   unfold rd; split_ifs <;> omega
 set gs2 := rdel N p l gs ++ [⟨GateOp.or, [rd N p l o, h]⟩] with hgs2
 have hcl' := ES N p l gs hcl hp hl
 have hcl2 : Cj N gs2 := by
   intro j g' hj
   by_cases hj' : j < (rdel N p l gs).length
   · rw [hgs2, AJ hj'] at hj
     exact hcl' j g' hj
   · rw [hgs2, AK (by omega)] at hj
     obtain ⟨e1, e2⟩ := List.getElem?_eq_some_iff.1 hj
     simp at e1
     have ej : j = (rdel N p l gs).length := by omega
     subst ej
     simp at e2
     subst e2
     exact Cb ⟨Cb rfl, rd N p l o, h, by omega, by omega, rfl⟩
 have hlast : (gs2)[gs.length - 1]? = some ⟨GateOp.or, [rd N p l o, h]⟩ := by
   rw [hgs2, AK (by omega)]
   rw [show gs.length - 1 - (rdel N p l gs).length = 0 by omega]; rfl
 have hval : ∀ x : Fin N → Bool, vl gs2 x (N + (gs.length - 1)) = F x := by
   intro x
   rw [Gi _ hcl2 x _ _ hlast]
   have e1 : vl gs2 x (rd N p l o) = vl (rdel N p l gs) x (rd N p l o) :=
     Gd _ _ x _ (by omega)
   have e2 : vl gs2 x h = vl gs x h := by
     rw [Gd _ _ x _ (by omega), EW N p l gs hcl hp hl x h hh]
   simp only [List.map, GateOp.eval, e1, e2]
   cases hx : vl gs x h
   · rw [ER N p l gs hcl hp hl x (hS x hx) o, hle.hev x]; simp
   · rw [hbel x hx]; simp
 refine ⟨Ew hle hcl2 hval (by simp [hgs2]; omega), ?_⟩
 intro hnt t ht
 have hpt := ht.lt_of_not hp hnt
 have := FW N F gs [⟨GateOp.or, [rd N p l o, h]⟩] p l t
   (fun x : Fin N → Bool => vl gs x h = false) hcl hp hl ht hpt hS
   (fun x hx => hbel x (by simpa using hx)) ?_
 · simpa using this
 · intro i hi
   simp at hi
   subst hi
   refine ⟨_, by simpa using hlast, Cb ⟨rfl, fun x hx => ?_⟩⟩
   rw [← hval x]; simpa using hx
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem EF {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {j : ℕ} {g : Gate}
   (hg : gs[j]? = some g) (hop : g.op = GateOp.and) : ¬ CC N F gs j := by
 rintro ⟨g0, hg0, h | ⟨h, _⟩⟩ <;>
 · rw [hg] at hg0
   cases hg0
   rw [hop] at h
   cases h
theorem Gc {N : ℕ} (gs : List Gate) (hcl : Cj N gs) (x : Fin N → Bool) (p l h : ℕ)
  (g : Gate) (hg : gs[p]? = some g) (hop : g.op = GateOp.and)
  (hin : g.inputs = [l, h] ∨ g.inputs = [h, l]) (hx : vl gs x h = true) :
  vl gs x (N + p) = vl gs x l := by
 rw [Gi gs hcl x p g hg, hop]
 rcases hin with hi | hi <;> rw [hi] <;> simp [GateOp.eval, hx]
theorem applyTwoReaderRepair : Cz := by
 intro N F gs o p p' l q h g g' hL hnc hpp hg hop hin hg' hop' hin' hbel
 have hcl := hL.hcl
 have hp's : p' < gs.length := (List.getElem?_eq_some_iff.1 hg').1
 have hl : l < N + p := (hcl p g hg).lt l (by rcases hin with hi | hi <;> simp [hi])
 have hh : h < N + p := (hcl p g hg).lt h (by rcases hin with hi | hi <;> simp [hi])
 have hq : q < N + p' := (hcl p' g' hg').lt q (by rcases hin' with hi | hi <;> simp [hi])
 have ho : o < N + gs.length := by
  by_contra hc
  obtain ⟨x, y, hxy⟩ := hnc
  apply hxy
  rw [← hL.hev x, ← hL.hev y, Ge _ x o (by omega), Ge _ y o (by omega)]
 have hcl1 := ES N p' q gs hcl hp's hq
 have hlen1 := EV N p' q gs hp's
 have hp1 : p < (rdel N p' q gs).length := by omega
 have hg1 : (rdel N p' q gs)[p]? = some g := by rw [EU N p' q gs hp's p hpp, hg]
 have hcl2 := ES N p l (rdel N p' q gs) hcl1 hp1 hl
 have hlen2 := EV N p l (rdel N p' q gs) hp1
 have ho2 : rd N p l (rd N p' q o) < N + (rdel N p l (rdel N p' q gs)).length := by
  unfold rd
  split_ifs <;> omega
 have hh2 : h < N + (rdel N p l (rdel N p' q gs)).length := by omega
 have hgood : ∀ x : Fin N → Bool, vl gs x h = true →
    vl (rdel N p l (rdel N p' q gs)) x (rd N p l (rd N p' q o)) = F x ∧
    vl (rdel N p l (rdel N p' q gs)) x h = true := by
  intro x hx
  have hx1 := Gc gs hcl x p' q h g' hg' hop' hin' hx
  have hx2 : vl (rdel N p' q gs) x (N + p) = vl (rdel N p' q gs) x l := by
    rw [EW N p' q gs hcl hp's hq x (N + p) (by omega),
      EW N p' q gs hcl hp's hq x l (by omega)]
    exact Gc gs hcl x p l h g hg hop hin hx
  refine ⟨?_, ?_⟩
  · rw [ER N p l _ hcl1 hp1 hl x hx2, ER N p' q gs hcl hp's hq x hx1, hL.hev x]
  · rw [EW N p l _ hcl1 hp1 hl x h hh,
      EW N p' q gs hcl hp's hq x h (by omega), hx]
 set gs2 := rdel N p l (rdel N p' q gs) with hgs2
 set o2 := rd N p l (rd N p' q o) with ho2def
 set new : List Gate := [⟨GateOp.not, [h]⟩, ⟨GateOp.or, [o2, N + gs2.length]⟩] with hnew
 have hget0 : (gs2 ++ new)[gs2.length]? = some ⟨GateOp.not, [h]⟩ := by simp [hnew]
 have hget1 : (gs2 ++ new)[gs2.length + 1]? = some ⟨GateOp.or, [o2, N + gs2.length]⟩ := by
  simp [hnew]
 have hclA : Cj N (gs2 ++ new) := by
  intro j g0 hj
  by_cases hj2 : j < gs2.length
  · rw [AJ hj2] at hj
    exact hcl2 j g0 hj
  · rw [AK (by omega)] at hj
    have hjl : j - gs2.length < 2 := by
      have := (List.getElem?_eq_some_iff.1 hj).1
      simpa [hnew] using this
    rcases (by omega : j - gs2.length = 0 ∨ j - gs2.length = 1) with e | e
    · rw [e] at hj
      simp [hnew] at hj
      subst hj
      exact Ca ⟨rfl, h, by omega, rfl⟩
    · rw [e] at hj
      simp [hnew] at hj
      subst hj
      exact Cb ⟨Cb rfl, o2, N + gs2.length, by omega, by omega, rfl⟩
 have hvtop : ∀ x : Fin N → Bool, vl (gs2 ++ new) x (N + (gs2.length + 1)) = F x := by
  intro x
  have h0 : vl (gs2 ++ new) x (N + gs2.length) = !vl gs2 x h := by
    rw [Gi _ hclA x _ _ hget0]
    simp [GateOp.eval, Gd gs2 new x h hh2]
  rw [Gi _ hclA x _ _ hget1]
  simp only [GateOp.eval, AX, AZ, Az, AA, id,
    Ae]
  rw [h0, Gd gs2 new x o2 ho2]
  by_cases hx : vl gs x h = true
  · obtain ⟨e1, e2⟩ := hgood x hx
    rw [e1, e2]
    simp
  · have hF := hbel x (by simpa using hx)
    have e2 : vl gs2 x h = vl gs x h := by
      rw [hgs2, EW N p l _ hcl1 hp1 hl x h hh,
       EW N p' q gs hcl hp's hq x h (by omega)]
    rw [hF, e2]
    simp [hx]
 have hlenA : (gs2 ++ new).length = gs.length := by simp [hnew]; omega
 refine ⟨gs2 ++ new, N + (gs2.length + 1),
  Ew hL hclA hvtop (le_of_eq hlenA), ?_⟩
 intro t ht
 have hpt' : p' + t < gs.length := ht.lt_of_not hp's (EF hg' hop')
 have hF : ∀ x : Fin N → Bool, ¬ (vl gs x h = true) → F x = true :=
  fun x hx => hbel x (by simpa using hx)
 have ht1 : CB N F (rdel N p' q gs) t := by
  have := FW N F gs [] p' q t (fun x => vl gs x h = true) hcl hp's hq ht hpt'
    (fun x hx => Gc gs hcl x p' q h g' hg' hop' hin' hx) hF
    (fun i hi => absurd hi (by simp))
  simpa using this
 have hS2 : ∀ x : Fin N → Bool, vl gs x h = true →
    vl (rdel N p' q gs) x (N + p) = vl (rdel N p' q gs) x l := by
  intro x hx
  rw [EW N p' q gs hcl hp's hq x (N + p) (by omega),
    EW N p' q gs hcl hp's hq x l (by omega)]
  exact Gc gs hcl x p l h g hg hop hin hx
 have hlen2' : gs2.length = (rdel N p' q gs).length - 1 := by omega
 have := FW N F (rdel N p' q gs) new p l t (fun x => vl gs x h = true) hcl1 hp1 hl
  ht1 (by omega) hS2 hF (by
    intro i hi
    have hi2 : i < 2 := by simpa [hnew] using hi
    rw [← hlen2']
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨_, by simpa using hget0, Ca rfl⟩
    · refine ⟨_, hget1, Cb ⟨rfl, fun x hx => ?_⟩⟩
      rw [show N + (gs2.length + 1) = N + (gs2.length + 1) from rfl, hvtop x] at hx
      exact hx)
 simpa [hnew] using this
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
def CI (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) : List Gate :=
 gs.set ph ⟨GateOp.not, [(y : ℕ)]⟩
theorem CN (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) :
  (CI gs ph y).length = gs.length := by
 simp [CI]
theorem CM (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) (r : ℕ) (hr : r ≠ ph) :
  (CI gs ph y)[r]? = gs[r]? := by
 simp [CI, Ne.symm hr]
theorem CL (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) (hph : ph < gs.length) :
  (CI gs ph y)[ph]? = some ⟨GateOp.not, [(y : ℕ)]⟩ := by
 simp [CI, hph]
theorem CK {N : ℕ} (gs : List Gate) (ph : ℕ) (y : Fin N) (hcl : Cj N gs)
   (hph : ph < gs.length) : Cj N (CI gs ph y) := by
 intro r g' hr'
 by_cases hrp : r = ph
 · subst hrp
   rw [CL gs r y hph] at hr'
   cases hr'
   exact Ca ⟨rfl, y, by omega, rfl⟩
 · rw [CM gs ph y r hrp] at hr'
   exact hcl r g' hr'
theorem CJ {N : ℕ} (gs : List Gate) (hcl : Cj N gs) (p ph l : ℕ) (g : Gate)
  (y : Fin N) (hph : ph < gs.length) (hgp : gs[p]? = some g) (hop : g.op = GateOp.and)
  (hin : g.inputs = [l, N + ph] ∨ g.inputs = [N + ph, l]) (hlne : l ≠ N + ph)
  (hone : ∀ t, Reads gs t (N + ph) → t = p) (x : Fin N → Bool) (hlx : vl gs x l = false) :
  ∀ w, w ≠ N + ph → vl (CI gs ph y) x w = vl gs x w := by
 have hcl' := CK gs ph y hcl hph
 have hlen := CN gs ph y
 intro w
 induction w using BN with
 | _ w ih =>
  intro hw
  by_cases hwk : w < N
  · rw [Gj _ x w hwk, Gj gs x w hwk]
  · obtain ⟨r, rfl⟩ : ∃ r, w = N + r := ⟨w - N, by omega⟩
    have hrp : r ≠ ph := fun e => hw (by rw [e])
    cases hr : gs[r]? with
    | none =>
     have hl : gs.length ≤ r := List.getElem?_eq_none_iff.1 hr
     rw [Ge _ x _ (by omega), Ge gs x _ (by omega)]
    | some g' =>
     have hr' : (CI gs ph y)[r]? = some g' := by
       rw [CM gs ph y r hrp]; exact hr
     rw [Gi _ hcl' x r g' hr', Gi gs hcl x r g' hr]
     by_cases hrp' : r = p
     · subst hrp'
       rw [hgp] at hr
       cases hr
       have hllt : l < N + r := (hcl r g hgp).lt l (by rcases hin with h | h <;> simp [h])
       have hl' : vl (CI gs ph y) x l = false := by rw [ih l hllt hlne]; exact hlx
       rw [hop]
       rcases hin with h | h <;> rw [h] <;> simp [GateOp.eval, hl', hlx]
     · congr 1
       apply AW
       intro a ha
       have hlt := (hcl r g' hr).lt a ha
       exact ih a hlt (fun e => hrp' (hone r ⟨g', hr, e ▸ ha⟩))
theorem CO {N : ℕ} (x : Fin N → Bool) (y : Fin N) (b : Bool) :
 Av x y b y = b := Ay y b x
theorem CP (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o p ph l : ℕ)
  (g : Gate) (y : Fin (n + 1)) (L : Least (n + 1) F gs o) (b : Bool)
  (hnc : ∃ x x' : Fin (n + 1) → Bool,
   F (Av x y b) ≠ F (Av x' y b))
  (hgp : gs[p]? = some g) (hop : g.op = GateOp.and)
  (hin : g.inputs = [l, n + 1 + ph] ∨ g.inputs = [n + 1 + ph, l]) (hlne : l ≠ n + 1 + ph)
  (hph : ph < gs.length) (hone : ∀ t, Reads gs t (n + 1 + ph) → t = p)
  (ho2 : o ≠ n + 1 + ph)
  (hlx : ∀ x : Fin (n + 1) → Bool, x y = b → vl gs x l = false)
  (S : Finset ℕ) (hS : ∀ q ∈ S, RC n (CI gs ph y) y b q) :
  Drop F y b S.card gs.length := by
 have hcl' := CK gs ph y L.hcl hph
 have hag : ∀ x : Fin (n + 1) → Bool,
   vl (CI gs ph y) (Av x y b) o = F (Av x y b) := by
  intro x
  rw [CJ gs L.hcl p ph l g y hph hgp hop hin hlne hone _
   (hlx _ (CO x y b)) o ho2, L.hev]
 have hnc' : ∃ x x' : Fin (n + 1) → Bool,
   vl (CI gs ph y) (Av x y b) o
    ≠ vl (CI gs ph y) (Av x' y b) o := by
  obtain ⟨x, x', h⟩ := hnc
  exact ⟨x, x', by rw [hag, hag]; exact h⟩
 obtain ⟨s', hs', hc⟩ := save n (fun x => vl (CI gs ph y) x o) (CI gs ph y) o hcl'
  (fun _ => rfl) y b hnc' S hS
 refine ⟨s', by rw [CN] at hs'; exact hs', ?_⟩
 have e : (fun x : Fin (n + 1) → Bool => F (Av x y b))
   = fun x => (fun x => vl (CI gs ph y) x o) (Av x y b) := by
  funext x
  exact (hag x).symm
 rw [e]
 exact hc
theorem FJ : Cr := by
 intro n F gs o p ph l g y L hnc _hdep hgp hop hin hlit hph hone ho1 ho2
 have hfnc : ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x' := by
   obtain ⟨x, x', h⟩ := hnc false
   exact ⟨_, _, h⟩
 have hlmem : l ∈ g.inputs := by rcases hin with h | h <;> simp [h]
 have hhmem : n + 1 + ph ∈ g.inputs := by rcases hin with h | h <;> simp [h]
 have hp : p < gs.length := (List.getElem?_eq_some_iff.1 hgp).1
 have hphp : n + 1 + ph < n + 1 + p := (L.hcl p g hgp).lt _ hhmem
 have hllt : l < n + 1 + p := (L.hcl p g hgp).lt _ hlmem
 have hlne : l ≠ n + 1 + ph := by
   intro e
   apply L.no_alias hfnc p hp (n + 1 + ph) hphp
   intro u
   rw [Gi gs L.hcl u p g hgp, hop]
   rcases hin with h | h <;> rw [h, ← e] <;> simp [GateOp.eval]
 have hcl' := CK gs ph y L.hcl hph
 have hgp' : (CI gs ph y)[p]? = some g := by
   rw [CM gs ph y p (by omega)]; exact hgp
 obtain ⟨S, hpS, hSr⟩ := L.live hfnc p hp ho1
 have hSr' : Reads (CI gs ph y) S (n + 1 + p) := by
   obtain ⟨g', hg', hm⟩ := hSr
   exact ⟨g', by rw [CM gs ph y S (by omega)]; exact hg', hm⟩
 have hphR : Reads (CI gs ph y) ph y := ⟨_, CL gs ph y hph, by simp⟩
 have hpR : Reads (CI gs ph y) p l := ⟨g, hgp', hlmem⟩
 refine ⟨fun hly => ?_, fun hly => ?_⟩
 ·
   subst hly
   have hlx : ∀ x : Fin (n + 1) → Bool, x y = false → vl gs x y = false := by
     intro x hx
     rw [Gj gs x y y.isLt]
     exact hx
   have hcp : IsC n (CI gs ph y) y false (n + 1 + p) :=
     Et hcl' y p g hgp' hlmem false (Cb (by simp [DK, hop]))
   have h3 := CP n F gs o p ph y g y L false (hnc false) hgp hop hin hlne hph hone ho2 hlx
     {ph, p, S} (by
      intro q hq
      simp only [Ap, Aq] at hq
      rcases hq with rfl | rfl | rfl
      · exact EP false hphR
      · exact EP false hpR
      · exact EQ hSr' hcp)
   rwa [Finset.card_eq_three.2 ⟨ph, p, S, by omega, by omega, by omega, rfl⟩] at h3
 ·
   rcases hlit with e | ⟨pn, rfl, hpn⟩
   · exact absurd e hly
   have hpnp : pn < p := by omega
   have hpnph : pn ≠ ph := fun e => hlne (by rw [e])
   have hpn' : (CI gs ph y)[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩ := by
     rw [CM gs ph y pn hpnph]; exact hpn
   have hlx : ∀ x : Fin (n + 1) → Bool, x y = true → vl gs x (n + 1 + pn) = false := by
     intro x hx
     rw [Gk gs L.hcl x pn _ hpn (y : ℕ) rfl rfl, Gj gs x y y.isLt]
     simp [hx]
   have hpnR : Reads (CI gs ph y) pn y := ⟨_, hpn', by simp⟩
   obtain ⟨c, hc⟩ := Et hcl' y pn _ hpn' (by simp) true (Ca rfl)
   have hc0 : c = false := by
     have h1 := FB n _ hcl' y true _ c hc (fun _ => false)
     rw [Gk _ hcl' _ pn _ hpn' (y : ℕ) rfl rfl, Gj _ _ y y.isLt] at h1
     simp [ins] at h1
     exact h1
   subst hc0
   have hcp : IsC n (CI gs ph y) y true (n + 1 + p) :=
     De n _ hcl' y true p g hgp' (n + 1 + pn) hlmem (by simp [hc, DK, hop])
   have h4 := CP n F gs o p ph (n + 1 + pn) g y L true (hnc true) hgp hop hin hlne hph
     hone ho2 hlx {ph, pn, p, S} (by
      intro q hq
      simp only [Ap, Aq] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact EP true hphR
      · exact EP true hpnR
      · exact EQ hpR ⟨false, hc⟩
      · exact EQ hSr' hcp)
   have hcard : ({ph, pn, p, S} : Finset ℕ).card = 4 := by
     rw [An (by simp; omega),
      Finset.card_eq_three.2 ⟨pn, p, S, by omega, by omega, by omega, rfl⟩]
   rwa [hcard] at h4
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem Gh {N : ℕ} {D : Finset (Fin N)} {gs : List Gate} {h : ℕ} (hD : DFree D gs h)
  (u u' : Fin N → Bool) (hu : ∀ i, i ∉ D → u i = u' i) : vl gs u h = vl gs u' h := by
 unfold vl
 exact (CG u u' gs _ _ _ (CF _ _)).2.2 h (fun i hi =>
  hu i (fun hiD => hD i hiD hi))
theorem EJ {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {o : ℕ}
   (hcl : Cj N gs) (hev : ∀ x : Fin N → Bool, vl gs x o = F x) (y : Fin N)
   (hnc : ∀ b : Bool, ∃ x x' : Fin N → Bool,
    F (Av x y b) ≠ F (Av x' y b))
   (l : ℕ) (hl : IsLit N gs y l) : o ≠ l := by
 intro e
 subst e
 obtain ⟨x, x', hne⟩ := hnc false
 apply hne
 rw [← hev, ← hev]
 rcases hl with e | ⟨pn, e, hpn⟩
 · rw [e, Gj _ _ _ y.isLt, Gj _ _ _ y.isLt]
   simp
 · rw [e, Gk gs hcl _ pn _ hpn (y : ℕ) rfl rfl, Gk gs hcl _ pn _ hpn (y : ℕ) rfl rfl,
    Gj _ _ _ y.isLt, Gj _ _ _ y.isLt]
   simp
theorem Gm {N : ℕ} {F : (Fin N → Bool) → Bool} {D : Finset (Fin N)} {gs : List Gate}
  {o p : ℕ} {g : Gate} {y : Fin N} {l h : ℕ} (H : DeepHyp F D) (hcl : Cj N gs)
  (hev : ∀ x : Fin N → Bool, vl gs x o = F x) (hO : Cm D gs)
  (hF : Front D gs p g y l h) : ∀ x : Fin N → Bool, vl gs x h = DK g → F x = true := by
 obtain ⟨hp, hop, hin, hy, hl, hD⟩ := hF
 intro x hx
 cases hFx : F x with
 | true => rfl
 | false =>
 exfalso
 have hz : F (zeroOn D x) = false := by
  cases e : F (zeroOn D x) with
  | false => rfl
  | true => rw [H.mono x e] at hFx; cases hFx
 obtain ⟨x', hx'D, _, hF0, hF1⟩ := H.win y hy x hz
 have hagr : ∀ i, i ∉ D → x i = Av x' y true i := by
  intro i hi
  have hiy : i ≠ y := fun e => hi (e ▸ hy)
  rw [Ax hiy, hx'D i hi]
 have hagr' : ∀ i, i ∉ D → x i = x' i := fun i hi => (hx'D i hi).symm
 have hlmem : l ∈ g.inputs := by rcases hin with e | e <;> simp [e]
 have hhmem : h ∈ g.inputs := by rcases hin with e | e <;> simp [e]
 have hc1 : vl gs x' (N + p) = DK g :=
  Gb gs hcl x' p g hp hop h hhmem (by rw [← Gh hD x x' hagr']; exact hx)
 have hc2 : vl gs (Av x' y true) (N + p) = DK g :=
  Gb gs hcl _ p g hp hop h hhmem (by rw [← Gh hD x _ hagr]; exact hx)
 have hol : o ≠ l := EJ hcl hev y (H.nc y hy) l hl
 have hoy : o ≠ (y : ℕ) := EJ hcl hev y (H.nc y hy) y (Ca rfl)
 have key := CD gs hcl x' (Av x' y true) (fun j => j = (y : ℕ) ∨ j = l)
  (o + 1)
  (by
   intro j hj hB
   rw [Gj _ _ _ hj, Gj _ _ _ hj]
   have hne : (⟨j, hj⟩ : Fin N) ≠ y := fun e => hB (Ca (by rw [← e]))
   rw [Ax hne])
  (by
   intro q g' hq _ hBq hBa _
   obtain ⟨a, ha, hBa⟩ := hBa
   have hreads : Reads gs q a := ⟨g', hq, ha⟩
   have hqp : q = p := by
    rcases hl with el | ⟨pn, el, hpn⟩
    · have hay : a = (y : ℕ) := by
        rcases hBa with e | e
        · exact e
        · rw [e, el]
      exact hO.1 y hy q p (hay ▸ hreads) ⟨g, hp, el ▸ hlmem⟩
    · rcases hBa with e | e
      · exfalso
        have hq' := hO.1 y hy q pn (e ▸ hreads) ⟨_, hpn, by simp⟩
        apply hBq
        right
        rw [el, hq']
      · exact hO.2 y hy pn hpn q p (by rw [← el, ← e]; exact hreads)
          ⟨g, hp, el ▸ hlmem⟩
   rw [hqp, hc1, hc2])
  o (by omega) (by rintro (e | e) <;> contradiction)
 rw [hev, hev, hF0, hF1] at key
 cases key
theorem FR : Cy := by
 intro n F D gs o p g y l h H L hO hF
 have core := Gm H L.hcl L.hev hO hF
 refine ⟨fun e x hx => core x (by simp [DK, e, hx]),
  fun e => ⟨fun x hx => core x (by simp [DK, e, hx]), ?_⟩⟩
 by_contra hge
 have hlt : h < n + 1 := by omega
 have h0 := core (fun _ => false) (by rw [Gj _ _ _ hlt]; simp [DK, e])
 rw [H.zero] at h0
 cases h0
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem Gl {N : ℕ} (gs : List Gate) (h : ℕ) (y : Fin N)
  (hy : y ∉ (FU gs (Ej N)).getD h ∅) (x : Fin N → Bool) (b : Bool) :
  vl gs (Av x y b) h = vl gs x h := by
 have A := CG (Av x y b) x gs _ _ _
  (CF (Av x y b) x)
 refine A.2.2 h ?_
 intro i hi
 have hiy : i ≠ y := fun e => hy (e ▸ hi)
 exact Ax hiy b x
theorem FQ : Cs → Cy → Cx := by
 intro hEx hWin n F D gs o p g y l h hD L hOne hF hand hsec
 obtain ⟨hgp, _, hin, hyD, hlit, hfree⟩ := hF
 have hcl := L.hcl
 have hnc : ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x' := by
   obtain ⟨x, x', hx⟩ := hD.nc y hyD false
   exact ⟨_, _, hx⟩
 obtain ⟨-, hW⟩ := hWin n F D gs o p g y l h hD L hOne ⟨hgp, Ca hand, hin, hyD, hlit, hfree⟩
 obtain ⟨hcov, hhN⟩ := hW hand
 have hT : ∀ T : Finset ℕ, (∀ t ∈ T, Reads gs t h ∨ ∃ (r : ℕ) (g : Gate), gs[r]? = some g ∧
     (g.op = GateOp.or ∨ g.op = GateOp.not) ∧ Reads gs r h ∧ Reads gs t (n + 1 + r)) →
     T.card ≤ 2 := by
   intro T hTm
   obtain ⟨gs', o', hc', he', hlen⟩ := hEx (n + 1) F gs o h T hcl L.hev hnc hcov hTm
   have := L.hmin gs' o' hc' he'
   omega
 have hpread : Reads gs p h := ⟨g, hgp, by rcases hin with e | e <;> rw [e] <;> simp⟩
 obtain ⟨r, hrp, hrr⟩ := hsec
 have hall : ∀ t, Reads gs t h → t = p ∨ t = r := by
   intro t ht
   by_contra hne
   push_neg at hne
   have := hT {p, r, t} (by
     intro u hu
     simp only [Ap, Aq] at hu
     rcases hu with rfl | rfl | rfl
     · exact Ca hpread
     · exact Ca hrr
     · exact Ca ht)
   rw [An (by simp [hrp.symm, hne.1.symm]),
     An (by simp [hne.2.symm]), Ao] at this
   omega
 obtain ⟨gr, hgr, hhr⟩ := hrr
 have hrlen : r < gs.length := (List.getElem?_eq_some_iff.1 hgr).1
 have hhlt : h < n + 1 + r := EY hcl ⟨gr, hgr, hhr⟩
 rcases hcl r gr hgr with ⟨hnot, j, _, hjin⟩ | ⟨hop, j, k, _, _, hjk⟩
 ·
   exfalso
   have hj : j = h := by rw [hjin] at hhr; simp at hhr; exact hhr.symm
   rw [hj] at hjin
   by_cases ho : o = n + 1 + r
   ·
     have h0 : F (zeroOn D (fun _ => false)) = false := by
       have : zeroOn D (fun _ : Fin (n + 1) => false) = fun _ => false := by
         funext i; simp [zeroOn]
       rw [this]; exact hD.zero
     obtain ⟨x', _, hx'y, hFx', hFx''⟩ := hD.win y hyD _ h0
     have e1 := L.hev x'
     have e2 := L.hev (Av x' y true)
     rw [ho, Gk gs hcl _ r gr hgr h hnot hjin] at e1 e2
     rw [Gl gs h y (hfree y hyD) x' true] at e2
     have : F x' = F (Av x' y true) := by rw [← e1, ← e2]
     rw [this, hFx''] at hFx'
     exact Bool.noConfusion hFx'
   · obtain ⟨t, hrt, htr⟩ := L.live hnc r hrlen ho
     have htp : t ≠ p := by
       rintro rfl
       obtain ⟨g2, hg2, hmem⟩ := htr
       have := DZ hgp hg2 rfl
       subst this
       have hm : n + 1 + r = l ∨ n + 1 + r = h := by
         rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
       rcases hm with e | e
       · rcases hlit with e' | ⟨pn, e', hpn⟩
         · have := y.isLt; omega
         · have hrpn : r = pn := by omega
           subst hrpn
           have := DZ hgr hpn rfl
           rw [this] at hjin
           simp at hjin
           have := y.isLt; omega
       · omega
     have := hT {p, r, t} (by
       intro u hu
       simp only [Ap, Aq] at hu
       rcases hu with rfl | rfl | rfl
       · exact Ca hpread
       · exact Ca ⟨gr, hgr, hhr⟩
       · exact Cb ⟨r, gr, hgr, Cb hnot, ⟨gr, hgr, hhr⟩, htr⟩)
     rw [An (by simp [hrp.symm, htp.symm]),
       An (by simp; omega), Ao] at this
     omega
 · rcases hop with hop | hop
   ·
     refine ⟨r, gr, (if j = h then k else j), hrp, hgr, hop, ?_, hall⟩
     rw [hjk] at hhr ⊢
     by_cases hjh : j = h
     · subst hjh; right; simp
     · left
       simp at hhr ⊢
       omega
   ·
     exfalso
     by_cases ho : o = n + 1 + r
     ·
       apply hnc.elim
       intro x hx
       obtain ⟨x', hxx'⟩ := hx
       have key : ∀ z : Fin (n + 1) → Bool, F z = true := by
         intro z
         cases hz : vl gs z h
         · exact hcov z hz
         · rw [← L.hev z, ho, Gi gs hcl z r gr hgr, hop, hjk]
           rw [hjk] at hhr
           simp at hhr
           rcases hhr with e | e <;> subst e <;> simp [GateOp.eval, hz]
       exact hxx' (by rw [key x, key x'])
     · obtain ⟨t, hrt, htr⟩ := L.live hnc r hrlen ho
       have htp : t ≠ p := by
         rintro rfl
         obtain ⟨g2, hg2, hmem⟩ := htr
         have := DZ hgp hg2 rfl
         subst this
         have hm : n + 1 + r = l ∨ n + 1 + r = h := by
           rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
         rcases hm with e | e
         · rcases hlit with e' | ⟨pn, e', hpn⟩
           · have := y.isLt; omega
           · have hrpn : r = pn := by omega
             subst hrpn
             have := DZ hgr hpn rfl
             rw [this] at hop
             exact GateOp.noConfusion hop
         · omega
       have := hT {p, r, t} (by
         intro u hu
         simp only [Ap, Aq] at hu
         rcases hu with rfl | rfl | rfl
         · exact Ca hpread
         · exact Ca ⟨gr, hgr, hhr⟩
         · exact Cb ⟨r, gr, hgr, Ca hop, ⟨gr, hgr, hhr⟩, htr⟩)
       rw [An (by simp [hrp.symm, htp.symm]),
         An (by simp; omega), Ao] at this
       omega
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem DT {m : ℕ} (gs : List Gate) :
  ∀ L : List (Finset (Fin m)), ∃ T, FU gs L = L ++ T := by
 induction gs with
 | nil => intro L; exact ⟨[], by simp [FU]⟩
 | cons g gs ih =>
  intro L
  obtain ⟨T, hT⟩ := ih (L ++ [DW L g])
  exact ⟨[DW L g] ++ T, by
   show FU gs (L ++ [DW L g]) = _
   rw [hT, List.append_assoc]⟩
theorem DS {m : ℕ} (gs : List Gate) (i : ℕ) (hi : i < m) :
  (FU gs (Ej m)).getD i ∅ = {(⟨i, hi⟩ : Fin m)} := by
 obtain ⟨T, hT⟩ := DT gs (Ej m)
 rw [hT, AG _ _ _ _ (by simp [Ej]; exact hi)]
 simp [Ej, hi]
theorem DQ {m : ℕ} (gs : List Gate) (w : ℕ) (hw : m + gs.length ≤ w) :
  (FU gs (Ej m)).getD w ∅ = ∅ :=
 AH _ _ (by rw [Ex]; simp [Ej]; omega)
theorem DR {m : ℕ} (gs : List Gate) (hcl : Cj m gs) (p : ℕ) (g : Gate)
   (hp : gs[p]? = some g) (i : Fin m) :
   i ∈ (FU gs (Ej m)).getD (m + p) ∅ ↔
    ∃ a ∈ g.inputs, i ∈ (FU gs (Ej m)).getD a ∅ := by
 have hlt := (hcl p g hp).lt
 obtain ⟨pre, post, rfl, rfl⟩ := Fx gs p g hp
 set L0 := FU pre (Ej m) with hL0
 have hl0 : L0.length = m + pre.length := by rw [hL0, Ex]; simp [Ej]
 have e : FU (pre ++ g :: post) (Ej m)
    = FU post (L0 ++ [DW L0 g]) := by
   rw [FV]; rfl
 obtain ⟨T, hT⟩ := DT post (L0 ++ [DW L0 g])
 have full : ∀ j, j < m + pre.length →
    (FU (pre ++ g :: post) (Ej m)).getD j ∅ = L0.getD j ∅ := by
   intro j hj
   rw [e, hT, AG _ _ _ _ (by simp [hl0]; omega), Ee _ _ _ _ (by omega)]
 have top : (FU (pre ++ g :: post) (Ej m)).getD (m + pre.length) ∅
    = DW L0 g := by
   rw [e, hT, AG _ _ _ _ (by simp [hl0]), ← hl0, Ec]
 rw [top, EB]
 constructor
 · rintro ⟨a, ha, hia⟩
   exact ⟨a, ha, by rw [full a (hlt a ha)]; exact hia⟩
 · rintro ⟨a, ha, hia⟩
   exact ⟨a, ha, by rw [← full a (hlt a ha)]; exact hia⟩
section
variable {n : ℕ} {F : (Fin (n + 1) → Bool) → Bool} {D : Finset (Fin (n + 1))} {gs : List Gate}
 {o : ℕ}
theorem DO (DH : DeepHyp F D) {y : Fin (n + 1)} (hy : y ∈ D) (c : Bool) :
  ¬ ∀ u, F u = xor (u y) c := by
 intro h
 obtain ⟨x, x', hx⟩ := DH.nc y hy false
 apply hx
 rw [h, h]
 simp
theorem DN (DH : DeepHyp F D) {y : Fin (n + 1)} (hy : y ∈ D) :
  ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x' := by
 obtain ⟨x, x', hx⟩ := DH.nc y hy false
 exact ⟨_, _, hx⟩
theorem DL (DH : DeepHyp F D) (L : Least (n + 1) F gs o) {y : Fin (n + 1)} (hy : y ∈ D) :
  y ∈ (FU gs (Ej (n + 1))).getD o ∅ := by
 have hz : zeroOn D (fun _ : Fin (n + 1) => false) = fun _ => false := by
  funext i; simp [zeroOn]
 obtain ⟨x', -, -, hF0, hF1⟩ := DH.win y hy (fun _ => false) (by rw [hz]; exact DH.zero)
 by_contra hno
 have hag := (CG (Av x' y true) x' gs _ _ _
  (CF _ _)).2.2 o (by
   intro k hk
   have : k ≠ y := fun e => hno (e ▸ hk)
   simp [Ax this])
 have e : F (Av x' y true) = F x' := by
  rw [← L.hev, ← L.hev]
  exact hag
 rw [hF0, hF1] at e
 cases e
theorem DM (L : Least (n + 1) F gs o) (hfnc : ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x')
  (p0 : ℕ) (hmin : ∀ r < p0, ∀ g, gs[r]? = some g → (g.op = GateOp.and ∨ g.op = GateOp.or) →
    ∀ i ∈ D, i ∉ (FU gs (Ej (n + 1))).getD (n + 1 + r) ∅) :
  ∀ w, w < n + 1 + p0 → (∃ i ∈ D, i ∈ (FU gs (Ej (n + 1))).getD w ∅) →
    ∃ y ∈ D, ∃ c : Bool, (∀ u, vl gs u w = xor (u y) c) ∧
     (w = y ∨ ∃ pn, pn < p0 ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩) := by
 intro w
 induction w using BN with
 | _ w ih =>
  rintro hw ⟨i, hi, his⟩
  by_cases hwn : w < n + 1
  · rw [DS gs w hwn, Aq] at his
    subst his
    exact ⟨⟨w, hwn⟩, hi, false, fun u => by rw [Gj gs u w hwn]; simp, Ca rfl⟩
  · obtain ⟨r, rfl⟩ : ∃ r, w = n + 1 + r := ⟨w - (n + 1), by omega⟩
    cases hg : gs[r]? with
    | none =>
     have hlen : gs.length ≤ r := List.getElem?_eq_none_iff.1 hg
     rw [DQ gs _ (by omega)] at his
     simp at his
    | some g =>
     have hrl : r < gs.length := (List.getElem?_eq_some_iff.1 hg).1
     rcases L.hcl r g hg with ⟨hop, j, hj, hin⟩ | ⟨hop, _⟩
     · obtain ⟨a, ha, hia⟩ := (DR gs L.hcl r g hg i).1 his
       rw [hin, Bg] at ha
       subst ha
       obtain ⟨y, hy, c, hv, hs⟩ := ih a (by omega) (by omega) ⟨i, hi, hia⟩
       rcases hs with e | ⟨pn, hpn, e, hgpn⟩
       · have hge : g = ⟨GateOp.not, [(y : ℕ)]⟩ := by
          cases g
          simp only at hop hin
          rw [hop, hin, e]
         refine ⟨y, hy, !c, fun u => ?_, Cb ⟨r, by omega, rfl, by rw [← hge]; exact hg⟩⟩
         rw [Gk gs L.hcl u r g hg a hop hin, hv]
         cases u y <;> cases c <;> rfl
       · exfalso
         have hpl : pn < gs.length := (List.getElem?_eq_some_iff.1 hgpn).1
         refine L.no_alias hfnc r hrl y (by have := y.isLt; omega) (fun u => ?_)
         rw [Gk gs L.hcl u r g hg a hop hin, e,
          Gk gs L.hcl u pn _ hgpn (y : ℕ) rfl rfl, Gj gs u y y.isLt]
         simp
     · exact absurd his (hmin r (by omega) g hg hop i hi)
theorem DP (DH : DeepHyp F D) (L : Least (n + 1) F gs o) (p : ℕ) (g : Gate)
  (hg : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (l : ℕ)
  (hl : l ∈ g.inputs) {y : Fin (n + 1)} (hy : y ∈ D) (c : Bool)
  (hv : ∀ u, vl gs u l = xor (u y) c) : o ≠ n + 1 + p := by
 intro e
 obtain ⟨x, x', hx⟩ := DH.nc y hy (xor (DK g) c)
 have hc : ∀ z : Fin (n + 1) → Bool, F (Av z y (xor (DK g) c)) = DK g := by
  intro z
  rw [← L.hev, e]
  refine Gb gs L.hcl _ p g hg hop l hl ?_
  rw [hv]
  simp
 exact hx (by rw [hc, hc])
theorem DU (DH : DeepHyp F D) (L : Least (n + 1) F gs o) (OR : Cm D gs) (p : ℕ)
   (g : Gate) (hg : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (j k : ℕ)
   (hin : g.inputs = [j, k]) (hj : j < n + 1 + p) (hk : k < n + 1 + p)
   (yj : Fin (n + 1)) (hyj : yj ∈ D) (cj : Bool) (hvj : ∀ u, vl gs u j = xor (u yj) cj)
   (hsj : j = yj ∨ ∃ pn, pn < p ∧ j = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(yj : ℕ)]⟩)
   (yk : Fin (n + 1)) (hyk : yk ∈ D) (ck : Bool) (hvk : ∀ u, vl gs u k = xor (u yk) ck)
   (hsk : k = yk ∨ ∃ pn, pn < p ∧ k = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(yk : ℕ)]⟩) :
   False := by
 have hfnc := DN DH hyj
 have htl : p < gs.length := (List.getElem?_eq_some_iff.1 hg).1
 have hRj : Reads gs p j := ⟨g, hg, by rw [hin]; simp⟩
 have hRk : Reads gs p k := ⟨g, hg, by rw [hin]; simp⟩
 have hopnd : ∀ (w : ℕ) (v : Fin (n + 1)), v ∈ D → Reads gs p w →
     (w = v ∨ ∃ pn, pn < p ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(v : ℕ)]⟩) →
     ∀ p' a, (a = (v : ℕ) ∨ a = w) → Reads gs p' a → n + 1 + p' ≠ w → p' = p := by
   intro w v hv hw hs p' a ha hr hne
   rcases hs with e | ⟨r, _, er, hg'⟩
   · have ha' : a = v := by
       rcases ha with ha | ha
       · exact ha
       · rw [ha, e]
     rw [ha'] at hr
     exact OR.1 v hv p' p hr (by rw [← e]; exact hw)
   · have hrv : Reads gs r v := ⟨_, hg', by simp⟩
     rcases ha with ha | ha
     · rw [ha] at hr
       have := OR.1 v hv p' r hr hrv
       exact (hne (by rw [this, er])).elim
     · rw [ha, er] at hr
       rw [er] at hw
       exact OR.2 v hv r hg' p' p hr hw
 have hvjk : yj ≠ yk := by
   intro e
   have hjk : j ≠ k := by
     intro e'
     subst e'
     exact L.no_alias hfnc p htl j hj (fun u => by
       rw [Gi gs L.hcl u p g hg, hin]
       rcases hop with h | h <;> rw [h] <;> simp [GateOp.eval])
   rcases hsj with ej | ⟨r1, hr1, ej, hg1⟩ <;> rcases hsk with ek | ⟨r2, hr2, ek, hg2⟩
   · exact hjk (by rw [ej, ek, e])
   · have := OR.1 yj hyj p r2 (by rw [← ej]; exact hRj) ⟨_, hg2, by rw [← e]; simp⟩
     omega
   · have := OR.1 yk hyk p r1 (by rw [← ek]; exact hRk) ⟨_, hg1, by rw [e]; simp⟩
     omega
   · have := OR.1 yj hyj r1 r2 ⟨_, hg1, by simp⟩ ⟨_, hg2, by rw [← e]; simp⟩
     exact hjk (by rw [ej, ek, this])
 have KC : ∀ u u' : Fin (n + 1) → Bool, (∀ i, i ≠ yj → i ≠ yk → u i = u' i) →
     vl gs u (n + 1 + p) = vl gs u' (n + 1 + p) → F u = F u' := by
   intro u u' hagr hgv
   rw [← L.hev, ← L.hev]
   refine CD gs L.hcl u u' (fun a => a = (yj : ℕ) ∨ a = (yk : ℕ) ∨ a = j ∨ a = k) (o + 1)
     ?_ ?_ o (by omega) ?_
   · intro a ha hBa
     have hBa' : ¬ (a = (yj : ℕ) ∨ a = (yk : ℕ) ∨ a = j ∨ a = k) := hBa
     rw [Gj gs u a ha, Gj gs u' a ha]
     apply hagr
     · intro e
       exact hBa' (Ca (congrArg Am e))
     · intro e
       exact hBa' (Cb (Ca (congrArg Am e)))
   · intro p' g' hp' _ hB' hr _
     have hB'' : ¬ (n + 1 + p' = (yj : ℕ) ∨ n + 1 + p' = (yk : ℕ) ∨ n + 1 + p' = j ∨
         n + 1 + p' = k) := hB'
     obtain ⟨a, ha, hBa⟩ := hr
     have hBa' : a = (yj : ℕ) ∨ a = (yk : ℕ) ∨ a = j ∨ a = k := hBa
     have hR : Reads gs p' a := ⟨g', hp', ha⟩
     have hpt : p' = p := by
       rcases hBa' with e | e | e | e
       · exact hopnd j yj hyj hRj hsj p' a (Ca e) hR
          (fun e' => hB'' (Cb (Cb (Ca e'))))
       · exact hopnd k yk hyk hRk hsk p' a (Ca e) hR
          (fun e' => hB'' (Cb (Cb (Cb e'))))
       · exact hopnd j yj hyj hRj hsj p' a (Cb e) hR
          (fun e' => hB'' (Cb (Cb (Ca e'))))
       · exact hopnd k yk hyk hRk hsk p' a (Cb e) hR
          (fun e' => hB'' (Cb (Cb (Cb e'))))
     rw [hpt]
     exact hgv
   · intro hB
     have hB' : o = (yj : ℕ) ∨ o = (yk : ℕ) ∨ o = j ∨ o = k := hB
     rcases hB' with e | e | e | e
     · exact DO DH hyj false (fun x => by
         rw [← L.hev, e, Gj gs x yj yj.isLt]; simp)
     · exact DO DH hyk false (fun x => by
         rw [← L.hev, e, Gj gs x yk yk.isLt]; simp)
     · exact DO DH hyj cj (fun x => by rw [← L.hev, e, hvj])
     · exact DO DH hyk ck (fun x => by rw [← L.hev, e, hvk])
 have hag : ∀ (x : Fin (n + 1) → Bool) (a b a' b' : Bool), ∀ i, i ≠ yj → i ≠ yk →
     set2 x yj a yk b i = set2 x yj a' yk b' i := by
   intro x a b a' b' i e1 e2
   rw [Fh x yj yk a b i e1 e2, Fh x yj yk a' b' i e1 e2]
 have hval : ∀ (x : Fin (n + 1) → Bool) (a b : Bool),
     vl gs (set2 x yj a yk b) (n + 1 + p) = g.op.eval [xor a cj, xor b ck] := by
   intro x a b
   rw [Gi gs L.hcl _ p g hg, hin]
   simp only [AX, AZ]
   rw [hvj, hvk, Fi x hvjk, Fj x]
 apply DH.nf yj hyj yk hyk hvjk
 rcases hop with hop | hop
 · refine ⟨!cj, !ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
     rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl
 · refine ⟨cj, ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
     rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl
end
theorem FN : Cu := by
 intro n F D gs o DH hD L OR
 classical
 obtain ⟨y0, hy0⟩ := hD
 have hfnc := DN DH hy0
 by_cases hex : ∃ p g, gs[p]? = some g ∧ (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
     ∃ i ∈ D, i ∈ (FU gs (Ej (n + 1))).getD (n + 1 + p) ∅
 · obtain ⟨g, hg, hop, i, hi, his⟩ := BD hex
   set p := Nat.find hex with hpdef
   have hmin : ∀ r < p, ∀ g', gs[r]? = some g' → (g'.op = GateOp.and ∨ g'.op = GateOp.or) →
       ∀ i ∈ D, i ∉ (FU gs (Ej (n + 1))).getD (n + 1 + r) ∅ :=
     fun r hr g' hg' hop' i hi his => Nat.find_min hex hr ⟨g', hg', hop', i, hi, his⟩
   rcases L.hcl p g hg with ⟨hop2, _⟩ | ⟨_, j, k, hj, hk, hin⟩
   · rcases hop with h | h <;> rw [h] at hop2 <;> cases hop2
   obtain ⟨a, ha, hia⟩ := (DR gs L.hcl p g hg i).1 his
   rw [hin] at ha
   have hlitof : ∀ (w : ℕ) (y : Fin (n + 1)),
       (w = y ∨ ∃ pn, pn < p ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩) →
       IsLit (n + 1) gs y w := by
     rintro w y (e | ⟨pn, _, e, hpn⟩)
     · exact Ca e
     · exact Cb ⟨pn, e, hpn⟩
   by_cases mj : ∃ i ∈ D, i ∈ (FU gs (Ej (n + 1))).getD j ∅ <;>
     by_cases mk : ∃ i ∈ D, i ∈ (FU gs (Ej (n + 1))).getD k ∅
   · exfalso
     obtain ⟨yj, hyj, cj, hvj, hsj⟩ := DM L hfnc p hmin j hj mj
     obtain ⟨yk, hyk, ck, hvk, hsk⟩ := DM L hfnc p hmin k hk mk
     exact DU DH L OR p g hg hop j k hin hj hk yj hyj cj hvj hsj yk hyk ck hvk hsk
   · obtain ⟨y, hy, c, hv, hs⟩ := DM L hfnc p hmin j hj mj
     refine ⟨p, g, y, j, k, ⟨hg, hop, Ca hin, hy, hlitof j y hs,
       fun y' hy' hm => mk ⟨y', hy', hm⟩⟩,
       DP DH L p g hg hop j (by rw [hin]; simp) hy c hv⟩
   · obtain ⟨y, hy, c, hv, hs⟩ := DM L hfnc p hmin k hk mk
     refine ⟨p, g, y, k, j, ⟨hg, hop, Cb hin, hy, hlitof k y hs,
       fun y' hy' hm => mj ⟨y', hy', hm⟩⟩,
       DP DH L p g hg hop k (by rw [hin]; simp) hy c hv⟩
   · exfalso
     simp only [List.mem_cons, Bh, or_false] at ha
     rcases ha with rfl | rfl
     · exact mj ⟨i, hi, hia⟩
     · exact mk ⟨i, hi, hia⟩
 · exfalso
   have hmin : ∀ r < gs.length, ∀ g', gs[r]? = some g' →
       (g'.op = GateOp.and ∨ g'.op = GateOp.or) →
       ∀ i ∈ D, i ∉ (FU gs (Ej (n + 1))).getD (n + 1 + r) ∅ :=
     fun r _ g' hg' hop' i hi his => hex ⟨r, g', hg', hop', i, hi, his⟩
   by_cases hol : o < n + 1 + gs.length
   · obtain ⟨y, hy, c, hv, _⟩ := DM L hfnc gs.length hmin o hol
       ⟨y0, hy0, DL DH L hy0⟩
     exact DO DH hy c (fun u => by rw [← L.hev, hv])
   · obtain ⟨x, x', hxx⟩ := hfnc
     apply hxx
     rw [← L.hev, ← L.hev, Ge gs x o (by omega), Ge gs x' o (by omega)]
end Maj.EdgeFn
namespace Maj
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Maj.Helpers
open Maj.Helpers.PermInputs
open Maj.Helpers.Forest
open Maj.Helpers.Readers
open Maj.EdgeFn
theorem stmtML_final : Cw :=
 FP FJ (FM FO applyTwoReaderRepair FN FR (FQ FK FR))
end Maj
namespace Cert
lemma bFT:(false=true)=False:=Bool.false_eq_true
lemma bTA {b:Bool}:(true&&b)=b:=Bool.true_and b
lemma bOT {a b:Bool}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma bAT {a b:Bool}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma bNF:(!false)=true:=Bool.not_false
lemma bNT {b:Bool}:((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma lAA {α:Type _} (l1 l2 l3:List α):(l1++l2)++l3=l1++(l2++l3):=List.append_assoc l1 l2 l3
lemma lMC {α β:Type _} {f : α->β} {a : α} {l:List α}:(a::l).map f=f a::l.map f:=AX
lemma lMM {α:Type _} {a b : α} {l:List α}:a ∈ b::l ↔ a=b\/a ∈ l:=List.mem_cons
lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=AS
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=AR
lemma lRC {α:Type _} {a : α} {l:List α}:(a::l).reverse=l.reverse++[a]:=List.reverse_cons
lemma lFC {α β:Type _} {f : α->β->β} {b : β} {a : α} {l:List α}:(a::l).foldr f b=f a (l.foldr f b):=List.foldr_cons
lemma lAL {α:Type _} {p : α->Bool} {l:List α}:l.all p=true ↔ ∀ x ∈ l,p x=true:=List.all_eq_true
lemma lAN {α:Type _} {p : α->Bool} {l:List α}:l.any p=true ↔ ∃ x ∈ l,p x=true:=List.any_eq_true
lemma nTB {n i:Nat}:(2 ^ n - 1).testBit i=decide (i < n):=by simp [Nat.testBit_two_pow_sub_one]
lemma nEQ {x y:Nat} (h:∀ i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma nTO {x y i:Nat}:(x|||y).testBit i=(x.testBit i||y.testBit i):=by simp [Nat.testBit_or]
lemma nTA {x y i:Nat}:(x&&&y).testBit i=(x.testBit i&&y.testBit i):=by simp [Nat.testBit_and]
lemma nTX {x y i:Nat}:(x^^^y).testBit i=(x.testBit i ^^ y.testBit i):=by simp [Nat.testBit_xor]
lemma nTS {x k i:Nat}:(x >>> k).testBit i=x.testBit (k+i):=by simp [Nat.testBit_shiftRight]
lemma nLO {x y:Nat}:BF x y=x|||y:=Nat.lor_eq
lemma nLA {x y:Nat}:BE x y=x&&&y:=Nat.land_eq
lemma nXO {x y:Nat}:BY x y=x^^^y:=Nat.xor_eq
lemma nZT {i:Nat}:(0:Nat).testBit i=false:=Nat.zero_testBit i
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Av f a v b=f b:=Ax h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Av f a v a=v:=Ay a v f
lemma lMA {α β:Type _} {f : α->β} {l1 l2:List α}:(l1++l2).map f=l1.map f++l2.map f:=List.map_append
lemma lLM {α β:Type _} (f : α->β) {l:List α}:(l.map f).length=l.length:=List.length_map f
lemma lRR {α:Type _} {l:List α}:l.reverse.reverse=l:=List.reverse_reverse l
lemma lANil {α:Type _} {l:List α}:l++[]=l:=List.append_nil l
lemma lCA {α:Type _} {a : α} {l1 l2:List α}:(a::l1)++l2=a::(l1++l2):=List.cons_append
lemma lPM {α:Type _} {a : α} {l₁ l₂:List α}:(l₁++a::l₂).Perm (a::(l₁++l₂)):=List.perm_middle
lemma nAC (a b:Nat):a+b=b+a:=Nat.add_comm a b
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma nAZ {a:Nat}:a+0=a:=Nat.add_zero a
lemma nZL (a:Nat) : 0<=a:=Nat.zero_le a
lemma bOS {a:Bool}:(a||a)=a:=Bool.or_self a
lemma bOTR {a:Bool}:(a||true)=true:=Bool.or_true a
lemma bTOR {a:Bool}:(true||a)=true:=Bool.true_or a
lemma bATR {a:Bool}:(a&&true)=a:=Bool.and_true a
lemma bBT {a:Bool}:(a ^^ true)=!a:=Bool.bne_true a
lemma n2P (n:Nat) : 0 < 2 ^ n:=Nat.two_pow_pos n
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=AY
lemma fCD {α β γ:Type _} (f : β->γ) (g : α->β):f ∘ g=fun x => f (g x):=Function.comp_def f g
lemma lPR {α:Type _} (l:List α):l.Perm l:=List.Perm.refl l
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=AH l d h
lemma lPC {α:Type _} (x : α) {l1 l2:List α} (h:l1.Perm l2):(x::l1).Perm (x::l2):=List.Perm.cons x h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev BFn (n : ℕ):=(Fin n->Bool)->Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
  q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,AF]
lemma y1 (gs:List Gate):∀ w:List Bool,
  ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
  intro w
  obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
  refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
  have:q3 (g::gs) w
   = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
  rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
  (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
lemma ve (gs:List Gate) (w:List Bool) (i : ℕ) (h:i < w.length) :
  (q3 gs w).getD i false=w.getD i false:=by
 obtain ⟨t,ht,_⟩:=y1 gs w
 rw [ht,AG _ _ _ _ h]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact AG _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
  (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
  i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
  i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=Bi fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
  ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
  ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
    q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
  intro L w w' h
  obtain ⟨h1,h2,h3⟩:=h
  apply ih (L++[yb L g])
    (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
    (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
  refine ⟨by simp [h1],by simp [h2],?_⟩
  intro j hj
  by_cases hjl:j=L.length
  . subst hjl
    rw [z0] at hj
    rw [h1,z0,h2,z0]
    congr 1
    apply AW
    intro a ha
    exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
  . rw [q8 _ _ _ _ hjl] at hj
    rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
    exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (Bi x) (Bi y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def Cnt {n : ℕ} (t : ℕ) (L:List (Finset (Fin n))):Prop :=
 ∀ W:Finset ℕ,(W.biUnion fun j => L.getD j ∅).card<=t+W.card
lemma q166 {n : ℕ}:Cnt 0 (qr n):=by
 intro W
 refine le_trans Finset.card_biUnion_le ?_
 rw [zero_add,Finset.card_eq_sum_ones]
 apply Finset.sum_le_sum
 intro j _
 by_cases hjn:j < n
 . simp [qr,hjn]
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q194 {n : ℕ} (t : ℕ) (L:List (Finset (Fin n))) (g:Gate) (hg:g.inputs.length<=2)
   (h:Cnt t L):Cnt (t+1) (L++[yb L g]):=by
 intro W
 by_cases hW:L.length ∈ W
 . have hsub:(W.biUnion fun j => (L++[yb L g]).getD j ∅)
      ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅):=by
    intro i hi
    rw [Finset.mem_biUnion] at hi ⊢
    obtain ⟨j,hjW,hij⟩:=hi
    by_cases hjl:j=L.length
    . subst hjl
      rw [z0] at hij
      obtain ⟨a,ha,hia⟩:=(kf L g i).1 hij
      exact ⟨a,Finset.mem_union_right _ (List.mem_toFinset.2 ha),hia⟩
    . rw [q8 _ _ _ _ hjl] at hij
      exact ⟨j,Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl,hjW⟩),hij⟩
   have hc1:(W.erase L.length ∪ g.inputs.toFinset).card<=(W.card - 1)+2:=by
    refine le_trans (Finset.card_union_le _ _) ?_
    rw [Finset.card_erase_of_mem hW]
    exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
   have hWpos : 1<=W.card:=Finset.card_pos.2 ⟨_,hW⟩
   have:=h (W.erase L.length ∪ g.inputs.toFinset)
   have:=Finset.card_le_card hsub
   omega
 . have heq:(W.biUnion fun j => (L++[yb L g]).getD j ∅)
      = (W.biUnion fun j => L.getD j ∅):=by
    apply Finset.biUnion_congr rfl
    intro j hj
    exact q8 _ _ _ _ (fun e => hW (e ▸ hj))
   rw [heq]
   have:=h W
   omega
lemma q118 {n : ℕ} (gs:List Gate):∀ (t : ℕ) (L:List (Finset (Fin n))),
  (∀ g ∈ gs,Ok g)->Cnt t L->Cnt (t+gs.length) (zb gs L):=by
 induction gs with
 | nil => intro t L _ h;exact h
 | cons g gs ih =>
  intro t L hok h
  have:=ih (t+1) (L++[yb L g]) (fun g' hg' => hok g' (Bc _ hg'))
   (q194 t L g (hok g Bd).2 h)
  rw [lLC,show t+(gs.length+1)=t+1+gs.length by omega]
  exact this
lemma q117 (n : ℕ) (f:(Fin n->Bool)->Bool) (T:Finset (Fin n))
  (hdep:∀ i ∈ T,∃ x:Fin n->Bool,f (Av x i (!x i))≠f x)
  (s : ℕ) (h:Aa n f s):T.card<=s+1:=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set S:=(zb C.gates (qr n)).getD C.output ∅ with hS
 have hall:T ⊆ S:=by
  intro i hiT
  by_contra hi
  obtain ⟨x,hx⟩:=hdep i hiT
  apply hx
  have hag:=(k6 (Av x i (!x i)) x C.gates _ _ _
   (j4 _ _)).2.2 C.output (by
    intro k hk
    have:k≠i:=fun e => hi (e ▸ hk)
    simp [fUN this])
  rw [← hev,← hev]
  exact hag
 have hc:=q118 C.gates 0 (qr n) ok q166 {C.output}
 simp only [Finset.singleton_biUnion,Ao,zero_add] at hc
 rw [← hS] at hc
 have:=Finset.card_le_card hall
 omega
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
  (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Ca rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Cb (Ca rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Cb (Cb rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg] <;> omega
lemma jd (gs:List Gate):∀ w:List Bool,
  q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
  intro w
  have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
   (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
  have s2:q3 (g::gs) w
   = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
  rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Cd c => c
 | Ce j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Cd _ => True
 | Ce j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Cd true)
 | Cd c::_ => (none,Cd (!c))
 | Ce j::_ => (some ⟨GateOp.not,[j]⟩,Ce m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Cd true)
 | [Cd c] => (none,Cd c)
 | [Ce j] => (none,Ce j)
 | [Cd c,Cd d] => (none,Cd (c&&d))
 | [Cd c,Ce j] => (none,bif c then Ce j else Cd false)
 | [Ce j,Cd c] => (none,bif c then Ce j else Cd false)
 | [Ce j,Ce k] => (some ⟨GateOp.and,[j,k]⟩,Ce m)
 | _ => (none,Cd false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Cd false)
 | [Cd c] => (none,Cd c)
 | [Ce j] => (none,Ce j)
 | [Cd c,Cd d] => (none,Cd (c||d))
 | [Cd c,Ce j] => (none,bif c then Cd true else Ce j)
 | [Ce j,Cd c] => (none,bif c then Cd true else Ce j)
 | [Ce j,Ce k] => (some ⟨GateOp.or,[j,k]⟩,Ce m)
 | _ => (none,Cd false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Cd false)
def q161 (m : ℕ) (g:Gate):Prop :=
 (g.op=GateOp.not/\∃ j,j < m/\g.inputs=[j]) \/
 ((g.op=GateOp.and\/g.op=GateOp.or)/\∃ j k,j < m/\k < m/\g.inputs=[j,k])
lemma j2 {m : ℕ} {g:Gate} (h:q161 m g):∀ a ∈ g.inputs,a < m:=by
 rcases h with ⟨_,j,hj,hin⟩ | ⟨_,j,k,hj,hk,hin⟩
 . intro a ha;simp [hin] at ha;omega
 . intro a ha;simp [hin] at ha;rcases ha with rfl | rfl <;> omega
def yq (n : ℕ) (gs:List Gate):Prop :=
 ∀ p g,gs[p]?=some g->q161 (n+p) g
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
    simp [ko] at hg <;> (subst hg;simp [Ok])
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
    simp [ji] at hg <;> (subst hg;simp [Ok])
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
    simp [wr] at hg <;> (subst hg;simp [Ok])
 . simp at hg
 . simp at hg
lemma q80 (op:GateOp) (m : ℕ) (ins:List Stat)
   (hv:∀ s ∈ ins,qn m s) :
   ∀ g ∈ (qg op m ins).1,q161 m g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
    simp [ko] at hg
   subst hg
   exact Cb ⟨Ca rfl,_,_,hv (Ce _) (by simp),hv (Ce _) (by simp),rfl⟩
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
    simp [ji] at hg
   subst hg
   exact Cb ⟨Cb rfl,_,_,hv (Ce _) (by simp),hv (Ce _) (by simp),rfl⟩
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;> simp [wr] at hg
   subst hg
   exact Ca ⟨rfl,_,hv (Ce _) (by simp),rfl⟩
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Cd c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
    simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
    simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (try rename_i c e;cases c) <;> (try cases e) <;>
      simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (try rename_i c e;cases c) <;> (try cases e) <;>
      simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
   (g.inputs.map fun i => acc.1.getD i (Cd false))).2],
  acc.2++(qg g.op (n+acc.2.length)
   (g.inputs.map fun i => acc.1.getD i (Cd false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
 elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
  elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,AF]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
  (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
  intro acc
  rw [k4,ih]
  simp only [qa,lLA,lLC,AT]
  omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
  k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
  intro acc hk
  rw [k4,ih (qa n acc g) (by simp [qa];omega)]
  exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
  (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
  intro acc h
  apply ih (qa n acc g)
  intro g' hg'
  rcases List.mem_append.1 hg' with h1 | h1
  . exact h g' h1
  . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
  (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
  intro acc
  have h1:=ih (qa n acc g)
  have h2:(qa n acc g).2.length<=acc.2.length+1:=by
   simp only [qa,lLA]
   have:=y2 (qg g.op (n+acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Cd false))).1
   omega
  rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
  (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Cd false)=Cd c) ->
  (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
  intro acc hok hk hc hex
  rw [k4,lLC]
  by_cases hkg:k ∈ g.inputs
  . obtain ⟨c,hc⟩:=hc
    have hnok:=hok g Bd
    have hnone:(qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Cd false))).1=none:=by
     apply jh
     . exact hnok.1.1
     . simpa using hnok.1.2
     . intro h;simpa using hnok.2 h
     . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
    have h2:(qa n acc g).2.length=acc.2.length:=by
     show (acc.2++(qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Cd false))).1.toList).length=_
     rw [hnone];simp
    have:=q29 n gs (qa n acc g)
    omega
  . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
     obtain ⟨g',hg',hk'⟩:=hex
     rcases List.mem_cons.1 hg' with rfl | h
     . exact absurd hk' hkg
     . exact ⟨g',h,hk'⟩
    have h1:=ih (qa n acc g) (fun g' hg' => hok g' (Bc _ hg'))
     (by simp [qa];omega)
     (by
       obtain ⟨c,hc⟩:=hc
       refine ⟨c,?_⟩
       simp only [qa]
       rw [q8 _ _ _ _ (by omega)];exact hc)
     hex'
    have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Cd false))).1
     omega
    omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Cd _,_ => trivial
 | Ce _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
  ze (w++t) s=ze w s
 | Cd _,_ => rfl
 | Ce _,hj => AG _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
  qn (n+acc.2.length) (acc.1.getD i (Cd false)) /\
  ze (q3 acc.2 y) (acc.1.getD i (Cd false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
  ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
    Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
  intro w acc hok h
  apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
    (fun g' hg' => hok g' (Bc _ hg'))
  obtain ⟨hl,hi⟩:=h
  set w':=q3 acc.2 y with hw'
  have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
  set ins:=g.inputs.map fun i => acc.1.getD i (Cd false) with hins
  have hgok:=hok g Bd
  have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
    (by
     intro s hs
     obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
     rw [lw'];exact (hi a).1)
  rw [lw'] at hs
  set r:=qg g.op (n+acc.2.length) ins with hr
  have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
    rw [hins,lMMp]
    apply AW
    intro a _
    exact (hi a).2
  have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
    rw [zd]
  obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
  refine ⟨by simp [qa,hl],?_⟩
  intro i
  show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Cd false)) /\
    ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Cd false))=_
  rw [hnew,lLA,← nAA]
  by_cases hil:i=acc.1.length
  . subst hil
    rw [z0,hl,z0]
    exact ⟨hs.1,by rw [hs.2,hvals]⟩
  . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
    refine ⟨km (by omega) _ (hi i).1,?_⟩
    rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
    exact (hi i).2
lemma q100 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
  (∀ g ∈ gs,Ok g)->(∀ i,qn (n+acc.2.length) (acc.1.getD i (Cd false))) ->
  yq n acc.2->yq n (elim n gs acc).2:=by
 induction gs with
 | nil => intro acc _ _ hc;exact hc
 | cons g gs ih =>
  intro acc hok hv hc
  have hstep:=ih (qa n acc g) (fun g' hg' => hok g' (Bc _ hg'))
  apply hstep
  . intro i
    set ins:=g.inputs.map fun i => acc.1.getD i (Cd false) with hins
    have hgok:=hok g Bd
    have hs:=kn g.op hgok.1 (List.replicate (n+acc.2.length) false) ins
      (by simpa [hins] using hgok.2)
      (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       simpa using hv a)
    simp only [List.length_replicate] at hs
    show qn (n+(acc.2++_).length) ((acc.1++[_]).getD i (Cd false))
    rw [lLA,← nAA]
    by_cases hil:i=acc.1.length
    . subst hil;rw [z0];exact hs.1
    . rw [q8 _ _ _ _ hil];exact km (by omega) _ (hv i)
  . intro p g' hp
    simp only [qa] at hp
    by_cases hlt:p < acc.2.length
    . rw [AJ hlt] at hp
      exact hc p g' hp
    . rw [AK (by omega)] at hp
      set r:=qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Cd false)) with hr
      cases ho:r.1 with
      | none => simp [ho] at hp
      | some g0 =>
       rw [ho] at hp
       have hp0:p - acc.2.length=0:=by
        have:=(List.getElem?_eq_some_iff.1 hp).1
        simp at this;omega
       have hpeq:p=acc.2.length:=by omega
       rw [hp0] at hp
       simp at hp
       subst hp
       rw [hpeq]
       exact q80 g.op (n+acc.2.length) _ (by
        intro s hs
        obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
        exact hv a) g0 (by rw [← hr,ho];rfl)
def qd (n : ℕ) (b:Bool):List Stat :=
 Bi (fun i:Fin n => Ce (i : ℕ))++[Cd b]
lemma kp (n : ℕ) (b:Bool) :
  (qd n b).getD n (Cd false)=Cd b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (Bi y) (Bi y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(Bi (fun i:Fin n => (Ce (i : ℕ):Stat))).length=n:=by simp
 have l2:(Bi y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
  Bi (Al y b:Fin (n+1)->Bool)=Bi y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
  (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Ak n ∉ L.getD j ∅) ->
  ∀ j : ℕ,j≠n->Ak n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
  intro L hno h
  apply ih (L++[yb L g]) (fun g' hg' => hno g' (Bc _ hg'))
  intro j hj
  by_cases hjl:j=L.length
  . subst hjl
    rw [z0]
    intro hmem
    obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
    exact h a (fun e => hno g Bd (e ▸ ha)) hia
  . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
  (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Ak n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Aq]
   intro e'
   exact hj (by have:=congrArg Am e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
  (hdep:∃ x:Fin (n+1)->Bool,f (Av x (Ak n) (!x (Ak n)))≠f x)
  (hnc:∃ y y':Fin n->Bool,f (Al y b)≠f (Al y' b))
  (h:Aa (n+1) f s) :
  ∃ s',s'+1<=s/\Aa n (fun y:Fin n->Bool => f (Al y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
  intro g hg
  obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
  exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (Bi x)).getD C.output false=f x:=by
  intro x
  rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
   Inv n (Bi y) (q3 gs (Bi (Al y b:Fin (n+1)->Bool))) acc:=by
  intro y
  rw [q134]
  exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
   ze (q3 acc.2 (Bi y)) (acc.1.getD C.output (Cd false))
     = f (Al y b):=by
  intro y
  rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Cd false) with
 | inl c =>
  exfalso
  obtain ⟨y,y',hne⟩:=hnc
  apply hne
  rw [← hval y,← hval y',hst];rfl
 | inr j =>
  have hlen:acc.2.length+1<=s:=by
   by_cases hread:∃ g ∈ gs,n ∈ g.inputs
   . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
      ⟨b,z2 _ _ _ _ (by simp)⟩ hread
     rw [← hacc] at this
     have hl:gs.length=C.gates.length:=by simp [hgs]
     simp only [AT,zero_add] at this
     omega
   . exfalso
     push Not at hread
     have hout:C.output≠n:=by
      intro e
      rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
      have hb:(qd n b).getD n (Cd false)=Cd b :=
       z2 _ _ _ _ (by simp)
      rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
      cases hst
     obtain ⟨x,hx⟩:=hdep
     apply hx
     have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
     have hag:=(k6 (Av x (Ak n) (!x (Ak n))) x gs _ _ _
      (j4 _ _)).2.2 C.output (by
       intro k hk
       have:k≠Ak n:=fun e => hns (e ▸ hk)
       simp [fUN this])
     rw [← hevg,← hevg]
     exact hag
  refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
  intro y
  have:=hval y
  rw [hst] at this
  exact this
lemma q79 (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (b:Bool)
   (hand:op=GateOp.and->b=false) (hor:op=GateOp.or->b=true)
   (hc:Cd b ∈ ins):∃ c,(qg op m ins).2=Cd c:=by
 rcases hop with rfl | rfl | rfl
 . have:=hand rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
    simp_all [qg,ko]
 . have:=hor rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
    simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma vs (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
  (hk:k ∈ g.inputs) (c:Bool) (hc:acc.1.getD k (Cd false)=Cd c) :
  (qa n acc g).2.length=acc.2.length:=by
 have hnone:(qg g.op (n+acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Cd false))).1=none:=by
  apply jh
  . exact hg.1.1
  . simpa using hg.1.2
  . intro h;simpa using hg.2 h
  . exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
 show (acc.2++(qg g.op (n+acc.2.length)
  (g.inputs.map fun i => acc.1.getD i (Cd false))).1.toList).length=_
 rw [hnone];simp
def wl (g:Gate):Bool :=
 match g.op with
 | GateOp.or => true
 | _ => false
lemma q90 (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
   (hk:k ∈ g.inputs) (hc:acc.1.getD k (Cd false)=Cd (wl g)) :
   ∃ c,(qa n acc g).1.getD acc.1.length (Cd false)=Cd c:=by
 have e:(qa n acc g).1.getD acc.1.length (Cd false)
    = (qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Cd false))).2:=z0 _ _ _
 rw [e]
 apply q79 _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
   (wl g)
 . intro h;simp [wl,h]
 . intro h;simp [wl,h]
 . exact List.mem_map.2 ⟨k,hk,hc⟩
lemma q53 {n : ℕ} (pre post:List Gate) (L:List (Finset (Fin n))) :
  zb (pre++post) L=zb post (zb pre L):=by
 simp [zb,AF]
lemma q54 {n : ℕ} (gs:List Gate):∀ L:List (Finset (Fin n)),
  (zb gs L).length=L.length+gs.length:=by
 induction gs with
 | nil => intro L;rfl
 | cons g gs ih =>
  intro L
  have h:zb (g::gs) L=zb gs (L++[yb L g]):=rfl
  rw [h,ih]
  simp only [lLA,lLC,AT]
  omega
lemma q124 (n : ℕ) (D : ℕ->Prop) (gs:List Gate) :
  ∀ L:List (Finset (Fin (n+1))),
  (∀ g ∈ gs,∀ a ∈ g.inputs,¬ D a)->(∀ j : ℕ,¬ D j->Ak n ∉ L.getD j ∅) ->
  ∀ j : ℕ,¬ D j->Ak n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
  intro L hno h
  apply ih (L++[yb L g]) (fun g' hg' => hno g' (Bc _ hg'))
  intro j hj
  by_cases hjl:j=L.length
  . subst hjl
    rw [z0]
    intro hmem
    obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
    exact h a (hno g Bd a ha) hia
  . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q173 (n : ℕ) (gs:List Gate) (hnok:∀ g ∈ gs,NOk g) (o : ℕ)
   (hdep:Ak n ∈ (zb gs (qr (n+1))).getD o ∅)
   (hout:∀ b c,(elim n gs (qd n b,[])).1.getD o (Cd false)≠Cd c) :
   ∃ b,(elim n gs (qd n b,[])).2.length+2<=gs.length:=by
 have hon:o≠n:=by
   intro e
   apply hout false false
   rw [e,wy n n _ gs _ (by simp [qd])]
   exact kp n false
 by_cases hread:∃ g ∈ gs,n ∈ g.inputs
 swap
 . exfalso
   push Not at hread
   exact jr n gs (qr (n+1)) hread (yi n) o hon hdep
 obtain ⟨g,hg,hng⟩:=hread
 obtain ⟨pre,post,rfl⟩:=AB hg
 have hgn:NOk g:=hnok g hg
 have hpren:∀ g' ∈ pre,NOk g':=fun g' h => hnok g' (Ba _ h)
 have hpostn:∀ g' ∈ post,NOk g' :=
   fun g' h => hnok g' (Bb _ (Bc _ h))
 have hsplit:∀ b,elim n (pre++g::post) (qd n b,[])
     = elim n post (qa n (elim n pre (qd n b,[])) g) :=
   fun b => by rw [jz,k4]
 have hAn:∀ b,(elim n pre (qd n b,[])).1.getD n (Cd false)=Cd b:=by
   intro b
   rw [wy n n _ pre _ (by simp [qd])]
   exact kp n b
 have hAl:∀ b,(elim n pre (qd n b,[])).1.length=n+1+pre.length:=by
   intro b
   rw [q50]
   simp [qd]
 have hA2:∀ b,(elim n pre (qd n b,[])).2.length<=0+pre.length :=
   fun b => q29 n pre (qd n b,[])
 have hB2:=fun b => vs n (elim n pre (qd n b,[])) g hgn n hng b (hAn b)
 have hBl:∀ b,(qa n (elim n pre (qd n b,[])) g).1.length
     = n+1+pre.length+1:=by
   intro b
   simp [qa,hAl b]
 have hBn:∀ b,(qa n (elim n pre (qd n b,[])) g).1.getD n (Cd false)
     = Cd b:=by
   intro b
   show ((elim n pre (qd n b,[])).1++[_]).getD n _=_
   rw [q8 _ _ _ _ (by rw [hAl b];omega)]
   exact hAn b
 have hF:=fun b => q29 n post (qa n (elim n pre (qd n b,[])) g)
 have hlen:(pre++g::post).length=pre.length+post.length+1:=by
   simp only [lLA,lLC];omega
 by_cases h1:∃ g' ∈ pre,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:(elim n pre (qd n false,[])).2.length+1<=0+pre.length :=
     zt n n pre (qd n false,[]) hpren (by simp [qd])
       ⟨false,kp n false⟩ h1
   have:=hF false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 by_cases h2:∃ g' ∈ post,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:=zt n n post (qa n (elim n pre (qd n false,[])) g) hpostn
     (by rw [hBl];omega) ⟨false,hBn false⟩ h2
   have:=hA2 false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 obtain ⟨c,hc⟩:=q90 n (elim n pre (qd n (wl g),[])) g hgn n hng
   (hAn (wl g))
 rw [hAl (wl g)] at hc
 refine ⟨wl g,?_⟩
 by_cases h3:∃ g' ∈ post,(n+1+pre.length) ∈ g'.inputs
 . have a1:=zt n (n+1+pre.length) post
     (qa n (elim n pre (qd n (wl g),[])) g) hpostn
     (by rw [hBl];omega) ⟨c,hc⟩ h3
   have:=hA2 (wl g)
   have:=hB2 (wl g)
   rw [hsplit,hlen]
   omega
 . exfalso
   have hom:o≠n+1+pre.length:=by
     intro e
     apply hout (wl g) c
     rw [hsplit,e,wy n _ _ post _ (by rw [hBl];omega)]
     exact hc
   push Not at h1 h2 h3
   have hs:zb (pre++g::post) (qr (n+1))
       = zb post (zb pre (qr (n+1))
         ++ [yb (zb pre (qr (n+1))) g]):=by
     rw [q53];rfl
   rw [hs] at hdep
   have hL:=jr n pre (qr (n+1)) h1 (yi n)
   have hLl:(zb pre (qr (n+1))).length=n+1+pre.length:=by
     rw [q54]
     simp [qr]
   refine q124 n (fun j => j=n\/j=n+1+pre.length) post _ ?_ ?_ o
     (by simp [hon,hom]) hdep
   . intro g' hg' a ha hD
     rcases hD with rfl | rfl
     . exact h2 g' hg' ha
     . exact h3 g' hg' ha
   . intro j hj
     have hj':j≠n/\j≠n+1+pre.length:=by
       constructor
       . exact fun e => hj (Ca e)
       . exact fun e => hj (Cb e)
     rw [q8 _ _ _ _ (by rw [hLl];exact hj'.2)]
     exact hL j hj'.1
lemma q114 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (s : ℕ)
  (hdep:∃ x:Fin (n+1)->Bool,f (Av x (Ak n) (!x (Ak n)))≠f x)
  (hnc:∀ b:Bool,∃ y y':Fin n->Bool,f (Al y b)≠f (Al y' b))
  (h:Aa (n+1) f s) :
  ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
   Aa n (fun y:Fin n->Bool => f (Al y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hl:gs.length=C.gates.length:=by simp [hgs]
 have hnok:∀ g ∈ gs,NOk g:=by
  intro g hg
  obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
  exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (Bi x)).getD C.output false=f x:=by
  intro x
  rw [hgs,jd,← hev x];rfl
 have hinv:∀ (b:Bool) (y:Fin n->Bool),
   Inv n (Bi y) (q3 gs (Bi (Al y b:Fin (n+1)->Bool)))
    (elim n gs (qd n b,[])):=by
  intro b y
  rw [q134]
  exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ (b:Bool) (y:Fin n->Bool),
   ze (q3 (elim n gs (qd n b,[])).2 (Bi y))
    ((elim n gs (qd n b,[])).1.getD C.output (Cd false))=f (Al y b):=by
  intro b y
  rw [((hinv b y).2 C.output).2,hevg]
 have hout:∀ b c,
   (elim n gs (qd n b,[])).1.getD C.output (Cd false)≠Cd c:=by
  intro b c hst
  obtain ⟨y,y',hne⟩:=hnc b
  apply hne
  rw [← hval b y,← hval b y',hst];rfl
 have hsupp:Ak n ∈ (zb gs (qr (n+1))).getD C.output ∅:=by
  by_contra hns
  obtain ⟨x,hx⟩:=hdep
  apply hx
  have hag:=(k6 (Av x (Ak n) (!x (Ak n))) x gs _ _ _
   (j4 _ _)).2.2 C.output (by
    intro k hk
    have:k≠Ak n:=fun e => hns (e ▸ hk)
    simp [fUN this])
  rw [← hevg,← hevg]
  exact hag
 obtain ⟨b,hb⟩:=q173 n gs hnok C.output hsupp hout
 cases hst:(elim n gs (qd n b,[])).1.getD C.output (Cd false) with
 | inl c => exact absurd hst (hout b c)
 | inr j =>
  refine ⟨b,(elim n gs (qd n b,[])).2.length,by omega,
   ⟨(elim n gs (qd n b,[])).2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
  intro y
  have:=hval b y
  rw [hst] at this
  exact this
def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
  ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
    ((jt n m π g).inputs.map fun i => W'.getD i false)
    = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply AW
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
    unfold wmap
    split
    . have:=(π ⟨w,by assumption⟩).2;omega
    . omega
   rw [AG _ _ _ _ hlt,AG _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
    unfold wmap
    split
    . omega
    . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
    unfold wmap
    split
    . omega
    . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
  ∀ W W':List Bool,Rel n m π W W' ->
   Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
  intro W W' h
  exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (Bi (x ∘ π)) (Bi x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [AI _ _ (by simp),AI _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:Aa n h s):Aa m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Al (fun j:Fin n => x (Ag p (Ak n) j.castSucc)) b :
     Fin (n+1)->Bool) ∘ (Ag p (Ak n))
    = Av x p b:=by
 funext j
 simp only [Au]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Ag p (Ak n) j≠Ak n:=by
    intro e
    apply hj
    have:=congrArg (Ag p (Ak n)) e
    rwa [Ai,Ah] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Ai,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
  (hdep:∃ x:Fin (n+1)->Bool,f (Av x p (!x p))≠f x)
  (hnc:∃ x y:Fin (n+1)->Bool,
   f (Av x p b)≠f (Av y p b))
  (h:Aa (n+1) f s) :
  ∃ s' : ℕ,s'+1<=s /\
   Aa (n+1) (fun x => f (Av x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Ag p (Ak n) with hσ
 have hg:Aa (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
  intro x;funext j;simp [hσ,Ai]
 have hsl : σ.symm (Ak n)=p:=by
  rw [hσ,Equiv.symm_swap,Ah]
 have hdep':∃ x:Fin (n+1)->Bool,
   (fun x => f (x ∘ σ)) (Av x (Ak n) (!x (Ak n)))
    ≠ (fun x => f (x ∘ σ)) x:=by
  obtain ⟨x0,hx0⟩:=hdep
  refine ⟨x0 ∘ σ,?_⟩
  simp only
  rw [Aw,hsl,hss]
  have:(x0 ∘ ⇑σ) (Ak n)=x0 p:=by simp [hσ,Ah]
  rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
   (fun x => f (x ∘ σ)) (Al y b)≠(fun x => f (x ∘ σ)) (Al y' b):=by
  obtain ⟨x,y,hxy⟩:=hnc
  refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
  simp only
  rw [ks,ks]
  exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
   (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Al y b))
    (x ∘ fun j:Fin n => σ j.castSucc))
   = fun x => f (Av x p b):=by
  funext x
  simp only
  exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''
lemma q141 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (s : ℕ)
  (hdep:∃ x:Fin (n+1)->Bool,f (Av x p (!x p))≠f x)
  (hnc:∀ b:Bool,∃ x y:Fin (n+1)->Bool,
   f (Av x p b)≠f (Av y p b))
  (h:Aa (n+1) f s) :
  ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
   Aa (n+1) (fun x => f (Av x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Ag p (Ak n) with hσ
 have hg:Aa (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
  intro x;funext j;simp [hσ,Ai]
 have hsl : σ.symm (Ak n)=p:=by
  rw [hσ,Equiv.symm_swap,Ah]
 have hdep':∃ x:Fin (n+1)->Bool,
   (fun x => f (x ∘ σ)) (Av x (Ak n) (!x (Ak n)))
    ≠ (fun x => f (x ∘ σ)) x:=by
  obtain ⟨x0,hx0⟩:=hdep
  refine ⟨x0 ∘ σ,?_⟩
  simp only
  rw [Aw,hsl,hss]
  have:(x0 ∘ ⇑σ) (Ak n)=x0 p:=by simp [hσ,Ah]
  rw [this];exact hx0
 have hnc':∀ b:Bool,∃ y y':Fin n->Bool,
   (fun x => f (x ∘ σ)) (Al y b)≠(fun x => f (x ∘ σ)) (Al y' b):=by
  intro b
  obtain ⟨x,y,hxy⟩:=hnc b
  refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
  simp only
  rw [ks,ks]
  exact hxy
 obtain ⟨b,s',hs,h'⟩:=q114 n _ s hdep' hnc' hg
 refine ⟨b,s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
   (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Al y b))
    (x ∘ fun j:Fin n => σ j.castSucc))
   = fun x => f (Av x p b):=by
  funext x
  simp only
  exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''
def val (gs:List Gate) (n : ℕ) (a : ℕ):BFn n :=
 fun x => (q3 gs (Bi x)).getD a false
lemma q172 (gs:List Gate) (n : ℕ) (i:Fin n):val gs n i=fun x => x i:=by
 funext x
 unfold val
 rw [ve _ _ _ (by simp)]
 simp
lemma q60 {α:Type} (gs:List α) (p : ℕ) (g : α) (hp:gs[p]?=some g) :
  ∃ pre post,gs=pre++g::post/\pre.length=p:=by
 have hlt:p < gs.length:=(List.getElem?_eq_some_iff.1 hp).1
 have hget:gs[p]=g:=(List.getElem?_eq_some_iff.1 hp).2
 refine ⟨gs.take p,gs.drop (p+1),?_,by simp;omega⟩
 have h1:gs=gs.take p++gs.drop p:=(Bn p gs).symm
 have h2:gs.drop p=gs[p]::gs.drop (p+1):=AD hlt
 exact h1.trans (by rw [h2,hget])
lemma q103 (n : ℕ) (gs:List Gate) (p : ℕ) (g:Gate) (hp:gs[p]?=some g)
  (hlt:∀ a ∈ g.inputs,a < n+p) (x:Fin n->Bool) :
  val gs n (n+p) x=g.op.eval (g.inputs.map fun a => val gs n a x):=by
 obtain ⟨pre,post,rfl,hlen⟩:=q60 gs p g hp
 unfold val
 have h1:q3 (pre++g::post) (Bi x)=q3 post
   (q3 pre (Bi x) ++
    [g.op.eval (g.inputs.map fun i => (q3 pre (Bi x)).getD i false)]):=by
  rw [zd];rfl
 have hl:(q3 pre (Bi x)).length=n+p:=by
  rw [qu];simp [hlen]
 rw [h1,ve _ _ _ (by simp [hl]),z2 _ _ _ _ hl]
 congr 1
 apply AW
 intro a ha
 have hal:=hlt a ha
 have e1:=ve post (q3 pre (Bi x) ++
    [g.op.eval (g.inputs.map fun i => (q3 pre (Bi x)).getD i false)]) a
    (by simp [hl];omega)
 rw [e1,AG _ _ _ _ (by omega)]
def vi (n : ℕ):List Stat:=Bi fun i:Fin n => Ce (i : ℕ)
lemma q165 (n : ℕ) (y:Fin n->Bool) :
   Inv n (Bi y) (Bi y) (vi n,[]):=by
 refine ⟨by simp [vi],?_⟩
 intro i
 by_cases hlt:i < n
 . simp [vi,hlt,qn,ze,q3]
 . rw [lGD _ _ (by simp [vi];omega),
    lGD _ _ (by simp;omega)]
   exact ⟨trivial,rfl⟩
lemma q48 (n : ℕ) (f:BFn n) (s : ℕ)
  (hnc:∃ y y':Fin n->Bool,f y≠f y') (h:Aa n f s) :
  ∃ gs o,yq n gs/\gs.length<=s/\o < n+gs.length/\∀ x,val gs n o x=f x:=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set acc:=elim n C.gates (vi n,[]) with hacc
 have hinv:∀ y:Fin n->Bool,Inv n (Bi y) (q3 C.gates (Bi y)) acc :=
  fun y => j7 n _ (by simp) C.gates _ _ ok (q165 n y)
 have hcl:yq n acc.2:=by
  apply q100 n C.gates (vi n,[]) ok
  . intro i
    by_cases hlt:i < n
    . simp [vi,hlt,qn]
    . rw [lGD _ _ (by simp [vi];omega)];trivial
  . intro p g hp;simp at hp
 have hlen:acc.2.length<=s:=by
  have:=q29 n C.gates (vi n,[])
  rw [← hacc] at this
  simp only [AT,zero_add] at this
  omega
 cases hst:acc.1.getD C.output (Cd false) with
 | inl c =>
  exfalso
  obtain ⟨y,y',hne⟩:=hnc
  apply hne
  have e1:=((hinv y).2 C.output).2
  have e2:=((hinv y').2 C.output).2
  rw [hst] at e1 e2
  have h1:(q3 C.gates (Bi y)).getD C.output false=f y:=hev y
  have h2:(q3 C.gates (Bi y')).getD C.output false=f y':=hev y'
  rw [← h1,← h2,← e1,← e2];rfl
 | inr j =>
  have hj:j < n+acc.2.length:=by
    obtain ⟨y,_,_⟩:=hnc
    have:=((hinv y).2 C.output).1
    rw [hst] at this
    exact this
  refine ⟨acc.2,j,hcl,hlen,hj,?_⟩
  intro x
  have e1:=((hinv x).2 C.output).2
  rw [hst] at e1
  exact e1.trans (hev x)
def qk {α:Type} (b:Bool) (x : α) (xs:List α):List α :=
 if b then x::xs else xs
def Run {α:Type} (inv : α->α) (meet join : α->α->α) (y : α) (t : ℕ) (ws:List α):Prop :=
 ∀ P : ℕ->List α->Prop,P 0 [y] ->
  (∀ {s xs zs},List.Perm xs zs->P s xs->P s zs) ->
  (∀ {s a r} (neg save:Bool),P s ((if neg then inv a else a)::qk save a r) ->
   P (s+1) (a::r)) ->
  (∀ {s a b r} (c ka kb:Bool),
   P s ((if c then meet a b else join a b)::qk ka a (qk kb b r)) ->
   P (s+1) (a::b::r))->P t ws
lemma Run.done {α inv meet join y} : @Run α inv meet join y 0 [y]:=fun _ d _ _ _ => d
lemma Run.perm {α inv meet join y s xs zs} (p:List.Perm xs zs)
  (h : @Run α inv meet join y s xs):Run inv meet join y s zs :=
 fun P d q u b => q p (h P d q u b)
lemma Run.one {α inv meet join y s a r} (neg save:Bool)
 (h : @Run α inv meet join y s ((if neg then inv a else a)::qk save a r)) :
 Run inv meet join y (s+1) (a::r):=fun P d q u b => u neg save (h P d q u b)
lemma Run.two {α inv meet join y s a b r} (c ka kb:Bool)
 (h : @Run α inv meet join y s ((if c then meet a b else join a b)::qk ka a (qk kb b r))) :
 Run inv meet join y (s+1) (a::b::r):=fun P d q u v => v c ka kb (h P d q u v)
lemma Run.fold {α inv meet join y} {P:∀ t ws,@Run α inv meet join y t ws->Prop}
  (done:P 0 [y] Run.done)
  (perm:∀ {s xs zs} (hp:List.Perm xs zs) (h:Run inv meet join y s xs),
   P s xs h->P s zs (Run.perm hp h))
  (one:∀ {s a r} (neg save:Bool)
   (h:Run inv meet join y s ((if neg then inv a else a)::qk save a r)),
   P _ _ h->P _ _ (Run.one neg save h))
  (two:∀ {s a b r} (c ka kb:Bool)
   (h:Run inv meet join y s ((if c then meet a b else join a b)::qk ka a (qk kb b r))),
   P _ _ h->P _ _ (Run.two c ka kb h))
  {t ws} (h:Run inv meet join y t ws):P t ws h:=by
 have hex:=h (fun s xs => ∃ h':Run inv meet join y s xs,P s xs h')
  ⟨Run.done,done⟩
  (fun hp ⟨h',ih⟩ => ⟨Run.perm hp h',perm hp h' ih⟩)
  (fun n k ⟨h',ih⟩ => ⟨Run.one n k h',one n k h' ih⟩)
  (fun c a b ⟨h',ih⟩ => ⟨Run.two c a b h',two c a b h' ih⟩)
 exact hex.elim fun _ hp => hp
lemma wd {α β:Type} (e : α->β) (b:Bool) (x : α) (xs:List α) :
 (qk b x xs).map e=qk b (e x) (xs.map e):=by cases b <;> simp [qk]
lemma wa {α:Type} (b:Bool) (x a : α) (xs:List α) :
 a ∈ qk b x xs ↔ (b=true/\a=x)\/a ∈ xs:=by cases b <;> simp [qk]
lemma q36 {α:Type} (b:Bool) (x : α) (xs:List α) (h:xs.Nodup) (hx:x ∉ xs) :
   (qk b x xs).Nodup:=by
 cases b
 . simpa [qk] using h
 . simpa [qk] using And.intro hx h
lemma Run.map {α β:Type} (e : α->β) {inv : α->α} {meet join : α->α->α}
  {inv' : β->β} {meet' join' : β->β->β}
  (hi:∀ a,e (inv a)=inv' (e a)) (hm:∀ a b,e (meet a b)=meet' (e a) (e b))
  (hj:∀ a b,e (join a b)=join' (e a) (e b))
  {y : α} {s : ℕ} {ws:List α} (h:Run inv meet join y s ws) :
  Run inv' meet' join' (e y) s (ws.map e):=by
 induction h using Run.fold with
 | done => exact Run.done
 | perm hp _ ih => exact Run.perm (hp.map e) ih
 | @one s a rest neg save _ ih =>
  have e1:((if neg then inv a else a)::qk save a rest).map e
    = (if neg then inv' (e a) else e a)::qk save (e a) (rest.map e):=by
   cases neg <;> simp [wd,hi]
  rw [e1] at ih
  exact Run.one neg save ih
 | @two s a b rest conj ka kb _ ih =>
  have e1:((if conj then meet a b else join a b)::qk ka a (qk kb b rest)).map e
    = (if conj then meet' (e a) (e b) else join' (e a) (e b))
     :: qk ka (e a) (qk kb (e b) (rest.map e)):=by
   cases conj <;> simp [wd,hm,hj]
  rw [e1] at ih
  exact Run.two conj ka kb ih
def wn (n : ℕ) (gs:List Gate) (o a : ℕ):Prop :=
 ∀ P : ℕ->Prop,P o ->
  (∀ q g,gs[q]?=some g->P (n+q)->∀ u ∈ g.inputs,P u)->P a
lemma q34 (n : ℕ) (gs:List Gate) (o : ℕ):wn n gs o o :=
 fun _ ho _ => ho
lemma q33 {n : ℕ} {gs:List Gate} {o q u : ℕ} {g:Gate}
  (hq:gs[q]?=some g) (hr:wn n gs o (n+q)) (hu:u ∈ g.inputs) :
  wn n gs o u :=
 fun P ho hs => hs q g hq (hr P ho hs) u hu
lemma q66 {n : ℕ} {gs:List Gate} {o a : ℕ} (h:wn n gs o a) :
   a=o\/∃ q g,gs[q]?=some g/\a ∈ g.inputs/\wn n gs o (n+q):=by
 apply h (fun x => x=o\/∃ q g,gs[q]?=some g/\x ∈ g.inputs/\wn n gs o (n+q))
 . exact Ca rfl
 . intro q g hq hP u hu
   refine Cb ⟨q,g,hq,hu,?_⟩
   rcases hP with rfl | ⟨q',g',hq',hin',hr'⟩
   . exact q34 n gs (n+q)
   . exact q33 hq' hr' hin'
def q11 (n : ℕ) (gs:List Gate) (o p a : ℕ):Prop :=
 a=o\/∃ q,p<=q/\∃ g,gs[q]?=some g/\a ∈ g.inputs/\wn n gs o (n+q)
open Classical in
noncomputable def liveList (gs:List Gate) (n o p : ℕ):List ℕ :=
 (Bl (n+p)).filter (fun a => decide (q11 n gs o p a))
lemma qw (gs:List Gate) (n o p a : ℕ) :
  a ∈ liveList gs n o p ↔ a < n+p/\q11 n gs o p a:=by
 simp [liveList]
lemma vy (gs:List Gate) (n o p : ℕ):(liveList gs n o p).Nodup :=
 List.Nodup.filter _ List.nodup_range
abbrev invF {n : ℕ}:BFn n->BFn n:=fun a x => !a x
abbrev meetF {n : ℕ}:BFn n->BFn n->BFn n:=fun a b x => a x&&b x
abbrev joinF {n : ℕ}:BFn n->BFn n->BFn n:=fun a b x => a x||b x
lemma q73 (n : ℕ) (gs:List Gate) (o : ℕ) (hcl:yq n gs)
   (p : ℕ) (g:Gate) (hg:gs[p]?=some g) (hr:wn n gs o (n+p)) (a : ℕ) :
   a ∈ liveList gs n o (p+1) ↔
     a=n+p\/(a ∈ liveList gs n o p/\(a ∈ g.inputs->q11 n gs o (p+1) a)):=by
 rw [qw,qw]
 constructor
 . rintro ⟨hlt,hl⟩
   by_cases ha:a=n+p
   . exact Ca ha
   . refine Cb ⟨⟨by omega,?_⟩,fun _ => hl⟩
     rcases hl with h | ⟨q,hq,g',hg',hin,hrq⟩
     . exact Ca h
     . exact Cb ⟨q,by omega,g',hg',hin,hrq⟩
 . rintro (rfl | ⟨⟨hlt,hl⟩,himp⟩)
   . refine ⟨by omega,?_⟩
     rcases q66 hr with h | ⟨q,g',hg',hin,hrq⟩
     . exact Ca h
     . refine Cb ⟨q,?_,g',hg',hin,hrq⟩
       have:=j2 (hcl q g' hg') _ hin
       omega
   . refine ⟨by omega,?_⟩
     rcases hl with h | ⟨q,hq,g',hg',hin,hrq⟩
     . exact Ca h
     . by_cases hqp:q=p
       . subst hqp
         rw [hg] at hg'
         cases hg'
         exact himp hin
       . exact Cb ⟨q,by omega,g',hg',hin,hrq⟩
def gfn {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)):BFn n :=
 fun x => A.any (fun a => x a)||E.any (fun e => x e.1&&x e.2)
def j9 {α:Type} [BEq α]:List α->List α->List α
 | [],acc => acc.reverse
 | a::t,acc => if acc.contains a then j9 t acc else j9 t (a::acc)
def q206 {α:Type} [BEq α] (l:List α):List α:=j9 l []
lemma ww {α:Type} [DecidableEq α]:∀ (l acc:List α) (x : α),
  x ∈ j9 l acc ↔ x ∈ l\/x ∈ acc
 | [],acc,x => by simp [j9]
 | a::t,acc,x => by
  simp only [j9]
  by_cases h:acc.contains a=true
  . simp only [h,↓reduceIte,ww,lMM]
    have ha:a ∈ acc:=by simpa using h
    constructor
    . rintro (ht | hacc)
      . exact Ca (Cb ht)
      . exact Cb hacc
    . rintro ((rfl | ht) | hacc)
      . exact Cb ha
      . exact Ca ht
      . exact Cb hacc
  . simp only [h,bFT,↓reduceIte,ww,lMM]
    tauto
lemma q23 {α:Type} [DecidableEq α] (l:List α) (x : α) :
  x ∈ q206 l ↔ x ∈ l:=by
 simpa [q206] using ww l [] x
def fix0A {n : ℕ} (A:List (Fin n)) (p:Fin n):List (Fin n) :=
 A.filter (·!=p)
def fix0E {n : ℕ} (E:List (Fin n × Fin n)) (p:Fin n):List (Fin n × Fin n) :=
 E.filter (fun e => e.1!=p&&e.2!=p)
def nbrs {n : ℕ} (E:List (Fin n × Fin n)) (p:Fin n):List (Fin n) :=
 E.filterMap (fun e => if e.1==p then some e.2 else if e.2==p then some e.1 else none)
def fix1A {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n):List (Fin n) :=
 q206 (A++nbrs E p)
def fix1E {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n):List (Fin n × Fin n) :=
 let A1:=fix1A A E p
 E.filter (fun e => e.1!=p&&e.2!=p&&!A1.contains e.1&&!A1.contains e.2)
def Dh {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n):Bool :=
 A.contains p ||
  (E.all (fun e => e.1!=e.2) &&
   E.any (fun e => (e.1==p&&!A.contains e.2)||(e.2==p&&!A.contains e.1)))
def Eu {n k : ℕ} (E:List (Fin n × Fin n)) (Eb:List (Fin k × Fin k)) (π:Fin n->Fin k):Bool :=
 E.all (fun e => Eb.any (fun e' => (π e.1==e'.1&&π e.2==e'.2)||(π e.1==e'.2&&π e.2==e'.1))) &&
 Eb.all (fun e' => E.any (fun e => (π e.1==e'.1&&π e.2==e'.2)||(π e.1==e'.2&&π e.2==e'.1)))
lemma q176 {n : ℕ} (A:List (Fin n)) (hnd:A.Nodup) :
  ∀ s : ℕ,Aa n (gfn A []) s->A.length - 1<=s:=by
 intro s h
 have hd:=q117 n (gfn A []) A.toFinset (by
  intro i hi
  have hiA:i ∈ A:=List.mem_toFinset.1 hi
  refine ⟨fun _ => false,?_⟩
  have h0:gfn A [] (fun _ => false)=false:=by simp [gfn]
  have h1:gfn A [] (Av (fun _ => false) i true)=true:=by
   simp only [gfn,AA,Ae,lAN]
   exact ⟨i,hiA,by simp⟩
  simpa [h0,h1]) s h
 rw [List.toFinset_card_of_nodup hnd] at hd
 omega
lemma q99 {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n))
  (h:(!A.isEmpty||!E.isEmpty)=true) :
  ∃ x y:Fin n->Bool,gfn A E x≠gfn A E y:=by
 refine ⟨fun _ => false,fun _ => true,?_⟩
 have h0:gfn A E (fun _ => false)=false:=by simp [gfn]
 have h1:gfn A E (fun _ => true)=true:=by
  cases A with
  | cons a t => simp [gfn]
  | nil =>
   cases E with
   | nil => simp at h
   | cons e t => simp [gfn]
 rw [h0,h1];decide
lemma q154 {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n)
   (h:Dh A E p=true) :
   ∃ x:Fin n->Bool,gfn A E (Av x p (!x p))≠gfn A E x:=by
 simp only [Dh,bOT,bAT,AC,decide_eq_true_eq,
   lAL,lAN,bne_iff_ne,beq_iff_eq,bNT,
   decide_eq_false_iff_not] at h
 rcases h with hpA | ⟨hloop,⟨e,heE,⟨rfl,hqA⟩ | ⟨rfl,hqA⟩⟩⟩
 . refine ⟨fun _ => false,?_⟩
   have h0:gfn A E (fun _ => false)=false:=by simp [gfn]
   have h1:gfn A E (Av (fun _ => false) p true)=true:=by
    simp only [gfn,bOT,lAN]
    exact Ca ⟨p,hpA,by simp⟩
   simpa [h0,h1]
 . have hne:e.1≠e.2:=hloop e heE
   refine ⟨fun i => decide (i=e.2),?_⟩
   have h0:gfn A E (fun i => decide (i=e.2))=false:=by
    simp only [gfn,Ad,List.any_eq_false,decide_eq_true_eq,bAT]
    refine ⟨fun a ha hEq => hqA (hEq ▸ ha),fun e' he' => ?_⟩
    intro ⟨h1,h2⟩
    exact hloop e' he' (h1.trans h2.symm)
   have h1:gfn A E (Av (fun i => decide (i=e.2)) e.1 (!decide (e.1=e.2)))=true:=by
    simp only [gfn,bOT,lAN,bAT]
    refine Cb ⟨e,heE,?_,?_⟩
    . simp [hne]
    . simp [fUN (Ne.symm hne)]
   rw [h0,h1];decide
 . have hne:e.1≠e.2:=hloop e heE
   refine ⟨fun i => decide (i=e.1),?_⟩
   have h0:gfn A E (fun i => decide (i=e.1))=false:=by
    simp only [gfn,Ad,List.any_eq_false,decide_eq_true_eq,bAT]
    refine ⟨fun a ha hEq => hqA (hEq ▸ ha),fun e' he' => ?_⟩
    intro ⟨h1,h2⟩
    exact hloop e' he' (h1.trans h2.symm)
   have h1:gfn A E (Av (fun i => decide (i=e.1)) e.2 (!decide (e.2=e.1)))=true:=by
    simp only [gfn,bOT,lAN,bAT]
    refine Cb ⟨e,heE,?_,?_⟩
    . simp [fUN hne]
    . simp [Ne.symm hne]
   rw [h0,h1];decide
lemma zo {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n) :
   (fun x => gfn A E (Av x p false))=gfn (fix0A A p) (fix0E E p):=by
 funext x
 apply Bool.eq_iff_iff.2
 simp only [gfn,fix0A,fix0E,bOT,lAN,List.mem_filter,
   bAT,bne_iff_ne]
 constructor
 . rintro (⟨a,ha,hxa⟩ | ⟨e,he,h1,h2⟩)
   . by_cases hap:a=p
     . subst hap;simp at hxa
     . exact Ca ⟨a,⟨ha,hap⟩,by simpa [fUN hap] using hxa⟩
   . by_cases h1p:e.1=p
     . rw [h1p,fUS] at h1;cases h1
     . by_cases h2p:e.2=p
       . rw [h2p,fUS] at h2;cases h2
       . exact Cb ⟨e,⟨he,h1p,h2p⟩,
         by simpa [fUN h1p] using h1,
         by simpa [fUN h2p] using h2⟩
 . rintro (⟨a,⟨ha,hap⟩,hxa⟩ | ⟨e,⟨he,h1p,h2p⟩,h1,h2⟩)
   . exact Ca ⟨a,ha,by simpa [fUN hap] using hxa⟩
   . exact Cb ⟨e,he,
       by simpa [fUN h1p] using h1,
       by simpa [fUN h2p] using h2⟩
lemma q109 {n : ℕ} (E:List (Fin n × Fin n)) (p q:Fin n) :
   q ∈ nbrs E p ↔ ∃ e ∈ E,(e.1=p/\e.2=q)\/(e.1≠p/\e.2=p/\e.1=q):=by
 simp only [nbrs,List.mem_filterMap,beq_iff_eq]
 constructor
 . rintro ⟨e,he,h⟩
   split_ifs at h with h1 h2
   . cases h;exact ⟨e,he,Ca ⟨h1,rfl⟩⟩
   . cases h;exact ⟨e,he,Cb ⟨h1,h2,rfl⟩⟩
 . rintro ⟨e,he,⟨h1,h2⟩ | ⟨h1,h2,h3⟩⟩
   . exact ⟨e,he,by rw [if_pos h1,h2]⟩
   . exact ⟨e,he,by rw [if_neg h1,if_pos h2,h3]⟩
lemma kx {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n)
   (hpA : !A.contains p=true) (hloop:E.all (fun e => e.1!=e.2)=true) :
   (fun x => gfn A E (Av x p true))=gfn (fix1A A E p) (fix1E A E p):=by
 have hpnot:p ∉ A:=by simpa [AC] using hpA
 have hne:∀ e ∈ E,e.1≠e.2:=by simpa [lAL,bne_iff_ne] using hloop
 funext x
 apply Bool.eq_iff_iff.2
 simp only [gfn,fix1E,bOT,lAN,bAT,List.mem_filter,
   bne_iff_ne,bNT,AC,decide_eq_false_iff_not]
 constructor
 . rintro (⟨a,ha,hxa⟩ | ⟨e,he,h1,h2⟩)
   . have hap:a≠p:=fun h => hpnot (h ▸ ha)
     refine Ca ⟨a,?_,by simpa [fUN hap] using hxa⟩
     rw [fix1A,q23];exact Ba _ ha
   . by_cases h1p:e.1=p
     . have h2p:e.2≠p:=fun h => hne e he (h1p.trans h.symm)
       refine Ca ⟨e.2,?_,by simpa [fUN h2p] using h2⟩
       rw [fix1A,q23];exact Bb _ ((q109 E p e.2).2 ⟨e,he,Ca ⟨h1p,rfl⟩⟩)
     . by_cases h2p:e.2=p
       . refine Ca ⟨e.1,?_,by simpa [fUN h1p] using h1⟩
         rw [fix1A,q23];exact Bb _ ((q109 E p e.1).2 ⟨e,he,Cb ⟨h1p,h2p,rfl⟩⟩)
       . have hx1:x e.1=true:=by simpa [fUN h1p] using h1
         have hx2:x e.2=true:=by simpa [fUN h2p] using h2
         by_cases m1:e.1 ∈ fix1A A E p
         . exact Ca ⟨e.1,m1,hx1⟩
         . by_cases m2:e.2 ∈ fix1A A E p
           . exact Ca ⟨e.2,m2,hx2⟩
           . exact Cb ⟨e,⟨he,⟨⟨h1p,h2p⟩,m1⟩,m2⟩,hx1,hx2⟩
 . rintro (⟨a,ha,hxa⟩ | ⟨e,⟨he,⟨⟨h1p,h2p⟩,_⟩,_⟩,hx1,hx2⟩)
   . rw [fix1A,q23,List.mem_append] at ha
     rcases ha with haA | han
     . have hap:a≠p:=fun h => hpnot (h ▸ haA)
       exact Ca ⟨a,haA,by simpa [fUN hap] using hxa⟩
     . obtain ⟨e,he,⟨h1,rfl⟩ | ⟨h1,h2,rfl⟩⟩:=(q109 E p a).1 han
       . have h2p:e.2≠p:=fun h => hne e he (h1.trans h.symm)
         exact Cb ⟨e,he,by simp [h1],by simpa [fUN h2p] using hxa⟩
       . exact Cb ⟨e,he,by simpa [fUN h1] using hxa,by simp [h2]⟩
   . exact Cb ⟨e,he,
       by simpa [fUN h1p] using hx1,
       by simpa [fUN h2p] using hx2⟩
lemma q190 {n : ℕ} (A:List (Fin (n+1))) (E:List (Fin (n+1) × Fin (n+1)))
  (p:Fin (n+1)) (A':List (Fin (n+1))) (E':List (Fin (n+1) × Fin (n+1))) (k : ℕ)
  (hdep:Dh A E p=true)
  (hA:A'=fix0A A p) (hE:E'=fix0E E p)
  (hnc:(!A'.isEmpty||!E'.isEmpty)=true)
  (ih:∀ s,Aa (n+1) (gfn A' E') s->k<=s) :
  ∀ s,Aa (n+1) (gfn A E) s->k+1<=s:=by
 intro s h
 have hres:(fun x => gfn A E (Av x p false))=gfn A' E':=by
  rw [hA,hE];exact zo A E p
 have hnc':∃ x y,gfn A E (Av x p false)≠gfn A E (Av y p false):=by
  obtain ⟨x,y,hxy⟩:=q99 A' E' hnc
  exact ⟨x,y,by simpa [congrFun hres] using hxy⟩
 obtain ⟨s',hs',h'⟩:=q70 n (gfn A E) p false s (q154 A E p hdep) hnc' h
 rw [hres] at h'
 have:=ih s' h'
 omega
lemma q189 {n : ℕ} (A:List (Fin (n+1))) (E:List (Fin (n+1) × Fin (n+1)))
  (p:Fin (n+1)) (A':List (Fin (n+1))) (E':List (Fin (n+1) × Fin (n+1))) (k : ℕ)
  (hdep:Dh A E p=true)
  (hpA : !A.contains p=true) (hloop:E.all (fun e => e.1!=e.2)=true)
  (hA:A'=fix1A A E p) (hE:E'=fix1E A E p)
  (hnc:(!A'.isEmpty||!E'.isEmpty)=true)
  (ih:∀ s,Aa (n+1) (gfn A' E') s->k<=s) :
  ∀ s,Aa (n+1) (gfn A E) s->k+1<=s:=by
 intro s h
 have hres:(fun x => gfn A E (Av x p true))=gfn A' E':=by
  rw [hA,hE];exact kx A E p hpA hloop
 have hnc':∃ x y,gfn A E (Av x p true)≠gfn A E (Av y p true):=by
  obtain ⟨x,y,hxy⟩:=q99 A' E' hnc
  exact ⟨x,y,by simpa [congrFun hres] using hxy⟩
 obtain ⟨s',hs',h'⟩:=q70 n (gfn A E) p true s (q154 A E p hdep) hnc' h
 rw [hres] at h'
 have:=ih s' h'
 omega
lemma q155 {n : ℕ} (A:List (Fin (n+1))) (E:List (Fin (n+1) × Fin (n+1)))
  (p:Fin (n+1))
  (A0:List (Fin (n+1))) (E0:List (Fin (n+1) × Fin (n+1)))
  (A1:List (Fin (n+1))) (E1:List (Fin (n+1) × Fin (n+1))) (k : ℕ)
  (hdep:Dh A E p=true)
  (hpA : !A.contains p=true) (hloop:E.all (fun e => e.1!=e.2)=true)
  (hA0:A0=fix0A A p) (hE0:E0=fix0E E p)
  (hA1:A1=fix1A A E p) (hE1:E1=fix1E A E p)
  (hnc0:(!A0.isEmpty||!E0.isEmpty)=true)
  (hnc1:(!A1.isEmpty||!E1.isEmpty)=true)
  (ih0:∀ s,Aa (n+1) (gfn A0 E0) s->k<=s)
  (ih1:∀ s,Aa (n+1) (gfn A1 E1) s->k<=s) :
  ∀ s,Aa (n+1) (gfn A E) s->k+2<=s:=by
 intro s h
 have hres0:(fun x => gfn A E (Av x p false))=gfn A0 E0:=by
  rw [hA0,hE0];exact zo A E p
 have hres1:(fun x => gfn A E (Av x p true))=gfn A1 E1:=by
  rw [hA1,hE1];exact kx A E p hpA hloop
 have hnc:∀ b:Bool,∃ x y,gfn A E (Av x p b)≠gfn A E (Av y p b):=by
  intro b
  cases b with
  | false =>
   obtain ⟨x,y,hxy⟩:=q99 A0 E0 hnc0
   exact ⟨x,y,by simpa [congrFun hres0] using hxy⟩
  | true =>
   obtain ⟨x,y,hxy⟩:=q99 A1 E1 hnc1
   exact ⟨x,y,by simpa [congrFun hres1] using hxy⟩
 obtain ⟨b,s',hs',h'⟩:=q141 n (gfn A E) p s (q154 A E p hdep) hnc h
 cases b with
 | false => rw [hres0] at h';have:=ih0 s' h';omega
 | true => rw [hres1] at h';have:=ih1 s' h';omega
lemma q204 {n k : ℕ} (E:List (Fin n × Fin n)) (Eb:List (Fin k × Fin k))
   (π:Fin n->Fin k) (hiso:Eu E Eb π=true) :
   (fun y:Fin k->Bool => gfn [] E (y ∘ π))=gfn [] Eb:=by
 simp only [Eu,bAT,lAL,lAN,
   bOT,beq_iff_eq] at hiso
 obtain ⟨h1,h2⟩:=hiso
 funext y
 apply Bool.eq_iff_iff.2
 simp only [gfn,AA,Bool.false_or,lAN,bAT,Au]
 constructor
 . rintro ⟨e,he,hy1,hy2⟩
   obtain ⟨e',he',⟨a,b⟩ | ⟨a,b⟩⟩:=h1 e he
   . exact ⟨e',he',a ▸ hy1,b ▸ hy2⟩
   . exact ⟨e',he',b ▸ hy2,a ▸ hy1⟩
 . rintro ⟨e',he',hy1,hy2⟩
   obtain ⟨e,he,⟨a,b⟩ | ⟨a,b⟩⟩:=h2 e' he'
   . exact ⟨e,he,a.symm ▸ hy1,b.symm ▸ hy2⟩
   . exact ⟨e,he,a.symm ▸ hy2,b.symm ▸ hy1⟩
lemma q191 {n k val : ℕ} (E:List (Fin n × Fin n)) (Eb:List (Fin k × Fin k))
  (π:Fin n->Fin k) (hiso:Eu E Eb π=true)
  (hb:∀ s : ℕ,Aa k (gfn [] Eb) s->val<=s) :
  ∀ s : ℕ,Aa n (gfn [] E) s->val<=s:=by
 intro s h
 have h':=yn π (gfn [] E) s h
 rw [q204 E Eb π hiso] at h'
 exact hb s h'
lemma q202 {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
  xs.length<=s+1:=by
 induction h using Run.fold with
 | done => simp
 | perm hp _ ih => rwa [← hp.length_eq]
 | one neg save h ih => cases save <;> simp_all [qk] <;> omega
 | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [qk] <;> omega
lemma q101 {m : ℕ} {g:Gate} (h:q161 m g):NOk g:=by
 rcases h with ⟨hop,j,_,hin⟩ | ⟨hop,j,k,_,_,hin⟩
 . exact ⟨⟨by simp [hop],by simp [hin]⟩,fun _ => by simp [hin]⟩
 . refine ⟨⟨?_,by simp [hin]⟩,fun hnot => ?_⟩
   . rcases hop with h1 | h1 <;> simp [h1]
   . rcases hop with h1 | h1 <;> rw [h1] at hnot <;> cases hnot
lemma ja {n : ℕ} {gs:List Gate} (h:yq n gs):∀ g ∈ gs,NOk g:=by
 intro g hg
 obtain ⟨p,hp,rfl⟩:=AP hg
 exact q101 (h p gs[p] (AM hp))
lemma q157 {n : ℕ} {gs:List Gate} (h:yq n gs) (p : ℕ):yq n (gs.take p):=by
 intro q g hq
 have hlt:q < (gs.take p).length:=(List.getElem?_eq_some_iff.1 hq).1
 have hqp:q < p:=by simp at hlt;omega
 rw [List.getElem?_take_of_lt hqp] at hq
 exact h q g hq
def InvR (R : ℕ->Prop) (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length /\
 (∀ i : ℕ,qn (n+acc.2.length) (acc.1.getD i (Cd false))) /\
 (∀ i : ℕ,R i->ze (q3 acc.2 y) (acc.1.getD i (Cd false))=w.getD i false)
lemma q175 (R : ℕ->Prop) (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
  ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g) ->
    (∀ q g,gs[q]?=some g->R (acc.1.length+q)->∀ a ∈ g.inputs,R a) ->
    InvR R n y w acc ->
    InvR R n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ _ h;exact h
 | cons g gs ih =>
  intro w acc hok hR h
  apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
    (fun g' hg' => hok g' (Bc _ hg'))
  . intro q g' hq hRq a ha
    have hlen:(qa n acc g).1.length=acc.1.length+1:=by simp [qa]
    rw [hlen] at hRq
    exact hR (q+1) g' (by simpa using hq) (by simpa [nAA,nAC 1 q] using hRq) a ha
  . obtain ⟨hl,hv,he⟩:=h
    set w':=q3 acc.2 y with hw'
    have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
    set ins:=g.inputs.map fun i => acc.1.getD i (Cd false) with hins
    have hgok:=hok g Bd
    have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
        rw [lw'];exact hv a)
    rw [lw'] at hs
    set r:=qg g.op (n+acc.2.length) ins with hr
    have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
      rw [zd]
    obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
    refine ⟨by simp [qa,hl],?_,?_⟩
    . intro i
      show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Cd false))
      rw [lLA,← nAA]
      by_cases hil:i=acc.1.length
      . subst hil;rw [z0];exact hs.1
      . rw [q8 _ _ _ _ hil];exact km (by omega) _ (hv i)
    . intro i hi
      show ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Cd false))=_
      rw [hnew]
      by_cases hil:i=acc.1.length
      . subst hil
        rw [z0,hl,z0,hs.2]
        congr 1
        rw [hins,lMMp]
        apply AW
        intro a ha
        exact he a (hR 0 g rfl (by simpa using hi) a ha)
      . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
        rw [ht,jg _ _ _ (by rw [lw'];exact hv i)]
        exact he i hi
lemma y7 (n : ℕ) (f:BFn n) (pre post:List Gate) (g:Gate) (o : ℕ)
  (hcl:yq n (pre++g::post)) (ho:o < n+(pre++g::post).length)
  (hev:∀ x,val (pre++g::post) n o x=f x)
  (hnc:∃ y y':Fin n->Bool,f y≠f y')
  (st:Stat) (hstV:qn (n+pre.length) st)
  (hcond:(∀ x,ze (q3 pre (Bi x)) st=val (pre++g::post) n (n+pre.length) x) \/
           ¬ wn n (pre++g::post) o (n+pre.length)) :
  ∃ gs' o',yq n gs'/\gs'.length<=pre.length+post.length /\
    o' < n+gs'.length/\∀ x,val gs' n o' x=f x:=by
 set gs:=pre++g::post with hgs
 set p:=pre.length with hp
 set acc0:List Stat × List Gate:=(vi (n+p)++[st],pre) with hacc0
 set acc:=elim n post acc0 with hacc
 have hok_post:∀ g' ∈ post,Ok g':=fun g' hg' =>
  (ja hcl g' (Bb _ (Bc _ hg'))).1
 have hcl_pre:yq n pre:=by
  have:pre=gs.take p:=by simp [hgs,hp]
  rw [this];exact q157 hcl p
 have hv0:∀ i,qn (n+acc0.2.length) (acc0.1.getD i (Cd false)):=by
  intro i
  simp only [hacc0,hp]
  by_cases hip:i=n+pre.length
  . subst hip;rw [z2 _ _ _ _ (by simp [vi])];exact hstV
  . rw [q8 _ _ _ _ (by simp [vi];omega)]
    by_cases hlt:i < n+pre.length
    . simp [vi,hlt,qn]
    . rw [lGD _ _ (by simp [vi];omega)];trivial
 have hcl':yq n acc.2:=q100 n post acc0 hok_post hv0 hcl_pre
 have hlen':acc.2.length<=pre.length+post.length:=by
  simpa [hacc,hacc0] using q29 n post acc0
 have hinv_all:∀ x:Fin n->Bool,
    qn (n+acc.2.length) (acc.1.getD o (Cd false)) /\
    ze (q3 acc.2 (Bi x)) (acc.1.getD o (Cd false))=f x:=by
  intro x
  have hsplit:q3 gs (Bi x)=q3 post (q3 (pre++[g]) (Bi x)):=by
    have:gs=(pre++[g])++post:=by simp [hgs]
    rw [this,zd]
  have hl1:(q3 (pre++[g]) (Bi x)).length=n+p+1:=by
    rw [qu];simp [hp];omega
  have hval_lt:∀ i < n+p,(q3 (pre++[g]) (Bi x)).getD i false =
      (q3 pre (Bi x)).getD i false:=by
    intro i hi
    rw [zd,ve _ _ _ (by rw [qu];simp;omega)]
  rcases hcond with hval_eq | hdead
  . have hinv0:Inv n (Bi x) (q3 (pre++[g]) (Bi x)) acc0:=by
      refine ⟨by simp [hacc0,vi,hl1],?_⟩
      intro i
      refine ⟨hv0 i,?_⟩
      simp only [hacc0]
      by_cases hip:i=n+p
      . subst hip
        rw [z2 _ _ _ _ (by simp [vi])]
        have h1:=hval_eq x
        unfold val at h1
        rw [hsplit,ve _ _ _ (by omega)] at h1
        exact h1
      . rw [q8 _ _ _ _ (by simp [vi];omega)]
        by_cases hlt:i < n+p
        . simp only [vi,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hlt,↓reduceDIte,
            Option.getD_some,ze]
          exact (hval_lt i hlt).symm
        . rw [lGD _ _ (by simp [vi];omega),
             lGD _ _ (by omega)];rfl
    have hres:=j7 n (Bi x) (by simp) post _ acc0 hok_post hinv0
    rw [← hsplit] at hres
    have h1:=hres.2 o
    exact ⟨h1.1,h1.2.trans (hev x)⟩
  . have hinv0:InvR (wn n gs o) n (Bi x) (q3 (pre++[g]) (Bi x)) acc0:=by
      refine ⟨by simp [hacc0,vi,hl1],hv0,?_⟩
      intro i hi
      simp only [hacc0]
      have hne:i≠n+p:=fun e => hdead (e ▸ hi)
      rw [q8 _ _ _ _ (by simp [vi];omega)]
      by_cases hlt:i < n+p
      . simp only [vi,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hlt,↓reduceDIte,
          Option.getD_some,ze]
        exact (hval_lt i hlt).symm
      . rw [lGD _ _ (by simp [vi];omega),
            lGD _ _ (by omega)];rfl
    have hR:∀ q g',post[q]?=some g'->wn n gs o (acc0.1.length+q)->∀ a ∈ g'.inputs,wn n gs o a:=by
      intro q g' hq hRq a ha
      have hidx:gs[p+1+q]?=some g':=by
        have:gs=(pre++[g])++post:=by simp [hgs]
        rw [this,AK (by simp [hp])]
        simpa [hp,Nat.add_sub_cancel_left] using hq
      have hlen0:acc0.1.length=n+p+1:=by simp [hacc0,vi]
      rw [hlen0] at hRq
      exact q33 hidx (by simpa [nAA] using hRq) ha
    have hres:=q175 (wn n gs o) n (Bi x) (by simp) post _ acc0 hok_post hR hinv0
    rw [← hsplit] at hres
    exact ⟨hres.2.1 o,(hres.2.2 o (q34 n gs o)).trans (hev x)⟩
 cases hst:acc.1.getD o (Cd false) with
 | inl c =>
  exfalso
  obtain ⟨y,y',hne⟩:=hnc
  apply hne
  have e1:=(hinv_all y).2
  have e2:=(hinv_all y').2
  rw [hst] at e1 e2
  exact e1.symm.trans e2
 | inr j =>
  obtain ⟨y,_,_⟩:=hnc
  have hj:=(hinv_all y).1
  rw [hst] at hj
  refine ⟨acc.2,j,hcl',hlen',hj,?_⟩
  intro x
  have e:=(hinv_all x).2
  rw [hst] at e
  exact e
structure Cl (n : ℕ) (f:BFn n) (gs:List Gate) (o : ℕ):Prop where
 hcl:yq n gs
 ho:o < n+gs.length
 hev:∀ x,val gs n o x=f x
 hreach:∀ p < gs.length,wn n gs o (n+p)
 hncG:∀ p < gs.length,∀ c:Bool,val gs n (n+p)≠fun _ => c
 hndup:∀ p < gs.length,∀ u < n+p,val gs n (n+p)≠val gs n u
open Classical in
lemma q56 (n : ℕ) (f:BFn n) (s : ℕ)
   (hnc:∃ y y':Fin n->Bool,f y≠f y') (h:Aa n f s) :
   ∃ gs o,Cl n f gs o/\gs.length<=s:=by
 have hex:∃ k,∃ gs o,yq n gs/\gs.length=k/\o < n+gs.length/\∀ x,val gs n o x=f x:=by
   obtain ⟨gs,o,hcl,hlen,ho,hev⟩:=q48 n f s hnc h
   exact ⟨gs.length,gs,o,hcl,rfl,ho,hev⟩
 set k:=Nat.find hex with hk
 obtain ⟨gs,o,hcl,hlen,ho,hev⟩:=BD hex
 have hle:k<=s:=by
   obtain ⟨gs0,o0,hcl0,hlen0,ho0,hev0⟩:=q48 n f s hnc h
   exact le_trans (BC hex ⟨gs0,o0,hcl0,rfl,ho0,hev0⟩) hlen0
 have hmin:∀ gs' o',yq n gs'->o' < n+gs'.length->(∀ x,val gs' n o' x=f x)->gs.length<=gs'.length:=by
   intro gs' o' hcl' ho' hev'
   rw [hlen]
   exact BC hex ⟨gs',o',hcl',rfl,ho',hev'⟩
 refine ⟨gs,o,⟨hcl,ho,hev,?_,?_,?_⟩,by omega⟩
 . intro p hp
   by_contra hnr
   obtain ⟨g0,hg0⟩:∃ g0,gs[p]?=some g0:=⟨gs[p],AM hp⟩
   obtain ⟨pre,post,hgs,hpl⟩:=q60 gs p g0 hg0
   subst hpl;subst hgs
   obtain ⟨gs',o',hcl',hlen',ho',hev'⟩ :=
    y7 n f pre post g0 o hcl ho hev hnc (Cd false) trivial (Cb hnr)
   have:=hmin gs' o' hcl' ho' hev'
   simp at this;omega
 . intro p hp c heqc
   obtain ⟨g0,hg0⟩:∃ g0,gs[p]?=some g0:=⟨gs[p],AM hp⟩
   obtain ⟨pre,post,hgs,hpl⟩:=q60 gs p g0 hg0
   subst hpl;subst hgs
   obtain ⟨gs',o',hcl',hlen',ho',hev'⟩ :=
    y7 n f pre post g0 o hcl ho hev hnc (Cd c) trivial
     (Ca fun x => by rw [heqc];rfl)
   have:=hmin gs' o' hcl' ho' hev'
   simp at this;omega
 . intro p hp u hu hequ
   obtain ⟨g0,hg0⟩:∃ g0,gs[p]?=some g0:=⟨gs[p],AM hp⟩
   obtain ⟨pre,post,hgs,hpl⟩:=q60 gs p g0 hg0
   subst hpl;subst hgs
   obtain ⟨gs',o',hcl',hlen',ho',hev'⟩ :=
    y7 n f pre post g0 o hcl ho hev hnc (Ce u) hu
     (Ca fun x => by
      rw [hequ];unfold val
      rw [zd,ve _ _ _ (by rw [qu];simp;omega)];rfl)
   have:=hmin gs' o' hcl' ho' hev'
   simp at this;omega
def wf (n : ℕ) (v:Fin n):List Stat :=
 Bi fun i:Fin n => if i=v then Cd false else Ce (i : ℕ)
lemma q139 (n : ℕ) (v:Fin n) (x:Fin n->Bool) :
   Inv n (Bi x) (Bi (Av x v false)) (wf n v,[]):=by
 refine ⟨by simp [wf],?_⟩
 intro i
 by_cases hlt:i < n
 . by_cases hiv:(⟨i,hlt⟩:Fin n)=v
   . subst hiv;simp [wf,hlt,qn,ze]
   . simp [wf,hlt,hiv,qn,ze,q3,fUN hiv]
 . rw [lGD _ _ (by simp [wf];omega),
     lGD _ _ (by simp;omega)]
   exact ⟨trivial,rfl⟩
lemma wz (n : ℕ) (f:BFn n) (gs:List Gate) (o : ℕ) (v:Fin n) (B : ℕ)
  (hcl:yq n gs) (hev:∀ x,val gs n o x=f x)
  (hnc0:∃ x y:Fin n->Bool,f (Av x v false)≠f (Av y v false))
  (hlb:∀ s',Aa n (fun x => f (Av x v false)) s'->B<=s') :
  (∀ c,(elim n gs (wf n v,[])).1.getD o (Cd false)≠Cd c) /\
  B<=(elim n gs (wf n v,[])).2.length:=by
 set acc:=elim n gs (wf n v,[]) with hacc
 have hinv:∀ x,Inv n (Bi x) (q3 gs (Bi (Av x v false))) acc :=
  fun x => j7 n _ (by simp) gs _ _ (fun g hg => (ja hcl g hg).1) (q139 n v x)
 have hval:∀ x,ze (q3 acc.2 (Bi x)) (acc.1.getD o (Cd false))
   = f (Av x v false):=fun x => ((hinv x).2 o).2.trans (hev _)
 have hno:∀ c,acc.1.getD o (Cd false)≠Cd c:=by
  intro c hc
  obtain ⟨x,y,hne⟩:=hnc0
  apply hne
  rw [← hval x,← hval y,hc];rfl
 refine ⟨hno,?_⟩
 cases hst:acc.1.getD o (Cd false) with
 | inl c => exact absurd hst (hno c)
 | inr j =>
  apply hlb acc.2.length
  refine ⟨⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
  intro x;have:=hval x;rw [hst] at this;exact this
lemma k3 (n u w : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
  (∀ g ∈ gs,NOk g)->u < acc.1.length->w < acc.1.length ->
  (∃ cu,acc.1.getD u (Cd false)=Cd cu) ->
  (∃ cw,acc.1.getD w (Cd false)=Cd cw) ->
  (∃ g₁ ∈ gs,u ∈ g₁.inputs) ->
  (∃ g₂ ∈ gs,w ∈ g₂.inputs) ->
  (∀ g ∈ gs,¬ (u ∈ g.inputs/\w ∈ g.inputs)) ->
  (elim n gs acc).2.length+2<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ _ _ h1 _ _;obtain ⟨g,hg,_⟩:=h1;simp at hg
 | cons g gs ih =>
  intro acc hok hu hw hcu hcw hg1 hg2 hdisj
  rw [k4,lLC]
  have hgn:NOk g:=hok g Bd
  have hgsn:∀ g' ∈ gs,NOk g':=fun g' hg' => hok g' (Bc _ hg')
  by_cases hug:u ∈ g.inputs
  . have hwg:w ∉ g.inputs:=fun h => hdisj g Bd ⟨hug,h⟩
    obtain ⟨cu,hcu⟩:=hcu
    have h0:=vs n acc g hgn u hug cu hcu
    have hg2':∃ g' ∈ gs,w ∈ g'.inputs:=by
      obtain ⟨g',hg',hw'⟩:=hg2
      rcases List.mem_cons.1 hg' with rfl | hmem
      . exact absurd hw' hwg
      . exact ⟨g',hmem,hw'⟩
    have h1:=zt n w gs (qa n acc g) hgsn (by simp [qa];omega)
      (by obtain ⟨cw,hcw⟩:=hcw;exact ⟨cw,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcw⟩)
      hg2'
    omega
  . by_cases hwg:w ∈ g.inputs
    . obtain ⟨cw,hcw⟩:=hcw
      have h0:=vs n acc g hgn w hwg cw hcw
      have hg1':∃ g' ∈ gs,u ∈ g'.inputs:=by
        obtain ⟨g',hg',hu'⟩:=hg1
        rcases List.mem_cons.1 hg' with rfl | hmem
        . exact absurd hu' hug
        . exact ⟨g',hmem,hu'⟩
      have h1:=zt n u gs (qa n acc g) hgsn (by simp [qa];omega)
        (by obtain ⟨cu,hcu⟩:=hcu;exact ⟨cu,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcu⟩)
        hg1'
      omega
    . have hg1':∃ g' ∈ gs,u ∈ g'.inputs:=by
        obtain ⟨g',hg',hu'⟩:=hg1
        rcases List.mem_cons.1 hg' with rfl | hmem
        . exact absurd hu' hug
        . exact ⟨g',hmem,hu'⟩
      have hg2':∃ g' ∈ gs,w ∈ g'.inputs:=by
        obtain ⟨g',hg',hw'⟩:=hg2
        rcases List.mem_cons.1 hg' with rfl | hmem
        . exact absurd hw' hwg
        . exact ⟨g',hmem,hw'⟩
      have h1:=ih (qa n acc g) hgsn (by simp [qa];omega) (by simp [qa];omega)
        (by obtain ⟨cu,hcu⟩:=hcu;exact ⟨cu,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcu⟩)
        (by obtain ⟨cw,hcw⟩:=hcw;exact ⟨cw,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcw⟩)
        hg1' hg2' (fun g' hg' => hdisj g' (Bc _ hg'))
      have h2:(qa n acc g).2.length<=acc.2.length+1:=by
        simp only [qa,lLA]
        have:=y2 (qg g.op (n+acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Cd false))).1
        omega
      omega
inductive CA {α:Type} (inv : α->α) (meet join : α->α->α) (zero one goal : α) :
  ℕ->List (α × ℕ)->Prop where
 | done (tg : ℕ):CA inv meet join zero one goal 0 [(goal,tg)]
 | perm {s xs zs}:List.Perm xs zs ->
   CA inv meet join zero one goal s xs ->
   CA inv meet join zero one goal s zs
 | uNot {s a ta r} (save:Bool) :
   ta≠1->ta≠2->(ta=3->save=false) ->
   inv a≠zero->inv a≠one->inv a≠a->(∀ x ∈ r,x.1≠inv a) ->
   CA inv meet join zero one goal s
    ((inv a,if ta=3 then 2 else 0)::qk save (a,0) r) ->
   CA inv meet join zero one goal (s+1) ((a,ta)::r)
 | bOr {s a ta b tb r} (ka kb:Bool) :
   ta≠2->tb≠2->(ta=1->ka=false)->(tb=1->kb=false) ->
   join a b≠zero->join a b≠one ->
   join a b≠a->join a b≠b->(∀ x ∈ r,x.1≠join a b) ->
   CA inv meet join zero one goal s
    ((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)) ->
   CA inv meet join zero one goal (s+1) ((a,ta)::(b,tb)::r)
 | bAnd {s a ta b tb r} (ka kb:Bool) :
   ta≠1->tb≠1->(ta≠0->ka=false)->(tb≠0->kb=false) ->
   meet a b≠zero->meet a b≠one ->
   meet a b≠a->meet a b≠b->(∀ x ∈ r,x.1≠meet a b) ->
   CA inv meet join zero one goal s
    ((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)) ->
   CA inv meet join zero one goal (s+1) ((a,ta)::(b,tb)::r)
lemma CA.toRun {α:Type} {inv : α->α} {meet join : α->α->α} {zero one goal : α}
  {s : ℕ} {ws:List (α × ℕ)} (h:CA inv meet join zero one goal s ws) :
  Run inv meet join goal s (ws.map Cc):=by
 induction h with
 | done _ => exact Run.done
 | perm hp _ ih => exact Run.perm (hp.map Cc) ih
 | @uNot s a ta r save _ _ _ _ _ _ _ _ ih =>
  have e:(((inv a,if ta=3 then 2 else 0)::qk save (a,0) r).map Cc)
    = (if true then inv a else a)::qk save a (r.map Cc):=by
   cases save <;> simp [qk]
  rw [e] at ih
  exact Run.one true save ih
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
  have e:(((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).map Cc)
    = (if false then meet a b else join a b)::qk ka a (qk kb b (r.map Cc)):=by
   cases ka <;> cases kb <;> simp [qk]
  rw [e] at ih
  exact Run.two false ka kb ih
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
  have e:(((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).map Cc)
    = (if true then meet a b else join a b)::qk ka a (qk kb b (r.map Cc)):=by
   cases ka <;> cases kb <;> simp [qk]
  rw [e] at ih
  exact Run.two true ka kb ih
lemma CA.len_le {α:Type} {inv : α->α} {meet join : α->α->α} {zero one goal : α}
  {s : ℕ} {ws:List (α × ℕ)} (h:CA inv meet join zero one goal s ws) :
  ws.length<=s+1:=by
 have:=q202 h.toRun
 simpa using this
lemma CA.map {α β:Type} (e : α->β) (hinj:As e)
  {inv : α->α} {meet join : α->α->α} {zero one goal : α}
  {inv' : β->β} {meet' join' : β->β->β} {zero' one' goal' : β}
  (h0:e zero=zero') (h1:e one=one') (hg:e goal=goal')
  (hi:∀ a,e (inv a)=inv' (e a))
  (hm:∀ a b,e (meet a b)=meet' (e a) (e b))
  (hj:∀ a b,e (join a b)=join' (e a) (e b))
  {s : ℕ} {ws:List (α × ℕ)} (h:CA inv meet join zero one goal s ws) :
  CA inv' meet' join' zero' one' goal' s (ws.map fun p => (e p.1,p.2)):=by
 induction h with
 | done tg => rw [← hg];exact CA.done tg
 | perm hp _ ih => exact CA.perm (hp.map _) ih
 | @uNot s a ta r save h1t h2t h3t hnz hno hna hnr _ ih =>
  have e1:(((inv a,if ta=3 then 2 else 0)::qk save (a,0) r).map fun p => (e p.1,p.2))
     = (inv' (e a),if ta=3 then 2 else 0)::qk save (e a,0) (r.map fun p => (e p.1,p.2)):=by
    cases save <;> simp [qk,hi]
  rw [e1] at ih
  refine CA.uNot save h1t h2t h3t ?_ ?_ ?_ ?_ ih
  . rw [← hi,← h0];exact fun h => hnz (hinj h)
  . rw [← hi,← h1];exact fun h => hno (hinj h)
  . rw [← hi];exact fun h => hna (hinj h)
  . intro x hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.1 hx
    rw [← hi];exact fun h => hnr y hy (hinj h)
 | @bOr s a ta b tb r ka kb h1t h2t h3t h4t hnz hno hna hnb hnr _ ih =>
  have e1:(((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).map fun p => (e p.1,p.2))
     = (join' (e a) (e b),0)::qk ka (e a,if ta=3 then 1 else 0) (qk kb (e b,if tb=3 then 1 else 0) (r.map fun p => (e p.1,p.2))):=by
    cases ka <;> cases kb <;> simp [qk,hj]
  rw [e1] at ih
  refine CA.bOr ka kb h1t h2t h3t h4t ?_ ?_ ?_ ?_ ?_ ih
  . rw [← hj,← h0];exact fun h => hnz (hinj h)
  . rw [← hj,← h1];exact fun h => hno (hinj h)
  . rw [← hj];exact fun h => hna (hinj h)
  . rw [← hj];exact fun h => hnb (hinj h)
  . intro x hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.1 hx
    rw [← hj];exact fun h => hnr y hy (hinj h)
 | @bAnd s a ta b tb r ka kb h1t h2t h3t h4t hnz hno hna hnb hnr _ ih =>
  have e1:(((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).map fun p => (e p.1,p.2))
     = (meet' (e a) (e b),if ta=3\/tb=3 then 1 else 0)::qk ka (e a,0) (qk kb (e b,0) (r.map fun p => (e p.1,p.2))):=by
    cases ka <;> cases kb <;> simp [qk,hm]
  rw [e1] at ih
  refine CA.bAnd ka kb h1t h2t h3t h4t ?_ ?_ ?_ ?_ ?_ ih
  . rw [← hm,← h0];exact fun h => hnz (hinj h)
  . rw [← hm,← h1];exact fun h => hno (hinj h)
  . rw [← hm];exact fun h => hna (hinj h)
  . rw [← hm];exact fun h => hnb (hinj h)
  . intro x hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.1 hx
    rw [← hm];exact fun h => hnr y hy (hinj h)
def v3 (n : ℕ) (gs:List Gate) (v:Fin n) (p : ℕ):List Stat × List Gate :=
 elim n (gs.take p) (wf n v,[])
lemma vb (n : ℕ) (gs:List Gate) (v:Fin n) (p : ℕ) (hp:p<=gs.length) :
  (v3 n gs v p).1.length=n+p:=by
 unfold v3
 rw [q50]
 simp [wf,AV,Nat.min_eq_left hp]
lemma q30 (n : ℕ) (gs:List Gate) (v:Fin n) (p : ℕ) (g:Gate) (hg:gs[p]?=some g) :
  v3 n gs v (p+1)=qa n (v3 n gs v p) g:=by
 unfold v3
 have hlt:p < gs.length:=(List.getElem?_eq_some_iff.1 hg).1
 have hge:gs[p]=g:=(List.getElem?_eq_some_iff.1 hg).2
 rw [Bp hlt,hge,jz,k4]
 rfl
lemma zj (n : ℕ) (gs:List Gate) (v:Fin n) (p : ℕ) :
  elim n (gs.drop p) (v3 n gs v p)=elim n gs (wf n v,[]):=by
 unfold v3
 rw [← jz,Bn]
def yf (n : ℕ) (gs:List Gate) (f:BFn n) (p a tg : ℕ):Prop :=
 match tg with
 | 0 => True
 | 1 => ∃ v:Fin n,
  (∃ x y,f (Av x v false)≠f (Av y v false)) /\
  (v3 n gs v p).1.getD a (Cd false)=Cd false /\
  (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+1
 | 2 => ∃ v:Fin n,
  (∃ x y,f (Av x v false)≠f (Av y v false)) /\
  (v3 n gs v p).1.getD a (Cd false)=Cd true /\
  (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+1
 | 3 => ∃ v:Fin n,
  (∃ x y,f (Av x v false)≠f (Av y v false)) /\
  (v3 n gs v p).1.getD a (Cd false)=Cd false /\
  (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+2
 | _ => False
lemma q12 {n : ℕ} {gs:List Gate} {f:BFn n} {p a tg : ℕ}
  (h:yf n gs f p a tg):tg<=3:=by
 match tg with
 | 0 | 1 | 2 | 3 => omega
 | _+4 => exact False.elim h
lemma vv {n : ℕ} {gs:List Gate} {f:BFn n} {p a tg : ℕ} {g:Gate}
  (hg:gs[p]?=some g) (ha:a < n+p) (h:yf n gs f p a tg) :
  yf n gs f (p+1) a tg:=by
 have hlt:p < gs.length:=(List.getElem?_eq_some_iff.1 hg).1
 have hge:gs[p]=g:=(List.getElem?_eq_some_iff.1 hg).2
 have hdrop:gs.drop p=g::gs.drop (p+1):=by rw [AD hlt,hge]
 have step_aux:∀ v c B,
    (v3 n gs v p).1.getD a (Cd false)=Cd c ->
    (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B ->
    (v3 n gs v (p+1)).1.getD a (Cd false)=Cd c /\
    (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length <=
     (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
  intro v c B hget hbd
  have hsucc:=q30 n gs v p g hg
  have hfl:=vb n gs v p (by omega)
  constructor
  . rw [hsucc];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hget
  . have heq:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
     rw [zj,zj]
    have hlen2:(v3 n gs v (p+1)).2.length<=(v3 n gs v p).2.length+1:=by
     rw [hsucc];simp only [qa,lLA]
     have:=y2 (qg g.op (n+(v3 n gs v p).2.length)
      (g.inputs.map fun i => (v3 n gs v p).1.getD i (Cd false))).1
     omega
    have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [hdrop];simp
    rw [heq];omega
 match tg with
 | 0 => trivial
 | 1 => obtain ⟨v,hnc,hget,hbd⟩:=h;exact ⟨v,hnc,step_aux v false 1 hget hbd⟩
 | 2 => obtain ⟨v,hnc,hget,hbd⟩:=h;exact ⟨v,hnc,step_aux v true 1 hget hbd⟩
 | 3 => obtain ⟨v,hnc,hget,hbd⟩:=h;exact ⟨v,hnc,step_aux v false 2 hget hbd⟩
 | _+4 => exact False.elim h
lemma zr {n : ℕ} {gs:List Gate} {o p u : ℕ} {f:BFn n} {v:Fin n} {c:Bool}
   (hm:Cl n f gs o) (hp:p<=gs.length)
   (hlive:u ∈ liveList gs n o p)
   (hnc:∃ x y,f (Av x v false)≠f (Av y v false))
   (hconst:(v3 n gs v p).1.getD u (Cd false)=Cd c) :
   ∃ g' ∈ gs.drop p,u ∈ g'.inputs:=by
 have ⟨hlt,hl⟩:=(qw gs n o p u).1 hlive
 rcases hl with rfl | ⟨q,hq,g',hg',hin,_⟩
 . exfalso
   have hfl:=vb n gs v p hp
   have heq:(elim n gs (wf n v,[])).1.getD u (Cd false)=Cd c:=by
    rw [← zj n gs v p,wy n u _ _ _ (by omega)];exact hconst
   have hinv:∀ x,Inv n (Bi x) (q3 gs (Bi (Av x v false))) (elim n gs (wf n v,[])) :=
    fun x => j7 n _ (by simp) gs _ _ (fun g hg => (ja hm.hcl g hg).1) (q139 n v x)
   obtain ⟨x,y,hne⟩:=hnc
   apply hne
   have e1:=((hinv x).2 u).2.trans (hm.hev _)
   have e2:=((hinv y).2 u).2.trans (hm.hev _)
   rw [heq] at e1 e2
   exact e1.symm.trans e2
 . have hqlt:q < gs.length:=(List.getElem?_eq_some_iff.1 hg').1
   have hqeq:gs[q]=g':=(List.getElem?_eq_some_iff.1 hg').2
   refine ⟨g',?_,hin⟩
   have:g'=(gs.drop p)[q - p]'(by simp;omega):=by
    rw [AO];simp [show p+(q - p)=q by omega,hqeq]
   rw [this]
   exact List.getElem_mem _
lemma q21 {n : ℕ} {gs:List Gate} {o p j : ℕ} {f:BFn n}
   (hm:Cl n f gs o) (hp:p < gs.length)
   (hval:∀ x,val gs n (n+p) x=!(val gs n j x)) :
   ∀ g' ∈ gs.drop (p+1),¬ (j ∈ g'.inputs/\(n+p) ∈ g'.inputs):=by
 intro g' hg' ⟨hj,hnp⟩
 obtain ⟨r,hr,rfl⟩:=AP hg'
 have hrlt:p+1+r < gs.length:=by simp at hr;omega
 have hge:(gs.drop (p+1))[r]=gs[p+1+r]:=AO
 rw [hge] at hj hnp
 set q:=p+1+r with hq
 have hqg:gs[q]?=some gs[q]:=AM hrlt
 have hcg:=hm.hcl q gs[q] hqg
 have hvg:=q103 n gs q gs[q] hqg (j2 hcg)
 have hne:j≠n+p:=by
   intro e;have h0:=hval (fun _ => false);rw [e] at h0
   cases hv:val gs n (n+p) (fun _ => false) <;> rw [hv] at h0 <;> cases h0
 rcases hcg with ⟨_,a,_,hin⟩ | ⟨hop,a,b,_,_,hin⟩
 . rw [hin] at hj hnp;simp at hj hnp;exact hne (hj.trans hnp.symm)
 . rw [hin] at hj hnp;simp at hj hnp
   rcases hop with hop | hop
   . apply hm.hncG q hrlt false
     funext x;rw [hvg x,hop,hin];simp only [lMC,AZ,GateOp.eval]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm hne
     . rw [← h1,hval x];cases val gs n j x <;> rfl
     . rw [← h1,hval x];cases val gs n j x <;> rfl
     . exact absurd h1.symm hne
   . apply hm.hncG q hrlt true
     funext x;rw [hvg x,hop,hin];simp only [lMC,AZ,GateOp.eval]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm hne
     . rw [← h1,hval x];cases val gs n j x <;> rfl
     . rw [← h1,hval x];cases val gs n j x <;> rfl
     . exact absurd h1.symm hne
lemma q22 {n : ℕ} {gs:List Gate} {o p j k : ℕ} {f:BFn n}
   (hm:Cl n f gs o) (hp:p < gs.length) (hjlt:j < n+p)
   (hval:∀ x,val gs n (n+p) x=(val gs n j x&&val gs n k x)) :
   ∀ g' ∈ gs.drop (p+1),¬ (j ∈ g'.inputs/\(n+p) ∈ g'.inputs):=by
 intro g' hg' ⟨hj,hnp⟩
 obtain ⟨r,hr,rfl⟩:=AP hg'
 have hrlt:p+1+r < gs.length:=by simp at hr;omega
 have hge:(gs.drop (p+1))[r]=gs[p+1+r]:=AO
 rw [hge] at hj hnp
 set q:=p+1+r with hq
 have hqg:gs[q]?=some gs[q]:=AM hrlt
 have hcg:=hm.hcl q gs[q] hqg
 have hvg:=q103 n gs q gs[q] hqg (j2 hcg)
 have hne:j≠n+p:=by omega
 rcases hcg with ⟨_,a,_,hin⟩ | ⟨hop,a,b,_,_,hin⟩
 . rw [hin] at hj hnp;simp at hj hnp;omega
 . rw [hin] at hj hnp;simp at hj hnp
   rcases hop with hop | hop
   . apply hm.hndup q hrlt (n+p) (by omega)
     funext x;rw [hvg x,hop,hin];simp only [lMC,AZ,GateOp.eval]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm hne
     . rw [← h1,hval x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . rw [← h1,hval x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . exact absurd h1.symm hne
   . apply hm.hndup q hrlt j (by omega)
     funext x;rw [hvg x,hop,hin];simp only [lMC,AZ,GateOp.eval]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm hne
     . rw [← h1,hval x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . rw [← h1,hval x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . exact absurd h1.symm hne
lemma q193 {n : ℕ} {gs:List Gate} (hcl:yq n gs) (p : ℕ) :
 ∀ g ∈ gs.drop p,NOk g:=fun g hg => ja hcl g (List.mem_of_mem_drop hg)
open Classical in
lemma q123 (n : ℕ) (f:BFn n) (gs:List Gate) (o : ℕ) (hm:Cl n f gs o) :
  ∀ d p,p+d=gs.length ->
    ∀ tg : ℕ->ℕ,(∀ a ∈ liveList gs n o p,yf n gs f p a (tg a)) ->
      CA (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f d
        ((liveList gs n o p).map fun a => (val gs n a,tg a)):=by
 intro d
 induction d with
 | zero =>
  intro p hp tg _
  have hperm : [o].Perm (liveList gs n o p):=by
    refine (Bk (List.nodup_singleton o) (vy _ _ _ _)).2 ?_
    intro a
    rw [qw,Bg]
    constructor
    . rintro rfl;exact ⟨by have:=hm.ho;omega,Ca rfl⟩
    . rintro ⟨_,h | ⟨q,hq,g',hg',_,_⟩⟩
      . exact h
      . have:=(List.getElem?_eq_some_iff.1 hg').1;omega
  have hf:val gs n o=f:=funext hm.hev
  have h1:([(f,tg o)]).Perm ((liveList gs n o p).map fun a => (val gs n a,tg a)):=by
    rw [← hf];exact hperm.map (fun a => (val gs n a,tg a))
  exact CA.perm h1 (CA.done (tg o))
 | succ d ih =>
  intro p hp tg hok
  have hplt:p < gs.length:=by omega
  obtain ⟨g,hg⟩:∃ g,gs[p]?=some g:=⟨gs[p],AM hplt⟩
  have hr:wn n gs o (n+p):=hm.hreach p hplt
  have hstep:=q73 n gs o hm.hcl p g hg hr
  have hin:∀ a ∈ g.inputs,a ∈ liveList gs n o p:=fun a ha =>
    (qw _ _ _ _ _).2 ⟨j2 (hm.hcl p g hg) a ha,Cb ⟨p,le_rfl,g,hg,ha,hr⟩⟩
  have hnew:∀ a ∈ liveList gs n o p,a≠n+p:=fun a ha =>
    Nat.ne_of_lt ((qw _ _ _ _ _).1 ha).1
  have hvg:=q103 n gs p g hg (j2 (hm.hcl p g hg))
  have hnd0:=vy gs n o p
  have hdrop:gs.drop p=g::gs.drop (p+1):=by
    rw [AD hplt];have hge:gs[p]=g:=(List.getElem?_eq_some_iff.1 hg).2;rw [hge]
  have hgn:NOk g:=q101 (hm.hcl p g hg)
  have hdrop_nok:=q193 hm.hcl (p+1)
  have hnz:val gs n (n+p)≠fun _ => false:=hm.hncG p hplt false
  have hno:val gs n (n+p)≠fun _ => true:=hm.hncG p hplt true
  have hnd:∀ a ∈ liveList gs n o p,val gs n a≠val gs n (n+p):=fun a ha e =>
    hm.hndup p hplt a ((qw _ _ _ _ _).1 ha).1 e.symm
  rcases hm.hcl p g hg with ⟨hop,j,hj,hinp⟩ | ⟨hop,j,k,hj,hk,hinp⟩
  ·
    have hjm:j ∈ liveList gs n o p:=hin j (by simp [hinp])
    have hval:val gs n (n+p)=invF (val gs n j):=by
      funext x;rw [hvg x,hop,hinp];simp [GateOp.eval]
    have hsave_not:∀ v c B,
        (∃ x y,f (Av x v false)≠f (Av y v false)) ->
        (v3 n gs v p).1.getD j (Cd false)=Cd c ->
        (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B ->
        2<=B /\
        (v3 n gs v (p+1)).1.getD (n+p) (Cd false)=Cd (!c) /\
        (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
          (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B /\
        (q11 n gs o (p+1) j->3<=B):=by
      intro v c B hncv hget hbd
      have hsucc:=q30 n gs v p g hg
      have hfl:=vb n gs v p (by omega)
      have hfl1:=vb n gs v (p+1) (by omega)
      have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by
        rw [hsucc];exact vs n _ g hgn j (by simp [hinp]) c hget
      have hout_c:(v3 n gs v (p+1)).1.getD (n+p) (Cd false)=Cd (!c):=by
        rw [hsucc];simp only [qa]
        rw [z2 _ _ _ _ hfl,hop,hinp]
        simp only [lMC,AZ,hget,qg,wr]
      have heq_e:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
        rw [zj,zj]
      have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [hdrop];simp
      have hbd1:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
          (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
        rw [heq_e,h0];omega
      have hnp_live:n+p ∈ liveList gs n o (p+1):=(hstep (n+p)).2 (Ca rfl)
      have hread_np:=zr hm (by omega) hnp_live hncv hout_c
      have hkill1:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) hdrop_nok
        (by omega) ⟨!c,hout_c⟩ hread_np
      refine ⟨by omega,hout_c,hbd1,?_⟩
      intro hjlive
      have hj_live1:j ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hjlive⟩
      have hj_c1:(v3 n gs v (p+1)).1.getD j (Cd false)=Cd c:=by
        rw [hsucc];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hget
      have hread_j:=zr hm (by omega) hj_live1 hncv hj_c1
      have hdisj:=q21 hm hplt (fun x => congrFun hval x)
      have hkill2:=k3 n j (n+p) (gs.drop (p+1)) (v3 n gs v (p+1))
        hdrop_nok (by omega) (by omega) ⟨c,hj_c1⟩ ⟨!c,hout_c⟩ hread_j hread_np hdisj
      omega
    have ht1:tg j≠1:=by
      intro h1;have hw:=hok j hjm;rw [h1] at hw
      obtain ⟨v,hncv,hget,hbd⟩:=hw
      have:=(hsave_not v false 1 hncv hget hbd).1;omega
    have ht2:tg j≠2:=by
      intro h2;have hw:=hok j hjm;rw [h2] at hw
      obtain ⟨v,hncv,hget,hbd⟩:=hw
      have:=(hsave_not v true 1 hncv hget hbd).1;omega
    have ht3:tg j=3->decide (q11 n gs o (p+1) j)=false:=by
      intro h3;simp only [decide_eq_false_iff_not];intro hjlive
      have hw:=hok j hjm;rw [h3] at hw
      obtain ⟨v,hncv,hget,hbd⟩:=hw
      have:=(hsave_not v false 2 hncv hget hbd).2.2.2 hjlive;omega
    set tg' : ℕ->ℕ:=fun a =>
      if a=n+p then (if tg j=3 then 2 else 0)
      else if a=j then 0
      else tg a
    have hok':∀ a ∈ liveList gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
      intro a ha
      simp only [tg']
      by_cases hanp:a=n+p
      . subst hanp;simp only [↓reduceIte]
        by_cases h3:tg j=3
        . simp only [h3,↓reduceIte]
          have hw:=hok j hjm;rw [h3] at hw
          obtain ⟨v,hncv,hget,hbd⟩:=hw
          obtain ⟨_,hout_c,hbd1,_⟩:=hsave_not v false 2 hncv hget hbd
          exact ⟨v,hncv,hout_c,by omega⟩
        . simp only [h3,↓reduceIte];trivial
      . simp only [hanp,↓reduceIte]
        by_cases haj:a=j
        . simp only [haj,↓reduceIte];trivial
        . simp only [haj,↓reduceIte]
          have ha0:a ∈ liveList gs n o p:=by
            rcases (hstep a).1 ha with rfl | ⟨h1,_⟩
            . exact absurd rfl hanp
            . exact h1
          exact vv hg ((qw _ _ _ _ _).1 ha0).1 (hok a ha0)
    have IH:=ih (p+1) (by omega) tg' hok'
    have hp1:(liveList gs n o p).Perm (j::(liveList gs n o p).erase j):=Bj hjm
    have hnr:((liveList gs n o p).erase j).Nodup:=hnd0.erase j
    have hp2:(liveList gs n o (p+1)).Perm
        ((n+p)::qk (decide (q11 n gs o (p+1) j)) j ((liveList gs n o p).erase j)):=by
      refine (Bk (vy _ _ _ _) ?_).2 ?_
      . refine List.nodup_cons.2 ⟨?_,q36 _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
        rw [wa];rintro (⟨_,h⟩ | h)
        . exact hnew j hjm h.symm
        . exact hnew _ (Bf h) rfl
      . intro a
        rw [hstep a,lMM,wa,hnd0.mem_erase_iff,hinp,Bg]
        simp only [decide_eq_true_eq]
        constructor
        . rintro (h | ⟨h1,h2⟩)
          . exact Ca h
          . by_cases haj:a=j
            . exact Cb (Ca ⟨haj ▸ h2 haj,haj⟩)
            . exact Cb (Cb ⟨haj,h1⟩)
        . rintro (h | ⟨h1,rfl⟩ | ⟨h1,h2⟩)
          . exact Ca h
          . exact Cb ⟨hjm,fun _ => h1⟩
          . exact Cb ⟨h2,fun h => absurd h h1⟩
    have hmap_rest:((liveList gs n o p).erase j).map (fun a => (val gs n a,tg' a)) =
        ((liveList gs n o p).erase j).map (fun a => (val gs n a,tg a)):=by
      apply AW
      intro a ha
      have h1:a≠j:=(hnd0.mem_erase_iff.1 ha).1
      have h2:a≠n+p:=hnew a (Bf ha)
      simp [tg',h1,h2]
    have hmap_kept:(qk (decide (q11 n gs o (p+1) j)) j ((liveList gs n o p).erase j)).map (fun a => (val gs n a,tg' a)) =
        qk (decide (q11 n gs o (p+1) j)) (val gs n j,0) (((liveList gs n o p).erase j).map fun a => (val gs n a,tg a)):=by
      rw [wd,hmap_rest]
      have hjne:j≠n+p:=by omega
      simp [tg',hjne]
    have IH':=CA.perm (hp2.map fun a => (val gs n a,tg' a)) IH
    rw [lMC,hmap_kept,hval] at IH'
    have htgnp:tg' (n+p)=(if tg j=3 then 2 else 0):=by simp [tg']
    rw [htgnp] at IH'
    refine CA.perm (hp1.map fun a => (val gs n a,tg a)).symm ?_
    refine CA.uNot (decide (q11 n gs o (p+1) j)) ht1 ht2 ht3
      (hval ▸ hnz) (hval ▸ hno) (fun e => hnd j hjm (hval ▸ e.symm)) ?_ IH'
    intro x hx
    obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hx
    exact hval ▸ hnd a (Bf ha)
  ·
    have hjk:j≠k:=by
      intro e;subst e
      apply hm.hndup p hplt j hj
      funext x;rw [hvg x,hinp]
      rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
    have hjm:=hin j (by simp [hinp])
    have hkm:=hin k (by simp [hinp])
    have hke:k ∈ (liveList gs n o p).erase j:=(hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm,hkm⟩
    have hnr:((liveList gs n o p).erase j).Nodup:=hnd0.erase j
    have hnr2:(((liveList gs n o p).erase j).erase k).Nodup:=hnr.erase k
    have hp1:(liveList gs n o p).Perm (j::k::((liveList gs n o p).erase j).erase k) :=
      (Bj hjm).trans ((Bj hke).cons j)
    have hmr:∀ a,a ∈ ((liveList gs n o p).erase j).erase k ↔ a≠k/\a≠j/\a ∈ liveList gs n o p:=by
      intro a;rw [hnr.mem_erase_iff,hnd0.mem_erase_iff]
    have hp2:(liveList gs n o (p+1)).Perm
        ((n+p)::qk (decide (q11 n gs o (p+1) j)) j
          (qk (decide (q11 n gs o (p+1) k)) k
            (((liveList gs n o p).erase j).erase k))):=by
      refine (Bk (vy _ _ _ _) ?_).2 ?_
      . refine List.nodup_cons.2 ⟨?_,q36 _ _ _ (q36 _ _ _ hnr2 ?_) ?_⟩
        . rw [wa,wa]
          rintro (⟨_,h⟩ | ⟨_,h⟩ | h)
          . exact hnew j hjm h.symm
          . exact hnew k hkm h.symm
          . exact hnew _ ((hmr _).1 h).2.2 rfl
        . rw [hmr];simp
        . rw [wa,hmr]
          rintro (⟨_,h⟩ | h)
          . exact hjk h
          . exact h.2.1 rfl
      . intro a
        rw [hstep a,lMM,wa,wa,hmr a]
        simp only [decide_eq_true_eq,hinp,lMM,Bh,or_false]
        constructor
        . rintro (h | ⟨h1,h2⟩)
          . exact Ca h
          . by_cases haj:a=j
            . exact Cb (Ca ⟨haj ▸ h2 (Ca haj),haj⟩)
            . by_cases hak:a=k
              . exact Cb (Cb (Ca ⟨hak ▸ h2 (Cb hak),hak⟩))
              . exact Cb (Cb (Cb ⟨hak,haj,h1⟩))
        . rintro (h | ⟨h1,rfl⟩ | ⟨h1,rfl⟩ | ⟨h1,h2,h3⟩)
          . exact Ca h
          . exact Cb ⟨hjm,fun _ => h1⟩
          . exact Cb ⟨hkm,fun _ => h1⟩
          . exact Cb ⟨h3,fun h => by rcases h with h | h <;> contradiction⟩
    rcases hop with hop | hop
    ·
      have hval:val gs n (n+p)=meetF (val gs n j) (val gs n k):=by
        funext x;rw [hvg x,hop,hinp];simp [GateOp.eval]
      have hand_const:∀ (u w_other : ℕ) (hu:u ∈ g.inputs) (hult:u < n+p)
          (hval_u:∀ x,val gs n (n+p) x=(val gs n u x&&val gs n w_other x))
          (v:Fin n) (c:Bool) (B : ℕ),
          (∃ x y,f (Av x v false)≠f (Av y v false)) ->
          (v3 n gs v p).1.getD u (Cd false)=Cd c ->
          (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B ->
          (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
            (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B /\
          (c=false ->
            2<=B /\
            (v3 n gs v (p+1)).1.getD (n+p) (Cd false)=Cd false /\
            (q11 n gs o (p+1) u->3<=B)) /\
          (c=true->q11 n gs o (p+1) u->2<=B):=by
        intro u wo hu hult hvalu v c B hncv hget hbd
        have hsucc:=q30 n gs v p g hg
        have hfl:=vb n gs v p (by omega)
        have hfl1:=vb n gs v (p+1) (by omega)
        have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by
          rw [hsucc];exact vs n _ g hgn u hu c hget
        have heq_e:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
          rw [zj,zj]
        have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [hdrop];simp
        have hbd1:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
            (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
          rw [heq_e,h0];omega
        have hu_c1:(v3 n gs v (p+1)).1.getD u (Cd false)=Cd c:=by
          rw [hsucc];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hget
        refine ⟨hbd1,?_,?_⟩
        . intro hcf;subst hcf
          have hout_f:(v3 n gs v (p+1)).1.getD (n+p) (Cd false)=Cd false:=by
            rw [hsucc];simp only [qa];rw [z2 _ _ _ _ hfl,hop,hinp]
            rw [hinp] at hu;simp only [lMM,Bh,or_false] at hu
            rcases hu with rfl | rfl
            . simp only [lMC,AZ,hget,qg]
              cases (v3 n gs v p).1.getD k (Cd false) <;> simp [ko]
            . simp only [lMC,AZ,hget,qg]
              cases (v3 n gs v p).1.getD j (Cd false) <;> simp [ko]
          have hnp_live:n+p ∈ liveList gs n o (p+1):=(hstep (n+p)).2 (Ca rfl)
          have hread_np:=zr hm (by omega) hnp_live hncv hout_f
          have hkill1:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) hdrop_nok
            (by omega) ⟨false,hout_f⟩ hread_np
          refine ⟨by omega,hout_f,?_⟩
          intro hulive
          have hu_live1:u ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hulive⟩
          have hread_u:=zr hm (by omega) hu_live1 hncv hu_c1
          have hdisj:=q22 hm hplt hult hvalu
          have hkill2:=k3 n u (n+p) (gs.drop (p+1)) (v3 n gs v (p+1))
            hdrop_nok (by omega) (by omega) ⟨false,hu_c1⟩ ⟨false,hout_f⟩ hread_u hread_np hdisj
          omega
        . intro hct hulive;subst hct
          have hu_live1:u ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hulive⟩
          have hread_u:=zr hm (by omega) hu_live1 hncv hu_c1
          have hkill1:=zt n u (gs.drop (p+1)) (v3 n gs v (p+1)) hdrop_nok
            (by omega) ⟨true,hu_c1⟩ hread_u
          omega
      have hval_j:∀ x,val gs n (n+p) x=(val gs n j x&&val gs n k x):=fun x => congrFun hval x
      have hval_k:∀ x,val gs n (n+p) x=(val gs n k x&&val gs n j x):=fun x => by
        rw [hval_j x,Azz]
      have hta1:tg j≠1:=by
        intro h1;have hw:=hok j hjm;rw [h1] at hw
        obtain ⟨v,hncv,hget,hbd⟩:=hw
        have:=(hand_const j k (by simp [hinp]) hj hval_j v false 1 hncv hget hbd).2.1 rfl
        omega
      have htb1:tg k≠1:=by
        intro h1;have hw:=hok k hkm;rw [h1] at hw
        obtain ⟨v,hncv,hget,hbd⟩:=hw
        have:=(hand_const k j (by simp [hinp]) hk hval_k v false 1 hncv hget hbd).2.1 rfl
        omega
      have hta_save:tg j=1\/tg j=2\/tg j=3->decide (q11 n gs o (p+1) j)=false:=by
        intro h123;simp only [decide_eq_false_iff_not];intro hjlive
        rcases h123 with h1 | h2 | h3
        . exact hta1 h1
        . have hw:=hok j hjm;rw [h2] at hw
          obtain ⟨v,hncv,hget,hbd⟩:=hw
          have:=(hand_const j k (by simp [hinp]) hj hval_j v true 1 hncv hget hbd).2.2 rfl hjlive;omega
        . have hw:=hok j hjm;rw [h3] at hw
          obtain ⟨v,hncv,hget,hbd⟩:=hw
          have:=((hand_const j k (by simp [hinp]) hj hval_j v false 2 hncv hget hbd).2.1 rfl).2.2 hjlive;omega
      have htb_save:tg k=1\/tg k=2\/tg k=3->decide (q11 n gs o (p+1) k)=false:=by
        intro h123;simp only [decide_eq_false_iff_not];intro hklive
        rcases h123 with h1 | h2 | h3
        . exact htb1 h1
        . have hw:=hok k hkm;rw [h2] at hw
          obtain ⟨v,hncv,hget,hbd⟩:=hw
          have:=(hand_const k j (by simp [hinp]) hk hval_k v true 1 hncv hget hbd).2.2 rfl hklive;omega
        . have hw:=hok k hkm;rw [h3] at hw
          obtain ⟨v,hncv,hget,hbd⟩:=hw
          have:=((hand_const k j (by simp [hinp]) hk hval_k v false 2 hncv hget hbd).2.1 rfl).2.2 hklive;omega
      set tg' : ℕ->ℕ:=fun a =>
        if a=n+p then (if tg j=3\/tg k=3 then 1 else 0)
        else if a=j\/a=k then 0
        else tg a
      have hok':∀ a ∈ liveList gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
        intro a ha
        simp only [tg']
        by_cases hanp:a=n+p
        . subst hanp;simp only [↓reduceIte]
          by_cases h3:tg j=3\/tg k=3
          . simp only [h3,↓reduceIte]
            rcases h3 with hj3 | hk3
            . have hw:=hok j hjm;rw [hj3] at hw
              obtain ⟨v,hncv,hget,hbd⟩:=hw
              have hh:=hand_const j k (by simp [hinp]) hj hval_j v false 2 hncv hget hbd
              exact ⟨v,hncv,(hh.2.1 rfl).2.1,by omega⟩
            . have hw:=hok k hkm;rw [hk3] at hw
              obtain ⟨v,hncv,hget,hbd⟩:=hw
              have hh:=hand_const k j (by simp [hinp]) hk hval_k v false 2 hncv hget hbd
              exact ⟨v,hncv,(hh.2.1 rfl).2.1,by omega⟩
          . simp only [h3,↓reduceIte];trivial
        . simp only [hanp,↓reduceIte]
          by_cases hajk:a=j\/a=k
          . simp only [hajk,↓reduceIte];trivial
          . simp only [hajk,↓reduceIte]
            have ha0:a ∈ liveList gs n o p:=by
              rcases (hstep a).1 ha with rfl | ⟨h1,_⟩
              . exact absurd rfl hanp
              . exact h1
            exact vv hg ((qw _ _ _ _ _).1 ha0).1 (hok a ha0)
      have IH:=ih (p+1) (by omega) tg' hok'
      have hmap_rest:(((liveList gs n o p).erase j).erase k).map (fun a => (val gs n a,tg' a)) =
          (((liveList gs n o p).erase j).erase k).map (fun a => (val gs n a,tg a)):=by
        apply AW
        intro a ha
        have ⟨h1,h2,h3⟩:=(hmr a).1 ha
        have h4:a≠n+p:=hnew a h3
        simp [tg',h1,h2,h4]
      have hmap_kept:(qk (decide (q11 n gs o (p+1) j)) j
          (qk (decide (q11 n gs o (p+1) k)) k (((liveList gs n o p).erase j).erase k))).map
            (fun a => (val gs n a,tg' a)) =
          qk (decide (q11 n gs o (p+1) j)) (val gs n j,0)
            (qk (decide (q11 n gs o (p+1) k)) (val gs n k,0)
              ((((liveList gs n o p).erase j).erase k).map fun a => (val gs n a,tg a))):=by
        rw [wd,wd,hmap_rest]
        have hjne:j≠n+p:=by omega
        have hkne:k≠n+p:=by omega
        simp [tg',hjne,hkne]
      have IH':=CA.perm (hp2.map fun a => (val gs n a,tg' a)) IH
      rw [lMC,hmap_kept,hval] at IH'
      have htgnp:tg' (n+p)=(if tg j=3\/tg k=3 then 1 else 0):=by simp [tg']
      rw [htgnp] at IH'
      have hjle3:=q12 (hok j hjm)
      have hkle3:=q12 (hok k hkm)
      refine CA.perm (hp1.map fun a => (val gs n a,tg a)).symm ?_
      refine CA.bAnd (decide (q11 n gs o (p+1) j)) (decide (q11 n gs o (p+1) k))
        hta1 htb1 (fun h => hta_save (by omega)) (fun h => htb_save (by omega))
        (hval ▸ hnz) (hval ▸ hno)
        (fun e => hnd j hjm (hval ▸ e.symm)) (fun e => hnd k hkm (hval ▸ e.symm)) ?_ IH'
      intro x hx
      obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hx
      exact hval ▸ hnd a ((hmr a).1 ha).2.2
    ·
      have hval:val gs n (n+p)=joinF (val gs n j) (val gs n k):=by
        funext x;rw [hvg x,hop,hinp];simp [GateOp.eval]
      have hor_const:∀ (u : ℕ) (hu:u ∈ g.inputs) (hult:u < n+p)
          (v:Fin n) (c:Bool) (B : ℕ),
          (∃ x y,f (Av x v false)≠f (Av y v false)) ->
          (v3 n gs v p).1.getD u (Cd false)=Cd c ->
          (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B ->
          (v3 n gs v (p+1)).1.getD u (Cd false)=Cd c /\
          (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
            (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B /\
          (c=true->2<=B) /\
          (c=false->q11 n gs o (p+1) u->2<=B):=by
        intro u hu hult v c B hncv hget hbd
        have hsucc:=q30 n gs v p g hg
        have hfl:=vb n gs v p (by omega)
        have hfl1:=vb n gs v (p+1) (by omega)
        have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by
          rw [hsucc];exact vs n _ g hgn u hu c hget
        have heq_e:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
          rw [zj,zj]
        have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [hdrop];simp
        have hbd1:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
            (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
          rw [heq_e,h0];omega
        have hu_c1:(v3 n gs v (p+1)).1.getD u (Cd false)=Cd c:=by
          rw [hsucc];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hget
        refine ⟨hu_c1,hbd1,?_,?_⟩
        . intro hct;subst hct
          have hout_t:(v3 n gs v (p+1)).1.getD (n+p) (Cd false)=Cd true:=by
            rw [hsucc];simp only [qa];rw [z2 _ _ _ _ hfl,hop,hinp]
            rw [hinp] at hu;simp only [lMM,Bh,or_false] at hu
            rcases hu with rfl | rfl
            . simp only [lMC,AZ,hget,qg]
              cases (v3 n gs v p).1.getD k (Cd false) <;> simp [ji]
            . simp only [lMC,AZ,hget,qg]
              cases (v3 n gs v p).1.getD j (Cd false) <;> simp [ji]
          have hnp_live:n+p ∈ liveList gs n o (p+1):=(hstep (n+p)).2 (Ca rfl)
          have hread_np:=zr hm (by omega) hnp_live hncv hout_t
          have hkill1:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) hdrop_nok
            (by omega) ⟨true,hout_t⟩ hread_np
          omega
        . intro hcf hulive;subst hcf
          have hu_live1:u ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hulive⟩
          have hread_u:=zr hm (by omega) hu_live1 hncv hu_c1
          have hkill1:=zt n u (gs.drop (p+1)) (v3 n gs v (p+1)) hdrop_nok
            (by omega) ⟨false,hu_c1⟩ hread_u
          omega
      have hta2:tg j≠2:=by
        intro h2;have hw:=hok j hjm;rw [h2] at hw
        obtain ⟨v,hncv,hget,hbd⟩:=hw
        have:=(hor_const j (by simp [hinp]) hj v true 1 hncv hget hbd).2.2.1 rfl;omega
      have htb2:tg k≠2:=by
        intro h2;have hw:=hok k hkm;rw [h2] at hw
        obtain ⟨v,hncv,hget,hbd⟩:=hw
        have:=(hor_const k (by simp [hinp]) hk v true 1 hncv hget hbd).2.2.1 rfl;omega
      have hta1:tg j=1->decide (q11 n gs o (p+1) j)=false:=by
        intro h1;simp only [decide_eq_false_iff_not];intro hjlive
        have hw:=hok j hjm;rw [h1] at hw
        obtain ⟨v,hncv,hget,hbd⟩:=hw
        have:=(hor_const j (by simp [hinp]) hj v false 1 hncv hget hbd).2.2.2 rfl hjlive;omega
      have htb1:tg k=1->decide (q11 n gs o (p+1) k)=false:=by
        intro h1;simp only [decide_eq_false_iff_not];intro hklive
        have hw:=hok k hkm;rw [h1] at hw
        obtain ⟨v,hncv,hget,hbd⟩:=hw
        have:=(hor_const k (by simp [hinp]) hk v false 1 hncv hget hbd).2.2.2 rfl hklive;omega
      set tg' : ℕ->ℕ:=fun a =>
        if a=n+p then 0
        else if a=j then (if tg j=3 then 1 else 0)
        else if a=k then (if tg k=3 then 1 else 0)
        else tg a
      have hok':∀ a ∈ liveList gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
        intro a ha
        simp only [tg']
        by_cases hanp:a=n+p
        . simp [hanp,yf]
        . simp only [hanp,↓reduceIte]
          by_cases haj:a=j
          . rw [haj];simp only [↓reduceIte]
            by_cases hj3:tg j=3
            . simp only [hj3,↓reduceIte]
              have hw:=hok j hjm;rw [hj3] at hw
              obtain ⟨v,hncv,hget,hbd⟩:=hw
              have hh:=hor_const j (by simp [hinp]) hj v false 2 hncv hget hbd
              exact ⟨v,hncv,hh.1,by omega⟩
            . simp only [hj3,↓reduceIte];trivial
          . simp only [haj,↓reduceIte]
            by_cases hak:a=k
            . rw [hak];simp only [↓reduceIte]
              by_cases hk3:tg k=3
              . simp only [hk3,↓reduceIte]
                have hw:=hok k hkm;rw [hk3] at hw
                obtain ⟨v,hncv,hget,hbd⟩:=hw
                have hh:=hor_const k (by simp [hinp]) hk v false 2 hncv hget hbd
                exact ⟨v,hncv,hh.1,by omega⟩
              . simp only [hk3,↓reduceIte];trivial
            . simp only [hak,↓reduceIte]
              have ha0:a ∈ liveList gs n o p:=by
                rcases (hstep a).1 ha with rfl | ⟨h1,_⟩
                . exact absurd rfl hanp
                . exact h1
              exact vv hg ((qw _ _ _ _ _).1 ha0).1 (hok a ha0)
      have IH:=ih (p+1) (by omega) tg' hok'
      have hmap_rest:(((liveList gs n o p).erase j).erase k).map (fun a => (val gs n a,tg' a)) =
          (((liveList gs n o p).erase j).erase k).map (fun a => (val gs n a,tg a)):=by
        apply AW
        intro a ha
        have ⟨h1,h2,h3⟩:=(hmr a).1 ha
        have h4:a≠n+p:=hnew a h3
        simp [tg',h1,h2,h4]
      have hmap_kept:(qk (decide (q11 n gs o (p+1) j)) j
          (qk (decide (q11 n gs o (p+1) k)) k (((liveList gs n o p).erase j).erase k))).map
            (fun a => (val gs n a,tg' a)) =
          qk (decide (q11 n gs o (p+1) j)) (val gs n j,if tg j=3 then 1 else 0)
            (qk (decide (q11 n gs o (p+1) k)) (val gs n k,if tg k=3 then 1 else 0)
              ((((liveList gs n o p).erase j).erase k).map fun a => (val gs n a,tg a))):=by
        rw [wd,wd,hmap_rest]
        have hjne:j≠n+p:=by omega
        have hkne:k≠n+p:=by omega
        have hkj:k≠j:=fun e => hjk e.symm
        simp [tg',hjne,hkne,hkj]
      have IH':=CA.perm (hp2.map fun a => (val gs n a,tg' a)) IH
      rw [lMC,hmap_kept,hval] at IH'
      have htgnp:tg' (n+p)=0:=by simp [tg']
      rw [htgnp] at IH'
      refine CA.perm (hp1.map fun a => (val gs n a,tg a)).symm ?_
      refine CA.bOr (decide (q11 n gs o (p+1) j)) (decide (q11 n gs o (p+1) k))
        hta2 htb2 hta1 htb1
        (hval ▸ hnz) (hval ▸ hno)
        (fun e => hnd j hjm (hval ▸ e.symm)) (fun e => hnd k hkm (hval ▸ e.symm)) ?_ IH'
      intro x hx
      obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hx
      exact hval ▸ hnd a ((hmr a).1 ha).2.2
lemma q133 {n : ℕ} {gs:List Gate} {o : ℕ} {f:BFn n}
  (hev:∀ x,val gs n o x=f x) (v:Fin n)
  (hdep:∃ x:Fin n->Bool,f (Av x v (!x v))≠f x) :
  (v : ℕ) ∈ liveList gs n o 0:=by
 rw [qw]
 refine ⟨by omega,?_⟩
 by_contra hnl
 have hnr : ¬ wn n gs o (v : ℕ):=by
  intro hr
  rcases q66 hr with heq | ⟨q,g,hg,hin,hrq⟩
  . exact hnl (Ca heq)
  . exact hnl (Cb ⟨q,nZL q,g,hg,hin,hrq⟩)
 obtain ⟨x,hx⟩:=hdep
 apply hx
 rw [← hev,← hev]
 have hagree:∀ (p : ℕ),∀ i < n+p,wn n gs o i ->
    (q3 (gs.take p) (Bi (Av x v (!x v)))).getD i false =
    (q3 (gs.take p) (Bi x)).getD i false:=by
  intro p
  induction p with
  | zero =>
    intro i hi hr
    simp only [List.take_zero,q3,List.foldl_nil]
    have hlt:i < n:=by omega
    have hne:(⟨i,hlt⟩:Fin n)≠v:=fun e => hnr (by simpa [← e] using hr)
    simp [hlt,fUN hne]
  | succ p ih =>
    intro i hi hr
    by_cases hp:p < gs.length
    . have htake:gs.take (p+1)=gs.take p++[gs[p]]:=Bp hp
      rw [htake,zd,zd]
      have hlen1:(q3 (gs.take p) (Bi (Av x v (!x v)))).length=n+p:=by
        rw [qu];simp [AV,Nat.min_eq_left (by omega:p<=gs.length)]
      have hlen2:(q3 (gs.take p) (Bi x)).length=n+p:=by
        rw [qu];simp [AV,Nat.min_eq_left (by omega:p<=gs.length)]
      by_cases hip:i=n+p
      . subst hip
        show (q3 (gs.take p) _++[_]).getD (n+p) false=(q3 (gs.take p) _++[_]).getD (n+p) false
        rw [z2 _ _ _ _ hlen1,z2 _ _ _ _ hlen2]
        congr 1
        apply AW
        intro a ha
        have hra:wn n gs o a:=q33 (AM hp) hr ha
        by_cases halt:a < n+p
        . exact ih a halt hra
        . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
      . show (q3 (gs.take p) _++[_]).getD i false=(q3 (gs.take p) _++[_]).getD i false
        rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
        exact ih i (by omega) hr
    . have htake:gs.take (p+1)=gs.take p:=by
        rw [Bo (by omega),Bo (by omega)]
      rw [htake]
      by_cases hlt:i < n+p
      . exact ih i hlt hr
      . have hl1:(q3 (gs.take p) (Bi (Av x v (!x v)))).length=n+gs.length:=by
          rw [qu,Bo (by omega)];simp
        have hl2:(q3 (gs.take p) (Bi x)).length=n+gs.length:=by
          rw [qu,Bo (by omega)];simp
        rw [lGD _ _ (by omega),lGD _ _ (by omega)]
 have ho_lt:o < n+gs.length:=by
  by_contra hge
  have hfalse:∀ y:Fin n->Bool,val gs n o y=false:=fun y =>
    lGD _ _ (by rw [qu];simp;omega)
  exact hx (by rw [← hev,← hev,hfalse,hfalse])
 have h:=hagree gs.length o ho_lt (q34 n gs o)
 rw [List.take_length] at h
 exact h
open Classical in
lemma q88 {n : ℕ} (f:BFn n) (cap : ℕ) (initTags:Fin n->ℕ)
  (hnc:∃ y y':Fin n->Bool,f y≠f y')
  (hdep:∀ v:Fin n,∃ x:Fin n->Bool,f (Av x v (!x v))≠f x)
  (htag:∀ v:Fin n,initTags v=0 \/
    (initTags v=1/\(∃ x y,f (Av x v false)≠f (Av y v false)) /\
      ∀ s',Aa n (fun x => f (Av x v false)) s'->cap - 1<=s') \/
    (initTags v=3/\(∃ x y,f (Av x v false)≠f (Av y v false)) /\
      ∀ s',Aa n (fun x => f (Av x v false)) s'->cap - 2<=s'))
  (s : ℕ) (hs:s<=cap) (hc:Aa n f s) :
  ∃ s',s'<=cap /\
    CA (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f s'
      (Bi fun i:Fin n => ((fun x:Fin n->Bool => x i),initTags i)):=by
 obtain ⟨gs,o,hm,hlen⟩:=q56 n f s hnc hc
 have hlive0:liveList gs n o 0=Bl n:=by
  have hsub:=(List.filter_sublist (l:=Bl (n+0)) (p:=fun a => decide (q11 n gs o 0 a)))
  simp only [nAZ] at hsub
  refine List.Sublist.eq_of_length hsub ?_
  have hperm:(Bl n).Perm (liveList gs n o 0):=by
    refine (Bk List.nodup_range (vy gs n o 0)).2 ?_
    intro a
    rw [List.mem_range]
    constructor
    . intro ha;exact q133 hm.hev ⟨a,ha⟩ (hdep ⟨a,ha⟩)
    . intro ha;exact by simpa using ((qw gs n o 0 a).1 ha).1
  exact hperm.length_eq.symm
 set tg : ℕ->ℕ:=fun a => if h:a < n then initTags ⟨a,h⟩ else 0
 have hok0:∀ a ∈ liveList gs n o 0,yf n gs f 0 a (tg a):=by
  intro a ha
  rw [hlive0,List.mem_range] at ha
  have hta:tg a=initTags ⟨a,ha⟩:=by simp [tg,ha]
  rw [hta]
  rcases htag ⟨a,ha⟩ with h0 | ⟨h1,hnc0,hlb⟩ | ⟨h3,hnc0,hlb⟩
  . rw [h0];trivial
  . rw [h1]
    have hbd:=(wz n f gs o ⟨a,ha⟩ (cap - 1) hm.hcl hm.hev hnc0 hlb).2
    refine ⟨⟨a,ha⟩,hnc0,?_,?_⟩
    . simp [v3,elim,wf,ha]
    . simp only [v3,List.take_zero,List.drop_zero,AT,zero_add]
      have hzero:elim n [] (wf n ⟨a,ha⟩,[])=(wf n ⟨a,ha⟩,[]):=rfl
      rw [hzero];simp only [AT,zero_add];omega
  . rw [h3]
    have hbd:=(wz n f gs o ⟨a,ha⟩ (cap - 2) hm.hcl hm.hev hnc0 hlb).2
    refine ⟨⟨a,ha⟩,hnc0,?_,?_⟩
    . simp [v3,elim,wf,ha]
    . simp only [v3,List.take_zero,List.drop_zero,AT,zero_add]
      have hzero:elim n [] (wf n ⟨a,ha⟩,[])=(wf n ⟨a,ha⟩,[]):=rfl
      rw [hzero];simp only [AT,zero_add];omega
 have htr:=q123 n f gs o hm gs.length 0 (by omega) tg hok0
 refine ⟨gs.length,by omega,?_⟩
 have heq:(liveList gs n o 0).map (fun a => (val gs n a,tg a)) =
    Bi fun i:Fin n => ((fun x:Fin n->Bool => x i),initTags i):=by
  rw [hlive0]
  apply List.ext_getElem
  . simp
  . intro i h1 h2
    have hi:i < n:=by simpa using h2
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact Prod.ext (q172 gs n ⟨i,hi⟩) (by simp [tg,hi])
 rw [← heq]
 exact htr
def zm {α:Type} (x:Nat) (f:Nat->α) : α :=
 match x with
 | 0 => f 0
 | n+1 => f (Nat.succ n)
lemma v5 {α:Type} (x:Nat) (f:Nat->α):zm x f=f x:=by
 cases x <;> rfl
structure Cfg where
 k:Nat
 sh0:Nat
 sh1:Nat
 shTT:Nat
 all1v:Nat
 goalv:Nat
 lok:Nat
 m0all:Nat
 m0:Nat
 a29_0:Nat
 b5_0:Nat
 m1:Nat
 m12:Nat
 a29_1:Nat
 b5_1:Nat
def q76 (sw:Nat × Nat × Nat × Nat) (w:Nat):Nat :=
 let (d,m01,m10,mEq):=sw
 BF (BF (BE w mEq) (BM (BE w m01) d))
  (Nat.shiftLeft (BE w m10) d)
def ym:List (Nat × Nat × Nat × Nat)->Nat->Nat
 | [],w => w
 | sw::rest,w => ym rest (q76 sw w)
def q72 (sh:Nat):List (Nat × Nat)->List (Nat × Nat)
 | [] => []
 | (w,tg)::rest => zm (BM w sh) fun v => (v,tg)::q72 sh rest
def wx (g:List (Nat × Nat × Nat × Nat)):List (Nat × Nat)->List (Nat × Nat)
 | [] => []
 | (w,tg)::rest => zm (ym g w) fun v => (v,tg)::wx g rest
def M128:Nat:=0x9e3779b97f4a7c15f39cc0605cedc835
def q211:Nat:=0x517cc1b727220a95b3650d1e9a87c3f1
def q210:Nat:=0xbf58476d1ce4e5b994d049bb133111eb
def q209:Nat:=0x2545f4914f6cdd1d6c62272e07bb0142
def q208 (salt w tg:Nat):Nat :=
 let s:=match tg with
  | 0 => salt
  | 1 => BY salt q211
  | 2 => BY salt q210
  | _ => BY salt q209
 zm (BY (BY w (BM w 61)) s) fun x =>
 BM (Nat.mul x (BY x M128)) 104
def q199 (salt:Nat):Nat->List (Nat × Nat)->Nat
 | acc,[] => acc
 | acc,(w,tg)::rest => zm (Bq acc (q208 salt w tg)) fun acc' => q199 salt acc' rest
def q75 (salt:Nat) (ws:List (Nat × Nat)):Nat:=BE (q199 salt 0 ws) 0xFFFFFF
def q205 (T i:Nat):Nat:=BE (BM T (Nat.mul 24 i)) 0xFFFFFF
def q192 (T i:Nat):Nat:=BE (BM T (Nat.mul 32 i)) 0xFFFFFFFF
def q167 (T h:Nat):Nat->Nat->Nat->Nat
 | 0,lo,_ => lo
 | fuel+1,lo,hi =>
  if Bw (Bq lo 2) hi then
   zm (Nat.div (Bq lo hi) 2) fun mid =>
   if Bw (q205 T mid) h then q167 T h fuel mid hi else q167 T h fuel lo mid
  else lo
def q85 (NN FL HT:Nat->Nat) (s h:Nat):Nat :=
 let n:=NN s
 if Bu n 0 then 999999
 else
  let ht:=HT s
  zm (q167 ht h (FL s) 0 n) fun j =>
  if Bu (q205 ht j) h then j else 999999
def twEq (a b:Nat × Nat):Bool:=Bu a.1 b.1&&Bu a.2 b.2
def jy (x:Nat × Nat):List (Nat × Nat)->Option (List (Nat × Nat))
 | [] => none
 | a::rest =>
  if twEq x a then some rest
  else match jy x rest with
   | none => none
   | some r => some (a::r)
def jk:List (Nat × Nat)->List (Nat × Nat)->Bool
 | [],[] => true
 | a::as,bs => match jy a bs with
  | none => false
  | some bs' => jk as bs'
 | _,_ => false
def twLt (a b:Nat × Nat):Bool :=
 if Bu a.1 b.1 then Nat.blt a.2 b.2 else Nat.blt a.1 b.1
def q62 (x:Nat × Nat):List (Nat × Nat)->List (Nat × Nat)
 | [] => [x]
 | a::rest => if twLt x a then x::a::rest else a::q62 x rest
def q125:List (Nat × Nat)->List (Nat × Nat)
 | [] => []
 | a::rest => q62 a (q125 rest)
def q158:List (Nat × Nat)->List (Nat × Nat)->Bool
 | [],_ => false
 | _,[] => false
 | a::as,b::bs =>
  if twEq a b then q158 as bs else twLt a b
def q69 (g:List (Nat × Nat × Nat × Nat)) (ws:List (Nat × Nat)):List (Nat × Nat) :=
 let ws':=q125 (wx g ws)
 if q158 ws' ws then ws' else ws
def q35:List (List (Nat × Nat × Nat × Nat))->List (Nat × Nat)->List (Nat × Nat)
 | [],ws => ws
 | g::rest,ws => q35 rest (q69 g ws)
def q186 (gens:List (List (Nat × Nat × Nat × Nat))) (ws:List (Nat × Nat)):List (Nat × Nat) :=
 let s0:=q125 ws
 match gens with
 | [] => s0
 | [g] => q69 g s0
 | _ => q35 gens (q35 gens s0)
def qi (m0 w0:Nat):Nat :=
 zm (BE w0 m0) fun a =>
 zm (BE (BM w0 1) m0) fun b =>
 zm (BE (BM w0 2) m0) fun c =>
 zm (BY m0 (BE (BM w0 3) m0)) fun nd =>
 zm (BY m0 (BE (BM w0 4) m0)) fun ne =>
 zm (BY m0 (BE (BM w0 5) m0)) fun nf =>
 BO (Bq (Bq (BE nd b) (BE nd c)) (Bq (BE a ne) (BE a nf)))
  (BE (BE a nd) (BE (BF b c) (BF ne nf)))
def yg (sh1 m1 m12 w:Nat):Nat :=
 zm (BM w sh1) fun w0 =>
 zm (BE w0 m1) fun a =>
 zm (BE (BM w0 1) m1) fun b =>
 zm (BE (BM w0 2) m1) fun c =>
 zm (BE (BM w0 3) m1) fun d =>
 zm (BE (BM w0 4) m1) fun e =>
 zm (BE (BM w0 5) m1) fun f =>
 zm (BY m1 d) fun nd =>
 zm (BY m1 e) fun ne =>
 zm (BY m1 f) fun nf =>
 zm (BY m1 a) fun na =>
 zm (BY m1 b) fun nb =>
 zm (BY m1 c) fun nc =>
 zm (BO (Bq (Bq (BE nd b) (BE nd c)) (Bq (BE a ne) (BE a nf)))
  (BE (BE a nd) (BE (BF b c) (BF ne nf)))) fun v1 =>
 zm (BO (Bq (Bq (BE d nb) (BE d nc)) (Bq (BE na e) (BE na f)))
  (BE (BE na d) (BE (BF nb nc) (BF e f)))) fun v2 =>
 zm (BF v1 v2) fun u =>
 zm (BE u m12) fun hi =>
 BF hi (BF (BF (BE v1 (BM v1 1)) (BE v2 (BM v2 1)))
   (BE (BE u m1) (BY m1 (BM hi 1))))
inductive PList where
 | nil:PList
 | cons (w tg alo ahi nahi cw uw a0 v0w v1w postC postU postV0 postV1:Nat) (tail:PList):PList
def kt (c:Cfg):List (Nat × Nat)->Nat × Nat × Nat × Nat × PList
 | [] => (0,0,0,0,PList.nil)
 | (w,tg)::rest =>
  let (pC,pU,pV0,pV1,tl):=kt c rest
  let alo:=BE w c.lok
  let ahi:=BE (BM w c.k) c.lok
  let nahi:=BY c.lok ahi
  let cw:=BY alo ahi
  let uw:=BE cw ahi
  let a0:=BE (BM w c.sh0) c.m0all
  let v0w:=qi c.m0 a0
  let v1w:=yg c.sh1 c.m1 c.m12 w
  (BF cw pC,BF uw pU,Bq v0w pV0,Bq v1w pV1,
   PList.cons w tg alo ahi nahi cw uw a0 v0w v1w pC pU pV0 pV1 tl)
def q164:List (Nat × Nat)->Nat
 | [] => 0
 | _::rest => Bq 1 (q164 rest)
def yz (x:Nat):List (Nat × Nat)->Bool
 | [] => false
 | (a,_)::rest => if Bu x a then true else yz x rest
def qx:List (Nat × Nat)->List (Nat × Nat)->List (Nat × Nat)
 | [],ys => ys
 | a::xs,ys => qx xs (a::ys)
def EK:PList->List (Nat × Nat)
 | PList.nil => []
 | PList.cons w tg _ _ _ _ _ _ _ _ _ _ _ _ tl => (w,tg)::EK tl
def qj (all1v:Nat) (ws:List (Nat × Nat)) (w:Nat):Bool :=
 !(Bu w 0)&&!(Bu w all1v)&&!(yz w ws)
def qb (c:Cfg) (v0Acc v0w:Nat):Bool :=
 Bu (BE (Bq (Bq v0Acc v0w) c.a29_0) c.b5_0) c.b5_0
def z3 (c:Cfg) (v1Tot:Nat):Bool :=
 Bu (BE (Bq v1Tot c.a29_1) c.b5_1) c.b5_1
def ke (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
  (a ta alo nahi a0:Nat) (pre:List (Nat × Nat)):Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,PList.nil => false
 | pmU,pmV0,mid,PList.cons b tb blo _ nbhi _ ub b0 v0b _ _ postU postV0 _ post =>
  let missU:=BY c.lok (BF pmU postU)
  let orHit :=
   !(Bu ta 2)&&!(Bu tb 2) &&
   Bu (BE missU (BF alo blo)) 0 &&
   qb c (Bq pmV0 postV0) (qi c.m0 (BF a0 b0)) &&
   (let w:=BF a b;qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (EK post))))
  if orHit then true
  else
   let andHit :=
    !(Bu ta 1)&&!(Bu tb 1) &&
    Bu (BE missU (BF nahi nbhi)) 0 &&
    qb c (Bq pmV0 postV0) (qi c.m0 (BE a0 b0)) &&
    (let w:=BE a b;let wt:=if Bu ta 3||Bu tb 3 then 1 else 0;
     qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (EK post))))
   if andHit then true
   else ke c ws onSurv a ta alo nahi a0 pre
    (BF pmU ub) (Bq pmV0 v0b) ((b,tb)::mid) post
def q98 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool) :
  Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,PList.nil => false
 | preU,preV0,pre,PList.cons a ta alo _ nahi _ ua a0 v0a _ _ _ _ _ suf =>
  if ke c ws onSurv a ta alo nahi a0 pre preU preV0 [] suf then true
  else q98 c ws onSurv (BF preU ua) (Bq preV0 v0a) ((a,ta)::pre) suf
def vx (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
  (a ta alo nahi a0 v0a:Nat) (pre:List (Nat × Nat)):Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,PList.nil => false
 | pmU,pmV0,mid,PList.cons b tb blo _ nbhi _ ub b0 v0b _ _ postU postV0 _ post =>
  let missU:=BY c.lok (BF pmU postU)
  let orHit :=
   if Bu ta 2||Bu tb 2 then false
   else
    let okOrA:=Bu (BE missU alo) 0
    let okOrB:=Bu (BE missU blo) 0
    if okOrA then
     let w:=BF a b
     let rV0:=Bq pmV0 postV0
     let v0w:=qi c.m0 (BF a0 b0)
     if okOrB&&qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (EK post))) then true
     else if !(Bu ta 1)&&qb c (Bq rV0 v0a) v0w&&qj c.all1v ws w &&
         onSurv ((w,0)::(a,if Bu ta 3 then 1 else 0)::qx pre (qx mid (EK post))) then true
     else !(Bu tb 1)&&okOrB&&qb c (Bq rV0 v0b) v0w&&qj c.all1v ws w &&
       onSurv ((w,0)::(b,if Bu tb 3 then 1 else 0)::qx pre (qx mid (EK post)))
    else if okOrB&&!(Bu tb 1) then
     let w:=BF a b
     let rV0:=Bq pmV0 postV0
     qb c (Bq rV0 v0b) (qi c.m0 (BF a0 b0))&&qj c.all1v ws w &&
     onSurv ((w,0)::(b,if Bu tb 3 then 1 else 0)::qx pre (qx mid (EK post)))
    else false
  if orHit then true
  else
   let andHit :=
    if Bu ta 1||Bu tb 1 then false
    else
     let okAndA:=Bu (BE missU nahi) 0
     let okAndB:=Bu (BE missU nbhi) 0
     if okAndA then
      let w:=BE a b
      let wt:=if Bu ta 3||Bu tb 3 then 1 else 0
      let rV0:=Bq pmV0 postV0
      let v0w:=qi c.m0 (BE a0 b0)
      if okAndB&&qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (EK post))) then true
      else if Bu ta 0&&qb c (Bq rV0 v0a) v0w&&qj c.all1v ws w &&
          onSurv ((w,wt)::(a,0)::qx pre (qx mid (EK post))) then true
      else Bu tb 0&&okAndB&&qb c (Bq rV0 v0b) v0w&&qj c.all1v ws w &&
        onSurv ((w,wt)::(b,0)::qx pre (qx mid (EK post)))
     else if okAndB&&Bu tb 0 then
      let w:=BE a b
      let wt:=if Bu ta 3 then 1 else 0
      let rV0:=Bq pmV0 postV0
      qb c (Bq rV0 v0b) (qi c.m0 (BE a0 b0))&&qj c.all1v ws w &&
      onSurv ((w,wt)::(b,0)::qx pre (qx mid (EK post)))
     else false
   if andHit then true
   else vx c ws onSurv a ta alo nahi a0 v0a pre
    (BF pmU ub) (Bq pmV0 v0b) ((b,tb)::mid) post
def js (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool) :
  Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,PList.nil => false
 | preU,preV0,pre,PList.cons a ta alo _ nahi _ ua a0 v0a _ _ _ _ _ suf =>
  if vx c ws onSurv a ta alo nahi a0 v0a pre preU preV0 [] suf then true
  else js c ws onSurv (BF preU ua) (Bq preV0 v0a) ((a,ta)::pre) suf
def we (c:Cfg) (ws:List (Nat × Nat))
  (a ta alo nahi a0 v0a:Nat):Nat->Nat->PList->Bool
 | _,_,PList.nil => false
 | pmU,pmV0,PList.cons b tb blo _ nbhi _ ub b0 v0b _ _ postU postV0 _ post =>
  let missU:=BY c.lok (BF pmU postU)
  let orHit :=
   if Bu ta 2||Bu tb 2 then false
   else
    let okOrA:=Bu (BE missU alo) 0
    let okOrB:=Bu (BE missU blo) 0
    if okOrA then
     let w:=BF a b
     let rV0:=Bq pmV0 postV0
     let v0w:=qi c.m0 (BF a0 b0)
     (okOrB&&qj c.all1v ws w) ||
     (!(Bu ta 1)&&qb c (Bq rV0 v0a) v0w&&qj c.all1v ws w) ||
     (!(Bu tb 1)&&okOrB&&qb c (Bq rV0 v0b) v0w&&qj c.all1v ws w)
    else if okOrB&&!(Bu tb 1) then
     qb c (Bq (Bq pmV0 postV0) v0b) (qi c.m0 (BF a0 b0))&&qj c.all1v ws (BF a b)
    else false
  if orHit then true
  else
   let andHit :=
    if Bu ta 1||Bu tb 1 then false
    else
     let okAndA:=Bu (BE missU nahi) 0
     let okAndB:=Bu (BE missU nbhi) 0
     if okAndA then
      let w:=BE a b
      let rV0:=Bq pmV0 postV0
      let v0w:=qi c.m0 (BE a0 b0)
      (okAndB&&qj c.all1v ws w) ||
      (Bu ta 0&&qb c (Bq rV0 v0a) v0w&&qj c.all1v ws w) ||
      (Bu tb 0&&okAndB&&qb c (Bq rV0 v0b) v0w&&qj c.all1v ws w)
     else if okAndB&&Bu tb 0 then
      qb c (Bq (Bq pmV0 postV0) v0b) (qi c.m0 (BE a0 b0))&&qj c.all1v ws (BE a b)
     else false
   if andHit then true
   else we c ws a ta alo nahi a0 v0a (BF pmU ub) (Bq pmV0 v0b) post
def q26 (c:Cfg) (ws:List (Nat × Nat)):Nat->Nat->PList->Bool
 | _,_,PList.nil => false
 | preU,preV0,PList.cons a ta alo _ nahi _ ua a0 v0a _ _ _ _ _ suf =>
  if we c ws a ta alo nahi a0 v0a preU preV0 suf then true
  else q26 c ws (BF preU ua) (Bq preV0 v0a) suf
def w7 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool) :
  Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,PList.nil => false
 | preU,preV0,pre,PList.cons a ta alo _ _ cw ua a0 v0a _ _ postU postV0 _ suf =>
  let hit :=
   !(Bu ta 1)&&!(Bu ta 2) &&
   (let uw:=BE cw alo;
    Bu (BF (BF preU postU) uw) c.lok &&
    qb c (Bq preV0 postV0) (qi c.m0 (BY a0 c.m0all)) &&
    (let w:=BY a c.all1v;let wt:=if Bu ta 3 then 2 else 0;
     qj c.all1v ws w&&onSurv ((w,wt)::qx pre (EK suf))))
  if hit then true
  else w7 c ws onSurv (BF preU ua) (Bq preV0 v0a) ((a,ta)::pre) suf
def kd (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (onSurv:List (Nat × Nat)->Bool)
  (a ta alo ahi nahi a0 v0a:Nat) (pre:List (Nat × Nat)) :
  Nat->Nat->Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,_,_,PList.nil => false
 | pmC,pmU,pmV0,pmV1,mid,PList.cons b tb blo bhi nbhi cb ub b0 v0b v1b postC postU postV0 postV1 post =>
  let rC:=BF pmC postC
  let rV1:=Bq pmV1 postV1
  let missU:=BY c.lok (BF pmU postU)
  let orHit :=
   if Bu ta 2||Bu tb 2 then false
   else
    let w:=BF a b
    let cw:=BY (BF alo blo) (BF ahi bhi)
    if hasUp then
     let okA:=Bu (BE missU alo) 0
     let okB:=Bu (BE missU blo) 0
     let rV0:=Bq pmV0 postV0
     let v0w:=qi c.m0 (BF a0 b0)
     if Bu (BF rC cw) c.lok&&((okA&&okB)||z3 c (Bq rV1 (yg c.sh1 c.m1 c.m12 w))) &&
       qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (EK post))) then true
     else if !(Bu ta 1)&&okA&&qb c (Bq rV0 v0a) v0w&&qj c.all1v ws w &&
          onSurv ((w,0)::(a,if Bu ta 3 then 1 else 0)::qx pre (qx mid (EK post))) then true
     else !(Bu tb 1)&&okB&&qb c (Bq rV0 v0b) v0w&&qj c.all1v ws w &&
        onSurv ((w,0)::(b,if Bu tb 3 then 1 else 0)::qx pre (qx mid (EK post)))
    else
     Bu (BF rC cw) c.lok&&z3 c (Bq rV1 (yg c.sh1 c.m1 c.m12 w)) &&
     qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (EK post)))
  if orHit then true
  else
   let andHit :=
    if Bu ta 1||Bu tb 1 then false
    else
     let w:=BE a b
     let wt:=if Bu ta 3||Bu tb 3 then 1 else 0
     let cw:=BY (BE alo blo) (BE ahi bhi)
     if hasUp then
      let okA:=Bu (BE missU nahi) 0
      let okB:=Bu (BE missU nbhi) 0
      let rV0:=Bq pmV0 postV0
      let v0w:=qi c.m0 (BE a0 b0)
      if Bu (BF rC cw) c.lok&&((okA&&okB)||z3 c (Bq rV1 (yg c.sh1 c.m1 c.m12 w))) &&
        qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (EK post))) then true
      else if Bu ta 0&&okA&&qb c (Bq rV0 v0a) v0w&&qj c.all1v ws w &&
           onSurv ((w,wt)::(a,0)::qx pre (qx mid (EK post))) then true
      else Bu tb 0&&okB&&qb c (Bq rV0 v0b) v0w&&qj c.all1v ws w &&
         onSurv ((w,wt)::(b,0)::qx pre (qx mid (EK post)))
     else
      Bu (BF rC cw) c.lok&&z3 c (Bq rV1 (yg c.sh1 c.m1 c.m12 w)) &&
      qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (EK post)))
   if andHit then true
   else kd c ws hasUp onSurv a ta alo ahi nahi a0 v0a pre
    (BF pmC cb) (BF pmU ub) (Bq pmV0 v0b) (Bq pmV1 v1b) ((b,tb)::mid) post
def q96 (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (onSurv:List (Nat × Nat)->Bool) :
  Nat->Nat->Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,_,_,PList.nil => false
 | preC,preU,preV0,preV1,pre,PList.cons a ta alo ahi nahi ca ua a0 v0a v1a _ _ _ _ suf =>
  if kd c ws hasUp onSurv a ta alo ahi nahi a0 v0a pre preC preU preV0 preV1 [] suf then true
  else q96 c ws hasUp onSurv (BF preC ca) (BF preU ua) (Bq preV0 v0a) (Bq preV1 v1a) ((a,ta)::pre) suf
def w6 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool) :
  Nat->Nat->Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,_,_,PList.nil => false
 | preC,preU,preV0,preV1,pre,PList.cons a ta alo _ _ ca ua a0 v0a v1a postC postU postV0 postV1 suf =>
  let hit :=
   if Bu ta 1||Bu ta 2 then false
   else
    let w:=BY a c.all1v
    let wt:=if Bu ta 3 then 2 else 0
    let uw:=BE ca alo
    let rC:=BF preC postC
    let rU:=BF preU postU
    let rV0:=Bq preV0 postV0
    let rV1:=Bq preV1 postV1
    (Bu (BF rC ca) c.lok &&
     (Bu (BF rU uw) c.lok||z3 c (Bq rV1 v1a)) &&
     qj c.all1v ws w&&onSurv ((w,wt)::qx pre (EK suf))) ||
    (Bu ta 0&&Bu (BF rU ca) c.lok &&
     qb c (Bq rV0 v0a) (qi c.m0 (BY a0 c.m0all)) &&
     qj c.all1v ws w&&onSurv ((w,0)::(a,0)::qx pre (EK suf)))
  if hit then true
  else w6 c ws onSurv (BF preC ca) (BF preU ua) (Bq preV0 v0a) (Bq preV1 v1a) ((a,ta)::pre) suf
def kc (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (totV0:Nat) (onSurv:List (Nat × Nat)->Bool)
  (a ta alo ahi nahi ca a0 v1a:Nat) (pre:List (Nat × Nat)) :
  Nat->Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,_,PList.nil => false
 | pmC,pmU,pmV1,mid,PList.cons b tb blo bhi nbhi cb ub b0 _ v1b postC postU _ postV1 post =>
  let rC:=BF pmC postC
  let rV1:=Bq pmV1 postV1
  let missU:=BY c.lok (BF pmU postU)
  let rest:=qx pre (qx mid (EK post))
  let orHit :=
   if Bu ta 2||Bu tb 2 then false
   else
    let w:=BF a b
    let cw:=BY (BF alo blo) (BF ahi bhi)
    let v1w:=yg c.sh1 c.m1 c.m12 w
    let ta':=if Bu ta 3 then 1 else 0
    let tb':=if Bu tb 3 then 1 else 0
    if hasUp then
     let okA:=Bu (BE missU alo) 0
     let okB:=Bu (BE missU blo) 0
     (Bu (BF rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,0)::rest)) ||
     (!(Bu ta 1)&&Bu (BF (BF rC ca) cw) c.lok&&(okA||z3 c (Bq (Bq rV1 v1a) v1w))&&qj c.all1v ws w&&onSurv ((w,0)::(a,ta')::rest)) ||
     (!(Bu tb 1)&&Bu (BF (BF rC cb) cw) c.lok&&(okB||z3 c (Bq (Bq rV1 v1b) v1w))&&qj c.all1v ws w&&onSurv ((w,0)::(b,tb')::rest)) ||
     (!(Bu ta 1)&&!(Bu tb 1)&&qb c totV0 (qi c.m0 (BF a0 b0))&&qj c.all1v ws w&&onSurv ((w,0)::(a,ta')::(b,tb')::rest))
    else
     (Bu (BF rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,0)::rest)) ||
     (!(Bu ta 1)&&Bu (BF (BF rC ca) cw) c.lok&&z3 c (Bq (Bq rV1 v1a) v1w)&&qj c.all1v ws w&&onSurv ((w,0)::(a,ta')::rest)) ||
     (!(Bu tb 1)&&Bu (BF (BF rC cb) cw) c.lok&&z3 c (Bq (Bq rV1 v1b) v1w)&&qj c.all1v ws w&&onSurv ((w,0)::(b,tb')::rest))
  if orHit then true
  else
   let andHit :=
    if Bu ta 1||Bu tb 1 then false
    else
     let w:=BE a b
     let wt:=if Bu ta 3||Bu tb 3 then 1 else 0
     let cw:=BY (BE alo blo) (BE ahi bhi)
     let v1w:=yg c.sh1 c.m1 c.m12 w
     if hasUp then
      let okA:=Bu (BE missU nahi) 0
      let okB:=Bu (BE missU nbhi) 0
      (Bu (BF rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,wt)::rest)) ||
      (Bu ta 0&&Bu (BF (BF rC ca) cw) c.lok&&(okA||z3 c (Bq (Bq rV1 v1a) v1w))&&qj c.all1v ws w&&onSurv ((w,wt)::(a,0)::rest)) ||
      (Bu tb 0&&Bu (BF (BF rC cb) cw) c.lok&&(okB||z3 c (Bq (Bq rV1 v1b) v1w))&&qj c.all1v ws w&&onSurv ((w,wt)::(b,0)::rest)) ||
      (Bu ta 0&&Bu tb 0&&qb c totV0 (qi c.m0 (BE a0 b0))&&qj c.all1v ws w&&onSurv ((w,0)::ws))
     else
      (Bu (BF rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,wt)::rest)) ||
      (Bu ta 0&&Bu (BF (BF rC ca) cw) c.lok&&z3 c (Bq (Bq rV1 v1a) v1w)&&qj c.all1v ws w&&onSurv ((w,wt)::(a,0)::rest)) ||
      (Bu tb 0&&Bu (BF (BF rC cb) cw) c.lok&&z3 c (Bq (Bq rV1 v1b) v1w)&&qj c.all1v ws w&&onSurv ((w,wt)::(b,0)::rest))
   if andHit then true
   else kc c ws hasUp totV0 onSurv a ta alo ahi nahi ca a0 v1a pre
    (BF pmC cb) (BF pmU ub) (Bq pmV1 v1b) ((b,tb)::mid) post
def q94 (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (totV0:Nat) (onSurv:List (Nat × Nat)->Bool) :
  Nat->Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,_,PList.nil => false
 | preC,preU,preV1,pre,PList.cons a ta alo ahi nahi ca ua a0 _ v1a _ _ _ _ suf =>
  if kc c ws hasUp totV0 onSurv a ta alo ahi nahi ca a0 v1a pre preC preU preV1 [] suf then true
  else q94 c ws hasUp totV0 onSurv (BF preC ca) (BF preU ua) (Bq preV1 v1a) ((a,ta)::pre) suf
def w5 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool) :
  Nat->List (Nat × Nat)->PList->Bool
 | _,_,PList.nil => false
 | preC,pre,PList.cons a ta _ _ _ ca _ _ _ _ postC _ _ _ suf =>
  let hit :=
   !(Bu ta 1)&&!(Bu ta 2) &&
   (let w:=BY a c.all1v;let wt:=if Bu ta 3 then 2 else 0;
    qj c.all1v ws w &&
    ((Bu (BF (BF preC postC) ca) c.lok&&onSurv ((w,wt)::qx pre (EK suf))) ||
     (Bu ta 0&&onSurv ((w,0)::ws))))
  if hit then true
  else w5 c ws onSurv (BF preC ca) ((a,ta)::pre) suf
def k9 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
  (a ta alo ahi ca:Nat) (pre:List (Nat × Nat)):Nat->List (Nat × Nat)->PList->Bool
 | _,_,PList.nil => false
 | pmC,mid,PList.cons b tb blo bhi _ cb _ _ _ _ postC _ _ _ post =>
  let rC:=BF pmC postC
  let rest:=qx pre (qx mid (EK post))
  let orHit :=
   !(Bu ta 2)&&!(Bu tb 2) &&
   (let w:=BF a b
    let cw:=BY (BF alo blo) (BF ahi bhi)
    let ta':=if Bu ta 3 then 1 else 0
    let tb':=if Bu tb 3 then 1 else 0
    qj c.all1v ws w &&
    ((Bu (BF rC cw) c.lok&&onSurv ((w,0)::rest)) ||
     (!(Bu ta 1)&&Bu (BF (BF rC ca) cw) c.lok&&onSurv ((w,0)::(a,ta')::rest)) ||
     (!(Bu tb 1)&&Bu (BF (BF rC cb) cw) c.lok&&onSurv ((w,0)::(b,tb')::rest)) ||
     (!(Bu ta 1)&&!(Bu tb 1)&&onSurv ((w,0)::(a,ta')::(b,tb')::rest))))
  if orHit then true
  else
   let andHit :=
     !(Bu ta 1)&&!(Bu tb 1) &&
     (let w:=BE a b
      let wt:=if Bu ta 3||Bu tb 3 then 1 else 0
      let cw:=BY (BE alo blo) (BE ahi bhi)
      qj c.all1v ws w &&
      ((Bu (BF rC cw) c.lok&&onSurv ((w,wt)::rest)) ||
       (Bu ta 0&&Bu (BF (BF rC ca) cw) c.lok&&onSurv ((w,wt)::(a,0)::rest)) ||
       (Bu tb 0&&Bu (BF (BF rC cb) cw) c.lok&&onSurv ((w,wt)::(b,0)::rest)) ||
       (Bu ta 0&&Bu tb 0&&onSurv ((w,0)::ws))))
   if andHit then true
   else k9 c ws onSurv a ta alo ahi ca pre (BF pmC cb) ((b,tb)::mid) post
def q92 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool) :
  Nat->List (Nat × Nat)->PList->Bool
 | _,_,PList.nil => false
 | preC,pre,PList.cons a ta alo ahi _ ca _ _ _ _ _ _ _ _ suf =>
  if k9 c ws onSurv a ta alo ahi ca pre preC [] suf then true
  else q92 c ws onSurv (BF preC ca) ((a,ta)::pre) suf
def j6 (c:Cfg) (ws:List (Nat × Nat)):Bool :=
 match ws with
 | [(a,_)] => Bu (BY a c.all1v) c.goalv
 | [(a,_),(b,_)] => Bu (BF a b) c.goalv||Bu (BE a b) c.goalv
 | _ => false
def Ff (c:Cfg) (s:Nat) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool):Bool :=
 if Bu s 0 then j6 c ws
 else
  let len:=q164 ws
  let slack:=BO (Bq s 2) len
  let (_,totU,totV0,totV1,pl):=kt c ws
  let hasUp:=Bu totU c.lok
  match slack with
  | 0 => hasUp&&q98 c ws onSurv 0 0 [] pl
  | 1 =>
   let hasSym1:=z3 c totV1
   if hasSym1 then w7 c ws onSurv 0 0 [] pl||q96 c ws hasUp onSurv 0 0 0 0 [] pl
   else hasUp&&js c ws onSurv 0 0 [] pl
  | 2 => w6 c ws onSurv 0 0 0 0 [] pl||q94 c ws hasUp totV0 onSurv 0 0 0 [] pl
  | _ => w5 c ws onSurv 0 [] pl||q92 c ws onSurv 0 [] pl
def Fg (c:Cfg) (s:Nat) (ws:List (Nat × Nat)):Bool :=
 if Bu s 0 then j6 c ws
 else
  let len:=q164 ws
  let slack:=BO (Bq s 2) len
  let (_,totU,totV0,totV1,pl):=kt c ws
  let hasUp:=Bu totU c.lok
  match slack with
  | 0 => hasUp&&q98 c ws (fun _ => true) 0 0 [] pl
  | 1 =>
   let hasSym1:=z3 c totV1
   if hasSym1 then w7 c ws (fun _ => true) 0 0 [] pl||q96 c ws hasUp (fun _ => true) 0 0 0 0 [] pl
   else hasUp&&q26 c ws 0 0 pl
  | 2 => w6 c ws (fun _ => true) 0 0 0 0 [] pl||q94 c ws hasUp totV0 (fun _ => true) 0 0 0 [] pl
  | _ => w5 c ws (fun _ => true) 0 [] pl||q92 c ws (fun _ => true) 0 [] pl
def q42 (pid:Nat):Nat->Nat->Nat × Nat
 | 0,j => (0,j)
 | fuel+1,j =>
  let t:=Nat.div (Nat.mul (Bq j 1) j) 2
  if Bw t pid then q42 pid fuel (Bq j 1)
  else (BO pid (Nat.div (Nat.mul j (BO j 1)) 2),j)
def jw:Nat->List (Nat × Nat)->Nat × Nat
 | _,[] => (0,0)
 | 0,a::_ => a
 | k+1,_::rest => jw k rest
def q38:Nat->List (Nat × Nat)->List (Nat × Nat)
 | _,[] => []
 | 0,_::rest => rest
 | k+1,a::rest => a::q38 k rest
def q203 (all1v code:Nat) (ws:List (Nat × Nat)):List (Nat × Nat) :=
 if Bw code 32 then
  zm (BO code 1) fun c =>
  zm (BM c 1) fun i =>
  let save:=Bu (BE c 1) 1
  let (a,ta):=jw i ws
  let wt:=if Bu ta 3 then 2 else 0
  zm (BY a all1v) fun w =>
  let r:=q38 i ws
  if save then (w,wt)::(a,0)::r else (w,wt)::r
 else
  zm (BO code 33) fun rem =>
  let kb:=Bu (BE rem 1) 1
  let ka:=Bu (BE (BM rem 1) 1) 1
  let conj:=Bu (BE (BM rem 2) 1) 1
  let (i,j):=q42 (BM rem 3) 16 1
  let (a,ta):=jw i ws
  let (b,tb):=jw j ws
  let r:=q38 i (q38 j ws)
  if conj then
   let wt:=if Bu ta 3||Bu tb 3 then 1 else 0
   zm (BE a b) fun w =>
   let r1:=if kb then (b,0)::r else r
   let r2:=if ka then (a,0)::r1 else r1
   (w,wt)::r2
  else
   zm (BF a b) fun w =>
   let r1:=if kb then (b,if Bu tb 3 then 1 else 0)::r else r
   let r2:=if ka then (a,if Bu ta 3 then 1 else 0)::r1 else r1
   (w,0)::r2
def q120 (all1v:Nat) (xs:List (Nat × Nat)) (PT:Nat->Nat):Nat->Nat->Nat->List (Nat × Nat)
 | 0,_,_ => xs
 | d+1,s,j =>
  zm (q192 (PT s) j) fun e =>
  zm (BE e 1023) fun code =>
  if Bu code 0 then xs
  else zm (BE (BM e 10) 8191) fun pidx =>
   q203 all1v code (q120 all1v xs PT d (Bq s 1) pidx)
def Rgen (all1v cap:Nat) (xs:List (Nat × Nat)) (PT:Nat->Nat) (s j:Nat):List (Nat × Nat) :=
 q120 all1v xs PT (BO cap s) s j
def DG (shTT salt:Nat) (g0:List (Nat × Nat × Nat × Nat))
  (Rtt:Nat->Nat->List (Nat × Nat)) (NN FL HT:Nat->Nat)
  (s:Nat) (zs:List (Nat × Nat)):Bool :=
 let ztt:=q72 shTT zs
 zm (q75 salt ztt) fun h0 =>
 zm (q85 NN FL HT s h0) fun j0 =>
 if !(Bu j0 999999)&&jk ztt (Rtt s j0) then true
 else
  let ztt1:=wx g0 ztt
  zm (q75 salt ztt1) fun h1 =>
  zm (q85 NN FL HT s h1) fun j1 =>
  !(Bu j1 999999)&&jk ztt1 (Rtt s j1)
def vm (salt:Nat) (Rtt:Nat->Nat->List (Nat × Nat)) (NN FL HT:Nat->Nat)
  (s:Nat):List (List (Nat × Nat × Nat × Nat))->List (Nat × Nat)->Bool
 | [],ztt =>
  zm (q75 salt ztt) fun h =>
  zm (q85 NN FL HT s h) fun j =>
  !(Bu j 999999)&&jk ztt (Rtt s j)
 | g::rest,ztt =>
  zm (q75 salt ztt) fun h =>
  zm (q85 NN FL HT s h) fun j =>
  if !(Bu j 999999)&&jk ztt (Rtt s j) then true
  else vm salt Rtt NN FL HT s rest (wx g ztt)
def DJ (shTT salt:Nat) (path:List (List (Nat × Nat × Nat × Nat)))
  (Rtt:Nat->Nat->List (Nat × Nat)) (NN FL HT:Nat->Nat)
  (s:Nat) (zs:List (Nat × Nat)):Bool :=
 vm salt Rtt NN FL HT s path (q72 shTT zs)
def DI (shTT salt:Nat) (gens:List (List (Nat × Nat × Nat × Nat)))
  (aut:Nat->List (Nat × Nat × Nat × Nat))
  (Rtt:Nat->Nat->List (Nat × Nat)) (NN FL HT PT:Nat->Nat)
  (s:Nat) (zs:List (Nat × Nat)):Bool :=
 let zsc:=q186 gens (q72 shTT zs)
 zm (q75 salt zsc) fun h =>
 zm (q85 NN FL HT s h) fun j =>
 if Bu j 999999 then false
 else
  zm (BM (q192 (PT s) j) 23) fun aidx =>
  jk zsc (wx (aut aidx) (Rtt s j))
def bar (cfg:Cfg) (findFn:Nat->List (Nat × Nat)->Bool) (R:Nat->Nat->List (Nat × Nat)):Nat->Nat->Bool
 | 0,i => match R 0 i with
  | [(w,_)] => !(Bu w cfg.goalv)
  | _ => true
 | s+1,i =>
  let ws:=R (Bq s 1) i
  !(Ff cfg s ws fun zs =>
   !(findFn s zs)&&(Bu s 0||Fg cfg (BO s 1) zs))
def span (f:Nat->Bool):Nat->Nat->Bool
 | 0,_ => true
 | n+1,i => f i&&span f n (Bq i 1)
def q1 (n r:Nat):Fin n->Bool:=fun i => r.testBit i.val
def q146 {n:Nat} (x:Fin n->Bool):Nat :=
 (AE n).foldr (fun i acc => if x i then acc|||(1 <<< i.val) else acc) 0
lemma qp {m:Nat} (hm:m≠0):(1:Nat).testBit m=false:=by
 cases m with
 | zero => contradiction
 | succ k => simp [BW]
lemma z7 {x m:Nat} (h:x.testBit m=true) :
  (x / 2 ^ m) % 2=1:=by
 rw [BR] at h
 exact of_decide_eq_true h
lemma z5 {x m:Nat} (h:x.testBit m=false) :
  (x / 2 ^ m) % 2=0:=by
 rw [BR] at h
 have:=of_decide_eq_false h
 omega
lemma zg {x m:Nat} (h:x.testBit m=true) : 2 ^ m<=x:=by
 have h1:=z7 h
 have h2 : 1<=x / 2 ^ m:=by generalize x / 2 ^ m=q at h1 ⊢;omega
 have h3:=Nat.mul_le_mul_right (2 ^ m) h2
 have h4:=Nat.div_mul_le_self x (2 ^ m)
 omega
lemma vz {y m:Nat} (h:y.testBit m=false) :
  y % 2 ^ (m+1) < 2 ^ m:=by
 have h0:(y / 2 ^ m) % 2=0:=z5 h
 have h1:y % 2 ^ (m+1) / 2 ^ m=(y / 2 ^ m) % 2:=by
  rw [BL,Nat.mod_mul_right_div_self]
 have h2:y % 2 ^ (m+1) / 2 ^ m=0:=by rw [h1,h0]
 exact (Nat.div_eq_zero_iff.1 h2).resolve_left (Nat.ne_of_gt (n2P m))
lemma vk {y m:Nat} (h:y.testBit m=false) (k:Nat) :
   (y+2 ^ m).testBit k=if k=m then true else y.testBit k:=by
 by_cases hkm:k=m
 . subst hkm
   have h0:=z5 h
   rw [BR,Br _ (n2P k)]
   simp;omega
 . simp only [hkm,↓reduceIte]
   by_cases hlt:k < m
   . have hdv : 2 ^ m=2 ^ k*2 ^ (m - k):=by
      rw [← BJ,Bt (le_of_lt hlt)]
     have hge : 1<=m - k:=by omega
     have hev : 2 ^ (m - k) % 2=0:=by
      obtain ⟨q,hq⟩:=BB hge
      rw [hq,BL];omega
     rw [BR,BR,hdv,
       BI (2 ^ k),Bs _ _ (n2P k)]
     have:(y / 2 ^ k+2 ^ (m - k)) % 2=(y / 2 ^ k) % 2:=by omega
     rw [this]
   . have hge:m+1<=k:=by omega
     have hrem:y % 2 ^ (m+1)+2 ^ m < 2 ^ (m+1):=by
      have hltm:=vz h
      have hpw : 2 ^ (m+1)=2 ^ m*2:=BL 2 m
      omega
     have hdiv1:(y+2 ^ m) / 2 ^ (m+1)=y / 2 ^ (m+1):=by
      have hd:y=2 ^ (m+1)*(y / 2 ^ (m+1))+y % 2 ^ (m+1) :=
       (By y (2 ^ (m+1))).symm
      conv_lhs => rw [hd,nAA]
      rw [Nat.mul_add_div (n2P (m+1)),BA hrem,nAZ]
     have hpow : 2 ^ k=2 ^ (m+1)*2 ^ (k - (m+1)):=by
      rw [← BJ,Bt hge]
     rw [BR,BR,hpow,
       ← Bz,← Bz,hdiv1]
lemma qs {y m:Nat} (h:y.testBit m=false) :
   y+2 ^ m=y^^^2 ^ m:=by
 apply nEQ;intro k
 rw [vk h,nTX,BX]
 by_cases hkm:k=m
 . subst hkm;simp [h]
 . simp [hkm,Ne.symm hkm]
lemma jl {n:Nat} (x:Fin n->Bool) (k:Nat) :
  (q146 x).testBit k=if h:k < n then x ⟨k,h⟩ else false:=by
 have hgen:∀ (l:List (Fin n)),l.Nodup ->
   (l.foldr (fun i acc => if x i then acc|||(1 <<< i.val) else acc) 0).testBit k =
   if h:k < n then (if ⟨k,h⟩ ∈ l then x ⟨k,h⟩ else false) else false:=by
  intro l hnd
  induction l with
  | nil => simp
  | cons a t ih =>
   obtain ⟨hat,hndt⟩:=List.nodup_cons.1 hnd
   simp only [lFC]
   have iht:=ih hndt
   by_cases hxa:x a=true
   . simp only [hxa,↓reduceIte,nTO,BV,iht]
     by_cases hk:k < n
     . simp only [hk,↓reduceDIte,lMM]
       by_cases heq:(⟨k,hk⟩:Fin n)=a
       . subst heq;simp [hxa]
       . have hne:k≠a.val:=fun e => heq (Fin.ext e)
         have h0:(decide (a.val<=k)&&(1:Nat).testBit (k - a.val))=false:=by
          cases hle:decide (a.val<=k)
          . simp
          . have hle':a.val<=k:=of_decide_eq_true hle
            simp [qp (by omega:k - a.val≠0)]
         simp [heq,h0]
     . have hne:a.val < k:=by omega
       simp [hk,qp (by omega:k - a.val≠0)]
   . simp only [hxa,bFT,↓reduceIte,iht]
     by_cases hk:k < n
     . simp only [hk,↓reduceDIte,lMM]
       by_cases heq:(⟨k,hk⟩:Fin n)=a
       . rw [heq];simp [hat,hxa]
       . simp [heq]
     . simp [hk]
 have h:=hgen (AE n) (List.nodup_finRange n)
 simpa [q146,Be] using h
lemma q178 {n:Nat} (x:Fin n->Bool):q146 x < 2 ^ n:=by
 apply BG
 intro k hk
 rw [jl]
 simp [show ¬ k < n by omega]
lemma q57 {n:Nat} (x:Fin n->Bool):q1 n (q146 x)=x:=by
 funext i
 simp [q1,jl,i.isLt]
def encL {n:Nat} (rows:List Nat) (f:BFn n):Nat :=
 rows.foldr (fun r acc => acc*2+if f (q1 n r) then 1 else 0) 0
def encTT (n:Nat) (f:BFn n):Nat:=encL (Bl (2 ^ n)) f
lemma z8 {n:Nat} (rows:List Nat) (f:BFn n) (i:Nat) :
  (encL rows f).testBit i=match rows[i]? with | some r => f (q1 n r) | none => false:=by
 induction rows generalizing i with
 | nil => simp [encL]
 | cons r rest ih =>
  have hcons:encL (r::rest) f=encL rest f*2+if f (q1 n r) then 1 else 0:=rfl
  rw [hcons]
  cases i with
  | zero =>
   cases h:f (q1 n r) <;> simp [h,Nat.testBit_zero]
  | succ k =>
   rw [BW]
   have hd:(encL rest f*2+if f (q1 n r) then 1 else 0) / 2=encL rest f:=by
    cases h:f (q1 n r) <;> simp only [h,↓reduceIte,bFT] <;> omega
   rw [hd]
   exact ih k
lemma q39 {n:Nat} (rows:List Nat):encL (n:=n) rows (fun _ => false)=0:=by
 apply nEQ;intro i
 rw [z8];cases rows[i]? <;> simp
lemma q177 {n:Nat} (rows:List Nat):encL (n:=n) rows (fun _ => true)=2 ^ rows.length - 1:=by
 apply nEQ;intro i
 rw [z8,nTB]
 by_cases hi:i < rows.length
 . rw [AM hi];simp [hi]
 . rw [AN (by omega)];simp [hi]
lemma q160 {n:Nat} (rows:List Nat) (f:BFn n) :
   encL rows (invF f)=BY (encL rows f) (2 ^ rows.length - 1):=by
 apply nEQ;intro i
 rw [nXO,nTX,z8,z8,nTB]
 by_cases hi:i < rows.length
 . rw [AM hi];simp [hi,invF]
 . rw [AN (by omega)];simp [hi]
lemma q143 {n:Nat} (rows:List Nat) (f g:BFn n) :
  encL rows (meetF f g)=BE (encL rows f) (encL rows g):=by
 apply nEQ;intro i
 rw [nLA,nTA,z8,z8,z8]
 cases rows[i]? <;> simp [meetF]
lemma q144 {n:Nat} (rows:List Nat) (f g:BFn n) :
  encL rows (joinF f g)=BF (encL rows f) (encL rows g):=by
 apply nEQ;intro i
 rw [nLO,nTO,z8,z8,z8]
 cases rows[i]? <;> simp [joinF]
lemma vr {n:Nat} (f:BFn n) (r:Nat) :
   (encTT n f).testBit r=if r < 2 ^ n then f (q1 n r) else false:=by
 unfold encTT;rw [z8]
 by_cases hr:r < 2 ^ n
 . rw [AM (by simp [hr])];simp [hr]
 . rw [AN (by simp;omega)];simp [hr]
lemma yc {n:Nat}:As (encTT n):=by
 intro f g h
 funext x
 have h1:=congrArg (fun m => m.testBit (q146 x)) h
 rw [vr,vr] at h1
 simp only [q178 x,↓reduceIte,q57] at h1
 exact h1
lemma q116 {n:Nat} (pre:List Nat) (f:BFn n) :
   BM (encL (pre++Bl (2 ^ n)) f) pre.length=encTT n f:=by
 apply nEQ;intro i
 change ((encL (pre++Bl (2 ^ n)) f) >>> pre.length).testBit i=(encTT n f).testBit i
 rw [Nat.shiftRight_eq_div_pow,BQ,z8,vr]
 rw [AK (by omega),Nat.add_sub_cancel]
 by_cases hi:i < 2 ^ n
 . rw [AM (by simp [hi])];simp [hi]
 . rw [AN (by simp;omega)];simp [hi]
lemma q89 {n:Nat} (pre:List Nat) :
  As (encL (n:=n) (pre++Bl (2 ^ n))):=by
 intro f g h
 apply yc
 rw [← q116 pre f,← q116 pre g,h]
def yh {n:Nat} (i j:Fin n) (x:Fin n->Bool):Fin n->Bool :=
 fun k => x (if k=i then j else if k=j then i else k)
lemma q104 {n:Nat} (i j:Fin n) (x:Fin n->Bool) :
   yh i j (yh i j x)=x:=by
 funext k;unfold yh
 by_cases h1:k=i
 . rw [h1];by_cases h2:j=i <;> simp [h2]
 . by_cases h2:k=j
   . rw [h2];simp [Ne.symm h1]
   . simp [h1,h2]
def yu (i j r:Nat):Nat :=
 let bi:=r.testBit i
 let bj:=r.testBit j
 if bi==bj then r else BY r (BF (1 <<< i) (1 <<< j))
lemma q162 {n i j r:Nat} (hi:i < n) (hj:j < n) (hr:r < 2 ^ n) :
   yu i j r < 2 ^ n:=by
 unfold yu;dsimp only
 split
 . exact hr
 . apply BG
   intro k hk
   rw [nXO,nTX,nLO,nTO,
    BV,BV]
   have hr0:r.testBit k=false:=BS (lt_of_lt_of_le hr (BK (by omega) hk))
   simp [hr0,qp (by omega:k - i≠0),qp (by omega:k - j≠0)]
lemma z9 {n i j r:Nat} (hi:i < n) (hj:j < n) :
   q1 n (yu i j r)=yh ⟨i,hi⟩ ⟨j,hj⟩ (q1 n r):=by
 funext k
 simp only [q1,yh,yu]
 by_cases heq:r.testBit i=r.testBit j
 . simp only [heq,beq_self_eq_true,↓reduceIte]
   by_cases hki:k=⟨i,hi⟩
   . rw [hki];simp [heq]
   . by_cases hkj:k=⟨j,hj⟩
     . rw [hkj];split <;> simp [heq]
     . simp [hki,hkj]
 . have hbeq:(r.testBit i==r.testBit j)=false:=beq_false_of_ne heq
   simp only [hbeq,bFT,↓reduceIte,nXO,nTX,nLO,
     nTO,BV]
   by_cases hki:k=⟨i,hi⟩
   . subst hki
     simp only [↓reduceIte,Nat.le_refl,decide_true,Nat.sub_self,BU]
     cases h1:r.testBit i <;> cases h2:r.testBit j <;> simp_all
   . by_cases hkj:k=⟨j,hj⟩
     . subst hkj
       simp only [hki,↓reduceIte,Nat.le_refl,decide_true,Nat.sub_self,BU]
       cases h1:r.testBit i <;> cases h2:r.testBit j <;> simp_all
     . have h1:k.val≠i:=fun e => hki (Fin.ext e)
       have h2:k.val≠j:=fun e => hkj (Fin.ext e)
       have hb:∀ m,k.val≠m->(decide (m<=k.val)&&(1:Nat).testBit (k.val - m))=false:=by
        intro m hne
        cases hle:decide (m<=k.val)
        . simp
        . have hle':m<=k.val:=of_decide_eq_true hle
          simp [qp (by omega:k.val - m≠0)]
       simp [hki,hkj,hb i h1,hb j h2]
def w9 (n i j:Nat):Nat × Nat × Nat × Nat :=
 let d:=2 ^ j - 2 ^ i
 let N:=2 ^ n
 let m01:=(Bl N).foldr (fun x acc => acc*2+if !(x.testBit i)&&x.testBit j then 1 else 0) 0
 let m10:=(Bl N).foldr (fun x acc => acc*2+if x.testBit i&&!(x.testBit j) then 1 else 0) 0
 let mEq:=(Bl N).foldr (fun x acc => acc*2+if x.testBit i==x.testBit j then 1 else 0) 0
 (d,m01,m10,mEq)
lemma jx (N:Nat) (P:Nat->Bool) (r:Nat) :
   ((Bl N).foldr (fun x acc => acc*2+if P x then 1 else 0) 0).testBit r =
   if r < N then P r else false:=by
 have hgen:∀ (l:List Nat) (r:Nat),
    (l.foldr (fun x acc => acc*2+if P x then 1 else 0) 0).testBit r =
    match l[r]? with | some x => P x | none => false:=by
   intro l
   induction l with
   | nil => intro r;simp
   | cons a t ih =>
    intro r;simp only [lFC]
    cases r with
    | zero => cases h:P a <;> simp [h,Nat.testBit_zero]
    | succ k =>
     rw [BW]
     have hd:((t.foldr (fun x acc => acc*2+if P x then 1 else 0) 0)*2+if P a then 1 else 0) / 2
       = t.foldr (fun x acc => acc*2+if P x then 1 else 0) 0:=by
      cases P a <;> simp only [↓reduceIte,bFT] <;> omega
     rw [hd];exact ih k
 rw [hgen]
 by_cases hr:r < N
 . rw [AM (by simp [hr])];simp [hr]
 . rw [AN (by simp;omega)];simp [hr]
lemma j3 {n i j:Nat} (hij:i < j) (hjn:j < n) (g:BFn n) :
   q76 (w9 n i j) (encTT n g) =
     encTT n (fun x => g (yh ⟨i,by omega⟩ ⟨j,hjn⟩ x)):=by
 have hi:i < n:=by omega
 have hpow : 2 ^ i < 2 ^ j:=Nat.pow_lt_pow_right (by omega) hij
 have hsub_bit:∀ x m,x.testBit m=true->x - 2 ^ m+2 ^ m=x/\(x - 2 ^ m).testBit m=false:=by
   intro x m hm
   have hle : 2 ^ m<=x:=zg hm
   refine ⟨BP hle,?_⟩
   rw [BR]
   have hd:(x - 2 ^ m) / 2 ^ m=x / 2 ^ m - 1:=by
     have h1:x=(x - 2 ^ m)+2 ^ m:=(BP hle).symm
     have h2:((x - 2 ^ m)+2 ^ m) / 2 ^ m=(x - 2 ^ m) / 2 ^ m+1 :=
       Br (x - 2 ^ m) (n2P m)
     rw [← h1] at h2;rw [h2];simp
   have hm1:=z7 hm
   rw [hd];simp;generalize x / 2 ^ m=q at hm1 ⊢;omega
 have hsw_val:∀ (a b:Nat),a < b->b < n->∀ x < 2 ^ n,
     (x.testBit a=false->x.testBit b=true->x - (2 ^ b - 2 ^ a)=yu a b x) /\
     (x.testBit a=true->x.testBit b=false->x+(2 ^ b - 2 ^ a)=yu a b x):=by
   intro a b hab hbn x _
   have hpa : 2 ^ a < 2 ^ b:=Nat.pow_lt_pow_right (by omega) hab
   have hsh:∀ (m k:Nat),(decide (m<=k)&&(1:Nat).testBit (k - m))=decide (m=k):=by
     intro m k
     by_cases hmk:m=k
     . subst hmk;simp
     . cases hle:decide (m<=k)
       . simp [hmk]
       . have hle':m<=k:=of_decide_eq_true hle
         simp [hmk,qp (by omega:k - m≠0)]
   constructor
   . intro ha0 hb1
     have ⟨hsub_eq,hsub0⟩:=hsub_bit x b hb1
     have hsub_a0:(x - 2 ^ b).testBit a=false:=by
       have h2:=qs hsub0
       rw [hsub_eq] at h2
       have htb:=congrArg (fun z => z.testBit a) h2
       rw [nTX,BX,ha0] at htb
       have hba:b≠a:=by omega
       simp [hba] at htb;exact htb
     have h2:x - (2 ^ b - 2 ^ a)=(x - 2 ^ b)+2 ^ a:=by
       conv_lhs => rw [← hsub_eq]
       rw [Nat.add_sub_assoc (Nat.sub_le _ _),Nat.sub_sub_self (le_of_lt hpa)]
     rw [h2]
     apply nEQ;intro k
     have h1:x=(x - 2 ^ b)^^^2 ^ b:=by rw [← qs hsub0,hsub_eq]
     have h3:(x - 2 ^ b)+2 ^ a=(x - 2 ^ b)^^^2 ^ a:=qs hsub_a0
     unfold yu;dsimp only
     simp only [ha0,hb1]
     change ((x - 2 ^ b)+2 ^ a).testBit k=(BY x (BF (1 <<< a) (1 <<< b))).testBit k
     rw [h3]
     conv_rhs => rw [h1]
     rw [nXO,nLO,nTX,nTX,nTX,
         nTO,BV,BV,BX,
         BX,hsh a k,hsh b k]
     by_cases hka:a=k <;> by_cases hkb:b=k <;> try omega
     . subst hka;simp [show b≠a by omega]
     . subst hkb;simp [show a≠b by omega]
     . simp [hka,hkb]
   . intro ha1 hb0
     have ⟨hsub_eq,hsub0⟩:=hsub_bit x a ha1
     have hsub_b0:(x - 2 ^ a).testBit b=false:=by
       have h2:=qs hsub0
       rw [hsub_eq] at h2
       have htb:=congrArg (fun z => z.testBit b) h2
       rw [nTX,BX,hb0] at htb
       have hab':a≠b:=by omega
       simp [hab'] at htb;exact htb
     have h2:x+(2 ^ b - 2 ^ a)=(x - 2 ^ a)+2 ^ b:=by
       conv_lhs => rw [← hsub_eq]
       rw [nAA,Bt (le_of_lt hpa)]
     rw [h2]
     apply nEQ;intro k
     have h1:x=(x - 2 ^ a)^^^2 ^ a:=by rw [← qs hsub0,hsub_eq]
     have h3:(x - 2 ^ a)+2 ^ b=(x - 2 ^ a)^^^2 ^ b:=qs hsub_b0
     unfold yu;dsimp only
     simp only [ha1,hb0]
     change ((x - 2 ^ a)+2 ^ b).testBit k=(BY x (BF (1 <<< a) (1 <<< b))).testBit k
     rw [h3]
     conv_rhs => rw [h1]
     rw [nXO,nLO,nTX,nTX,nTX,
         nTO,BV,BV,BX,
         BX,hsh a k,hsh b k]
     by_cases hka:a=k <;> by_cases hkb:b=k <;> try omega
     . subst hka;simp [show b≠a by omega]
     . subst hkb;simp [show a≠b by omega]
     . simp [hka,hkb]
 have hodd_ji:(2 ^ (j - i) - 1) % 2=1:=by
   have hge : 1<=j - i:=by omega
   have hev : 2 ^ (j - i) % 2=0:=by
     obtain ⟨m,hm⟩:=BB hge
     rw [hm,BL];omega
   have hpos : 2<=2 ^ (j - i):=by
     have:=BK (by omega : 0 < 2) hge;simpa using this
   omega
 have hflip_add_i:∀ r,(r+(2 ^ j - 2 ^ i)).testBit i=!(r.testBit i):=by
   intro r
   have hdv : 2 ^ j - 2 ^ i=2 ^ i*(2 ^ (j - i) - 1):=by
     rw [Nat.mul_sub,Nat.mul_one,← BJ,Bt (le_of_lt hij)]
   have h1:(r+(2 ^ j - 2 ^ i)) / 2 ^ i=r / 2 ^ i+(2 ^ (j - i) - 1):=by
     rw [hdv,BI,Bs _ _ (n2P i)]
   rw [BR,BR,h1]
   generalize r / 2 ^ i=q;generalize 2 ^ (j - i) - 1=c at hodd_ji ⊢
   cases hq:decide (q % 2=1)
   . have:q % 2=0:=by have:=of_decide_eq_false hq;omega
     simp;omega
   . have:q % 2=1:=of_decide_eq_true hq
     simp;omega
 have hflip_sub_i:∀ r,2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=!(r.testBit i):=by
   intro r hle
   have hdv : 2 ^ j - 2 ^ i=2 ^ i*(2 ^ (j - i) - 1):=by
     rw [Nat.mul_sub,Nat.mul_one,← BJ,Bt (le_of_lt hij)]
   have h1:(r - (2 ^ j - 2 ^ i)) / 2 ^ i=r / 2 ^ i - (2 ^ (j - i) - 1):=by
     have h2:r=(r - (2 ^ j - 2 ^ i))+(2 ^ j - 2 ^ i):=(BP hle).symm
     have h3:((r - (2 ^ j - 2 ^ i))+2 ^ i*(2 ^ (j - i) - 1)) / 2 ^ i
         = (r - (2 ^ j - 2 ^ i)) / 2 ^ i+(2 ^ (j - i) - 1):=by
       rw [BI (2 ^ i),Bs _ _ (n2P i)]
     rw [← hdv,← h2] at h3;rw [h3,Nat.add_sub_cancel]
   have hle_div : 2 ^ (j - i) - 1<=r / 2 ^ i:=by
     rw [hdv] at hle
     exact (Nat.le_div_iff_mul_le (n2P i)).2 (by rw [BI];exact hle)
   rw [BR,BR,h1]
   generalize r / 2 ^ i=q at hle_div ⊢;generalize 2 ^ (j - i) - 1=c at hodd_ji hle_div ⊢
   cases hq:decide (q % 2=1)
   . have:q % 2=0:=by have:=of_decide_eq_false hq;omega
     simp;omega
   . have:q % 2=1:=of_decide_eq_true hq
     simp;omega
 have hshl_tb:∀ (x d k:Nat),(Nat.shiftLeft x d).testBit k=(decide (d<=k)&&x.testBit (k - d)):=by
   intro x d k
   change (x <<< d).testBit k=_
   rw [BV]
 apply nEQ
 intro r
 unfold q76 w9
 simp only [nLO,nLA,Nat.shiftRight_eq,Nat.shiftRight_eq_div_pow,
   nTO,nTA,BQ,hshl_tb,
   jx,vr]
 by_cases hr:r < 2 ^ n
 . simp only [hr,↓reduceIte]
   have hsw:=hsw_val i j hij hjn r hr
   cases hri:r.testBit i <;> cases hrj:r.testBit j
   ·
     have h00_eq:yh ⟨i,hi⟩ ⟨j,hjn⟩ (q1 n r)=q1 n r:=by
       rw [← z9 hi hjn];unfold yu;simp [hri,hrj]
     rw [h00_eq]
     have hmid:(r+(2 ^ j - 2 ^ i)).testBit i=true:=by rw [hflip_add_i,hri];rfl
     have hsub_i : 2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=true:=by
       intro hle;rw [hflip_sub_i r hle,hri];rfl
     have hsub_j : 2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit j=true:=by
       intro hle
       have h1:(r - (2 ^ j - 2 ^ i))+2 ^ j=r+2 ^ i:=by omega
       have hle_div : 1<=r / 2 ^ j:=by
         have hne0:r / 2 ^ j≠0:=by
           intro hz
           have hlt:r < 2 ^ j:=(Nat.div_eq_zero_iff.1 hz).resolve_left (Nat.ne_of_gt (n2P j))
           have hlt2:r - (2 ^ j - 2 ^ i) < 2 ^ i:=by omega
           have hbi:(r - (2 ^ j - 2 ^ i)).testBit i=false:=BS hlt2
           have:=hsub_i hle;rw [hbi] at this;cases this
         generalize r / 2 ^ j=q at hne0 ⊢;omega
       have hsub_div:(r - (2 ^ j - 2 ^ i)) / 2 ^ j=r / 2 ^ j - 1:=by
         have h2:(r+2 ^ i) / 2 ^ j=r / 2 ^ j:=by
           have hrem:r % 2 ^ j+2 ^ i < 2 ^ j:=by
            have hm0:(r % 2 ^ j).testBit i=false:=by rw [BT];simp [hij,hri]
            have hlt1:r % 2 ^ j < 2 ^ j:=BH r (n2P j)
            apply BG;intro k hk
            rw [vk hm0]
            have hne:k≠i:=by omega
            simp only [hne,↓reduceIte]
            exact BS (lt_of_lt_of_le hlt1 (BK (by omega) hk))
           have hdiv:r=2 ^ j*(r / 2 ^ j)+r % 2 ^ j:=(By r (2 ^ j)).symm
           conv_lhs => rw [hdiv,nAA]
           rw [Nat.mul_add_div (n2P j),BA hrem,nAZ]
         have h3:((r - (2 ^ j - 2 ^ i))+2 ^ j) / 2 ^ j=(r - (2 ^ j - 2 ^ i)) / 2 ^ j+1 :=
           Br _ (n2P j)
         rw [h1,h2] at h3;omega
       have hrj0:=z5 hrj
       rw [BR,hsub_div];simp
       generalize r / 2 ^ j=q at hle_div hrj0 ⊢;omega
     have hterm1:((if r+(2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r+(2 ^ j - 2 ^ i))) else false) &&
         (if r+(2 ^ j - 2 ^ i) < 2 ^ n then !((r+(2 ^ j - 2 ^ i)).testBit i)&&(r+(2 ^ j - 2 ^ i)).testBit j else false))=false:=by
       split <;> simp [hmid]
     have hterm2:(decide (2 ^ j - 2 ^ i<=r) &&
         ((if r - (2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r - (2 ^ j - 2 ^ i))) else false) &&
          (if r - (2 ^ j - 2 ^ i) < 2 ^ n then (r - (2 ^ j - 2 ^ i)).testBit i&&!((r - (2 ^ j - 2 ^ i)).testBit j) else false)))=false:=by
       by_cases hle : 2 ^ j - 2 ^ i<=r
       . simp [hle,show r - (2 ^ j - 2 ^ i) < 2 ^ n by omega,hsub_j hle]
       . simp [hle]
     rw [hterm1,hterm2];simp
   ·
     have hle_j : 2 ^ j<=r:=zg hrj
     have hle : 2 ^ j - 2 ^ i<=r:=le_trans (Nat.sub_le _ _) hle_j
     have hsw_eq:r - (2 ^ j - 2 ^ i)=yu i j r:=hsw.1 hri hrj
     have hsw_lt:r - (2 ^ j - 2 ^ i) < 2 ^ n:=by omega
     have hsw_i:(r - (2 ^ j - 2 ^ i)).testBit i=true:=by
       rw [hsw_eq];have:=congrFun (z9 hi hjn (r:=r)) ⟨i,hi⟩
       simpa [q1,yh,hrj] using this
     have hsw_j:(r - (2 ^ j - 2 ^ i)).testBit j=false:=by
       rw [hsw_eq];have:=congrFun (z9 hi hjn (r:=r)) ⟨j,hjn⟩
       simpa [q1,yh,show (⟨j,hjn⟩:Fin n)≠⟨i,hi⟩ by intro e;have:=congrArg Am e;simp at this;omega,hri] using this
     have hmid_i:(r+(2 ^ j - 2 ^ i)).testBit i=true:=by rw [hflip_add_i,hri];rfl
     have hterm1:((if r+(2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r+(2 ^ j - 2 ^ i))) else false) &&
         (if r+(2 ^ j - 2 ^ i) < 2 ^ n then !((r+(2 ^ j - 2 ^ i)).testBit i)&&(r+(2 ^ j - 2 ^ i)).testBit j else false))=false:=by
       split <;> simp [hmid_i]
     rw [hterm1]
     simp [hle,hsw_lt,hsw_i,hsw_j]
     rw [hsw_eq,z9 hi hjn]
   ·
     have hsw_eq:r+(2 ^ j - 2 ^ i)=yu i j r:=hsw.2 hri hrj
     have hsw_lt:r+(2 ^ j - 2 ^ i) < 2 ^ n:=by rw [hsw_eq];exact q162 hi hjn hr
     have hsw_i:(r+(2 ^ j - 2 ^ i)).testBit i=false:=by
       rw [hsw_eq];have:=congrFun (z9 hi hjn (r:=r)) ⟨i,hi⟩
       simpa [q1,yh,hrj] using this
     have hsw_j:(r+(2 ^ j - 2 ^ i)).testBit j=true:=by
       rw [hsw_eq];have:=congrFun (z9 hi hjn (r:=r)) ⟨j,hjn⟩
       simpa [q1,yh,show (⟨j,hjn⟩:Fin n)≠⟨i,hi⟩ by intro e;have:=congrArg Am e;simp at this;omega,hri] using this
     have hsub_i : 2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=false:=by
       intro hle;rw [hflip_sub_i r hle,hri];rfl
     have hterm2:(decide (2 ^ j - 2 ^ i<=r) &&
         ((if r - (2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r - (2 ^ j - 2 ^ i))) else false) &&
          (if r - (2 ^ j - 2 ^ i) < 2 ^ n then (r - (2 ^ j - 2 ^ i)).testBit i&&!((r - (2 ^ j - 2 ^ i)).testBit j) else false)))=false:=by
       by_cases hle : 2 ^ j - 2 ^ i<=r
       . simp [hle,show r - (2 ^ j - 2 ^ i) < 2 ^ n by omega,hsub_i hle]
       . simp [hle]
     rw [hterm2]
     simp [hsw_lt,hsw_i,hsw_j]
     rw [hsw_eq,z9 hi hjn]
   ·
     have h11_eq:yh ⟨i,hi⟩ ⟨j,hjn⟩ (q1 n r)=q1 n r:=by
       rw [← z9 hi hjn];unfold yu;simp [hri,hrj]
     rw [h11_eq]
     have hmid_j:(r+(2 ^ j - 2 ^ i)).testBit j=false:=by
       have hle_i : 2 ^ i<=r:=zg hri
       have hsub_rem:(r - 2 ^ i) / 2 ^ j=r / 2 ^ j:=by
         have hm1:(r % 2 ^ j).testBit i=true:=by rw [BT];simp [hij,hri]
         have hmod_i : 2 ^ i<=r % 2 ^ j:=zg hm1
         have hdiv:r=2 ^ j*(r / 2 ^ j)+r % 2 ^ j:=(By r (2 ^ j)).symm
         have hsub:r - 2 ^ i=2 ^ j*(r / 2 ^ j)+(r % 2 ^ j - 2 ^ i):=by omega
         have hlt:r % 2 ^ j - 2 ^ i < 2 ^ j:=lt_of_le_of_lt (Nat.sub_le _ _) (BH r (n2P j))
         rw [hsub,Nat.mul_add_div (n2P j),BA hlt,nAZ]
       have h1:r+(2 ^ j - 2 ^ i)=(r - 2 ^ i)+2 ^ j:=by omega
       rw [BR,h1,Br _ (n2P j),hsub_rem]
       have hr1:=z7 hrj
       simp;omega
     have hsub_i : 2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=false:=by
       intro hle;rw [hflip_sub_i r hle,hri];rfl
     have hterm1:((if r+(2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r+(2 ^ j - 2 ^ i))) else false) &&
         (if r+(2 ^ j - 2 ^ i) < 2 ^ n then !((r+(2 ^ j - 2 ^ i)).testBit i)&&(r+(2 ^ j - 2 ^ i)).testBit j else false))=false:=by
       split <;> simp [hmid_j]
     have hterm2:(decide (2 ^ j - 2 ^ i<=r) &&
         ((if r - (2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r - (2 ^ j - 2 ^ i))) else false) &&
          (if r - (2 ^ j - 2 ^ i) < 2 ^ n then (r - (2 ^ j - 2 ^ i)).testBit i&&!((r - (2 ^ j - 2 ^ i)).testBit j) else false)))=false:=by
       by_cases hle : 2 ^ j - 2 ^ i<=r
       . simp [hle,show r - (2 ^ j - 2 ^ i) < 2 ^ n by omega,hsub_i hle]
       . simp [hle]
     rw [hterm1,hterm2];simp
 ·
   have hge1 : ¬ (r+(2 ^ j - 2 ^ i) < 2 ^ n):=by omega
   simp only [hr,hge1,↓reduceIte,Bool.and_false,Bool.false_or]
   by_cases hle : 2 ^ j - 2 ^ i<=r
   . by_cases hlt2:r - (2 ^ j - 2 ^ i) < 2 ^ n
     . have hsub_j:(r - (2 ^ j - 2 ^ i)).testBit j=true:=by
         have hge_q : 2 ^ (n - j) - 1<=(r - (2 ^ j - 2 ^ i)) / 2 ^ j:=by
           have h1 : 2 ^ j*(2 ^ (n - j) - 1)=2 ^ n - 2 ^ j:=by
            rw [Nat.mul_sub,Nat.mul_one,← BJ,Bt (le_of_lt hjn)]
           have h2 : 2 ^ n - 2 ^ j<=r - (2 ^ j - 2 ^ i) :=
            le_trans (Nat.sub_le_sub_left (Nat.sub_le _ _) _) (Nat.sub_le_sub_right (by omega : 2 ^ n<=r) _)
           exact (Nat.le_div_iff_mul_le (n2P j)).2 (by rw [BI,h1];exact h2)
         have hlt_q:(r - (2 ^ j - 2 ^ i)) / 2 ^ j < 2 ^ (n - j):=by
           have h1 : 2 ^ n=2 ^ j*2 ^ (n - j):=by
            rw [← BJ,Bt (le_of_lt hjn)]
           exact (Nat.div_lt_iff_lt_mul (n2P j)).2 (by rw [BI,← h1];exact hlt2)
         have heq_q:(r - (2 ^ j - 2 ^ i)) / 2 ^ j=2 ^ (n - j) - 1:=by omega
         rw [BR,heq_q]
         have hge1' : 1<=n - j:=by omega
         have hev : 2 ^ (n - j) % 2=0:=by
           obtain ⟨m,hm⟩:=BB hge1'
           rw [hm,BL];omega
         have hpos : 2<=2 ^ (n - j):=by
           have:=BK (by omega : 0 < 2) hge1';simpa using this
         simp;omega
       simp [hle,hlt2,hsub_j]
     . simp [hle,hlt2]
   . simp [hle]
def q163 (n:Nat) (ps:List (Nat × Nat)):List (Nat × Nat × Nat × Nat) :=
 ps.map fun p => w9 n p.1 p.2
def kq (n:Nat) (ps:List (Nat × Nat)):Bool :=
 ps.all fun p => decide (p.1 < p.2)&&decide (p.2 < n)
def zc {n:Nat}:List (Nat × Nat)->(Fin n->Bool)->(Fin n->Bool)
 | [],x => x
 | (i,j)::rest,x =>
  if h:i < n/\j < n then yh ⟨i,h.1⟩ ⟨j,h.2⟩ (zc rest x)
  else zc rest x
lemma wv {n:Nat} (ps:List (Nat × Nat)) (x:Fin n->Bool) :
  zc ps.reverse (zc ps x)=x:=by
 have hcomp:∀ (a b:List (Nat × Nat)) (y:Fin n->Bool),
    zc (a++b) y=zc a (zc b y):=by
  intro a;induction a with
  | nil => intro b y;rfl
  | cons p t ih =>
    intro b y;rcases p with ⟨i,j⟩
    simp only [lCA,zc];split <;> rw [ih]
 induction ps generalizing x with
 | nil => rfl
 | cons p t ih =>
  rcases p with ⟨i,j⟩
  simp only [lRC,hcomp,zc]
  split
  . rename_i h
    rw [q104,ih]
  . exact ih x
lemma jm {n:Nat} (ps:List (Nat × Nat)) (hv:kq n ps=true) (g:BFn n) :
  ym (q163 n ps) (encTT n g)=encTT n (fun x => g (zc ps x)):=by
 induction ps generalizing g with
 | nil => rfl
 | cons p rest ih =>
  rcases p with ⟨i,j⟩
  simp only [kq,List.all_cons,bAT,decide_eq_true_eq] at hv
  obtain ⟨⟨hij,hjn⟩,hrest⟩:=hv
  change ym (w9 n i j::q163 n rest) (encTT n g)=_
  simp only [ym]
  rw [j3 hij hjn g,ih hrest]
  congr 1;funext x
  have hlt:i < n/\j < n:=by omega
  simp only [zc]
  split
  . rfl
  . contradiction
def vh {n:Nat} (f:BFn n) (sws:List (Nat × Nat × Nat × Nat)):Prop :=
 ∃ π:(Fin n->Bool)->(Fin n->Bool),
  Ar π/\(∀ x,f (π x)=f x) /\
  ∀ g:BFn n,ym sws (encTT n g)=encTT n (fun x => g (π x))
lemma kw {n:Nat} (f:BFn n) (ps:List (Nat × Nat))
   (hv:kq n ps=true)
   (hfix:ym (q163 n ps) (encTT n f)=encTT n f) :
   vh f (q163 n ps):=by
 refine ⟨zc ps,?_,?_,fun g => jm ps hv g⟩
 . constructor
   . intro x y h
     have:=congrArg (zc ps.reverse) h
     simpa [wv] using this
   . intro y
     refine ⟨zc ps.reverse y,?_⟩
     have:=wv ps.reverse y
     simpa using this
 . intro x
   rw [jm ps hv f] at hfix
   exact congrFun (yc hfix) x
lemma q138 {n:Nat} (f:BFn n):vh f [] :=
 ⟨id,At,fun _ => rfl,fun _ => rfl⟩
lemma wp {n:Nat} {f:BFn n} {s:Nat} {ws:List (BFn n × Nat)}
  (π:(Fin n->Bool)->(Fin n->Bool)) (hbij:Ar π) (hfix:∀ x,f (π x)=f x)
  (h:CA (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f s ws) :
  CA (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f s
   (ws.map fun p => ((fun x => p.1 (π x)),p.2)):=by
 let φ:BFn n->BFn n:=fun g x => g (π x)
 have hφ:As φ:=by
  intro g1 g2 heq;funext y
  obtain ⟨x,rfl⟩:=hbij.2 y
  exact congrFun heq x
 exact @CA.map (BFn n) (BFn n) φ hφ
  invF meetF joinF (fun _ => false) (fun _ => true) f
  invF meetF joinF (fun _ => false) (fun _ => true) f
  rfl rfl (funext hfix) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) s ws h
def z6 (x i:Nat):Nat:=(x / 64 ^ i) % 64
lemma q185 (i:Nat) : 64 ^ i=2 ^ (6*i):=by
 rw [show (64:Nat)=2 ^ 6 by decide,← Nat.pow_mul]
lemma qo (x i k:Nat) :
   (z6 x i).testBit k=if k < 6 then x.testBit (6*i+k) else false:=by
 unfold z6
 rw [q185,show (64:Nat)=2 ^ 6 by decide,BT,BQ]
 by_cases hk:k < 6
 . simp [hk,nAC]
 . simp [hk]
lemma wg {x y:Nat} (h:∀ i,z6 x i=z6 y i):x=y:=by
 apply nEQ;intro k
 have h1:=congrArg (fun z => z.testBit (k % 6)) (h (k / 6))
 have hm:k % 6 < 6:=BH k (by decide)
 rw [qo,qo] at h1
 simp only [hm,↓reduceIte,By] at h1
 exact h1
lemma z1 (x i:Nat):z6 (x / 64) i=z6 x (i+1):=by
 unfold z6
 rw [Bz,BL,BI (64 ^ i) 64]
lemma q24:∀ {x y:Nat},(∀ i,z6 y i<=z6 x i)->y<=x:=by
 intro x y h
 induction hn:x+y using BN generalizing x y with
 | _ n ih =>
  have h0:y % 64<=x % 64:=by simpa [z6] using h 0
  by_cases hq:x / 64+y / 64 < x+y
  . have hdiv:y / 64<=x / 64 :=
     ih (x / 64+y / 64) (by omega) (fun i => by rw [z1,z1];exact h (i+1)) rfl
    omega
  . omega
lemma q25 {x y:Nat} (h:∀ j,z6 x j+z6 y j < 64) (i:Nat) :
  z6 (x+y) i=z6 x i+z6 y i:=by
 induction i generalizing x y with
 | zero =>
  have h0:x % 64+y % 64 < 64:=by simpa [z6] using h 0
  simp only [z6,Nat.pow_zero,Nat.div_one]
  omega
 | succ i ih =>
  have h0:x % 64+y % 64 < 64:=by simpa [z6] using h 0
  have hdiv:(x+y) / 64=x / 64+y / 64:=by omega
  rw [← z1,hdiv,← z1,← z1]
  exact ih (fun j => by rw [z1,z1];exact h (j+1))
lemma q188 {x y:Nat} (h:∀ j,z6 y j<=z6 x j) (i:Nat) :
  z6 (x - y) i=z6 x i - z6 y i:=by
 induction i generalizing x y with
 | zero =>
  have h0:y % 64<=x % 64:=by simpa [z6] using h 0
  have hle:y<=x:=q24 h
  simp only [z6,Nat.pow_zero,Nat.div_one]
  omega
 | succ i ih =>
  have h0:y % 64<=x % 64:=by simpa [z6] using h 0
  have hle:y<=x:=q24 h
  have hdiv:(x - y) / 64=x / 64 - y / 64:=by omega
  rw [← z1,hdiv,← z1,← z1]
  exact ih (fun j => by rw [z1,z1];exact h (j+1))
lemma v9 (x y i:Nat):z6 (BE x y) i=BE (z6 x i) (z6 y i):=by
 apply nEQ;intro k
 rw [nLA,nLA,nTA,qo,qo,qo]
 by_cases hk:k < 6 <;> simp [hk,nTA]
lemma wb (x y i:Nat):z6 (BF x y) i=BF (z6 x i) (z6 y i):=by
 apply nEQ;intro k
 rw [nLO,nLO,nTO,qo,qo,qo]
 by_cases hk:k < 6 <;> simp [hk,nTO]
lemma q110 (x y i:Nat):z6 (BY x y) i=BY (z6 x i) (z6 y i):=by
 apply nEQ;intro k
 rw [nXO,nXO,nTX,qo,qo,qo]
 by_cases hk:k < 6 <;> simp [hk,nTX]
def qe (m val:Nat):Nat :=
 match m with
 | 0 => 0
 | m'+1 => val+64*qe m' val
lemma v0 (m val i:Nat) (hv:val < 64) :
  z6 (qe m val) i=if i < m then val else 0:=by
 induction m generalizing i with
 | zero => simp [qe,z6]
 | succ m ih =>
  cases i with
  | zero => simp only [qe,z6,Nat.pow_zero,Nat.div_one,BZ,↓reduceIte];omega
  | succ k =>
   rw [← z1]
   have hd:qe (m+1) val / 64=qe m val:=by simp only [qe];omega
   rw [hd,ih k]
   by_cases h:k < m <;> simp [h,show k+1 < m+1 ↔ k < m by omega]
def v6 (a b c d e f:Bool):Nat :=
 let nd:=!d;let ne:=!e;let nf:=!f
 (if nd&&b then 1 else 0)+(if nd&&c then 1 else 0) +
 (if a&&ne then 1 else 0)+(if a&&nf then 1 else 0) -
 (if (a&&nd)&&((b||c)&&(ne||nf)) then 1 else 0)
def zq (a b c d e f:Bool):Nat :=
 max (v6 a b c d e f) (v6 (!a) (!b) (!c) (!d) (!e) (!f))
lemma q122:v6 true true true false false false=3:=by decide
lemma yr:∀ a b c d e f:Bool,v6 a b c d e f<=3:=by decide
lemma q52:∀ a b c d e f:Bool,zq a b c d e f<=3:=by decide
lemma k7:∀ a b c d e f:Bool,v6 a b c d e f<=zq a b c d e f:=by decide
lemma jp:∀ a b c d e f:Bool,zq (!a) (!b) (!c) (!d) (!e) (!f)=zq a b c d e f:=by decide
lemma w4:∀ a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bool,
 v6 (a1||a2) (b1||b2) (c1||c2) (d1||d2) (e1||e2) (f1||f2) <=
  v6 a1 b1 c1 d1 e1 f1+v6 a2 b2 c2 d2 e2 f2:=by decide
lemma kl:∀ a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bool,
 v6 (a1&&a2) (b1&&b2) (c1&&c2) (d1&&d2) (e1&&e2) (f1&&f2) <=
  v6 a1 b1 c1 d1 e1 f1+v6 a2 b2 c2 d2 e2 f2:=by decide
lemma q14 (a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bool) :
  zq (a1||a2) (b1||b2) (c1||c2) (d1||d2) (e1||e2) (f1||f2) <=
   zq a1 b1 c1 d1 e1 f1+zq a2 b2 c2 d2 e2 f2:=by
 unfold zq
 have h1:=w4 a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2
 have h2:=kl (!a1) (!b1) (!c1) (!d1) (!e1) (!f1) (!a2) (!b2) (!c2) (!d2) (!e2) (!f2)
 simp only [Bool.not_or]
 omega
lemma je (a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bool) :
  zq (a1&&a2) (b1&&b2) (c1&&c2) (d1&&d2) (e1&&e2) (f1&&f2) <=
   zq a1 b1 c1 d1 e1 f1+zq a2 b2 c2 d2 e2 f2:=by
 unfold zq
 have h1:=kl a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2
 have h2:=w4 (!a1) (!b1) (!c1) (!d1) (!e1) (!f1) (!a2) (!b2) (!c2) (!d2) (!e2) (!f2)
 simp only [Bool.not_and]
 omega
lemma wc (w s m i:Nat) :
   z6 (BE (BM w s) (qe m 1)) i =
    if i < m then (if w.testBit (6*i+s) then 1 else 0) else 0:=by
 rw [v9,v0 m 1 i (by decide)]
 by_cases hi:i < m
 . simp only [hi,↓reduceIte]
   apply nEQ;intro k
   rw [nLA,nTA,qo]
   cases k with
   | zero =>
    simp only [BZ,↓reduceIte,nAZ,BU,bATR]
    change (w >>> s).testBit (6*i)=_
    rw [nTS,nAC s (6*i)]
    cases h:w.testBit (6*i+s) <;> simp [h]
   | succ k' =>
    rw [qp (by omega),Bool.and_false]
    cases w.testBit (6*i+s) <;> simp [qp (by omega:k'+1≠0)]
 . simp [hi,nLA]
lemma yy (m w0 i:Nat) :
   z6 (qi (qe m 1) w0) i =
     if i < m then
      v6 (w0.testBit (6*i)) (w0.testBit (6*i+1)) (w0.testBit (6*i+2))
        (w0.testBit (6*i+3)) (w0.testBit (6*i+4)) (w0.testBit (6*i+5))
     else 0:=by
 unfold qi
 simp only [v5]
 have hbit:∀ s j,z6 (BE (BM w0 s) (qe m 1)) j =
     if j < m then (if w0.testBit (6*j+s) then 1 else 0) else 0:=fun s j => wc w0 s m j
 have hbit0:∀ j,z6 (BE w0 (qe m 1)) j =
     if j < m then (if w0.testBit (6*j) then 1 else 0) else 0:=fun j => by
   have:=hbit 0 j;simpa using this
 have hxor:∀ s j,z6 (BY (qe m 1) (BE (BM w0 s) (qe m 1))) j =
     if j < m then (if !(w0.testBit (6*j+s)) then 1 else 0) else 0:=by
   intro s j
   rw [q110,v0 m 1 j (by decide),hbit s j]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte];cases w0.testBit (6*j+s) <;> decide
   . simp [hj]
 set a:=BE w0 (qe m 1)
 set b:=BE (BM w0 1) (qe m 1)
 set c:=BE (BM w0 2) (qe m 1)
 set nd:=BY (qe m 1) (BE (BM w0 3) (qe m 1))
 set ne:=BY (qe m 1) (BE (BM w0 4) (qe m 1))
 set nf:=BY (qe m 1) (BE (BM w0 5) (qe m 1))
 have h_and_b:∀ bx by_:Bool,
     BE (if bx then 1 else 0) (if by_ then 1 else 0)=if bx&&by_ then 1 else 0:=by
   intro bx by_;cases bx <;> cases by_ <;> decide
 have h_or_b:∀ bx by_:Bool,
     BF (if bx then 1 else 0) (if by_ then 1 else 0)=if bx||by_ then 1 else 0:=by
   intro bx by_;cases bx <;> cases by_ <;> decide
 have hL:∀ j,z6 (BE nd b) j=if j < m then (if !(w0.testBit (6*j+3))&&w0.testBit (6*j+1) then 1 else 0) else 0:=by
   intro j;rw [v9,hxor 3 j,hbit 1 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact h_and_b _ _
   . simp [hj]
 have hL2:∀ j,z6 (BE nd c) j=if j < m then (if !(w0.testBit (6*j+3))&&w0.testBit (6*j+2) then 1 else 0) else 0:=by
   intro j;rw [v9,hxor 3 j,hbit 2 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact h_and_b _ _
   . simp [hj]
 have hL3:∀ j,z6 (BE a ne) j=if j < m then (if w0.testBit (6*j)&&!(w0.testBit (6*j+4)) then 1 else 0) else 0:=by
   intro j;rw [v9,hbit0 j,hxor 4 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact h_and_b _ _
   . simp [hj]
 have hL4:∀ j,z6 (BE a nf) j=if j < m then (if w0.testBit (6*j)&&!(w0.testBit (6*j+5)) then 1 else 0) else 0:=by
   intro j;rw [v9,hbit0 j,hxor 5 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact h_and_b _ _
   . simp [hj]
 have hSub:∀ j,z6 (BE (BE a nd) (BE (BF b c) (BF ne nf))) j =
     if j < m then (if (w0.testBit (6*j)&&!(w0.testBit (6*j+3))) &&
      ((w0.testBit (6*j+1)||w0.testBit (6*j+2)) &&
       (!(w0.testBit (6*j+4))||!(w0.testBit (6*j+5)))) then 1 else 0) else 0:=by
   intro j
   rw [v9 (BE a nd),v9 a nd,v9 (BF b c),wb b c,wb ne nf,
      hbit0 j,hxor 3 j,hbit 1 j,hbit 2 j,hxor 4 j,hxor 5 j]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte,h_and_b,h_or_b]
   . simp [hj]
 have hSum1:∀ j,z6 (Bq (BE nd b) (BE nd c)) j =
     z6 (BE nd b) j+z6 (BE nd c) j:=fun j =>
   q25 (fun l => by rw [hL l,hL2 l];by_cases hl:l < m <;> simp [hl] <;> split <;> split <;> omega) j
 have hSum2:∀ j,z6 (Bq (BE a ne) (BE a nf)) j =
     z6 (BE a ne) j+z6 (BE a nf) j:=fun j =>
   q25 (fun l => by rw [hL3 l,hL4 l];by_cases hl:l < m <;> simp [hl] <;> split <;> split <;> omega) j
 have hSumAll:∀ j,z6 (Bq (Bq (BE nd b) (BE nd c)) (Bq (BE a ne) (BE a nf))) j =
     z6 (BE nd b) j+z6 (BE nd c) j+(z6 (BE a ne) j+z6 (BE a nf) j):=by
   intro j
   have hlt:∀ l,z6 (Bq (BE nd b) (BE nd c)) l+z6 (Bq (BE a ne) (BE a nf)) l < 64:=by
     intro l;rw [hSum1 l,hSum2 l,hL l,hL2 l,hL3 l,hL4 l]
     by_cases hl:l < m <;> simp [hl] <;> split <;> split <;> split <;> split <;> omega
   change z6 (_+_) j=_
   rw [q25 hlt j,hSum1 j,hSum2 j]
 have hSubLe:∀ j,z6 (BE (BE a nd) (BE (BF b c) (BF ne nf))) j <=
     z6 (Bq (Bq (BE nd b) (BE nd c)) (Bq (BE a ne) (BE a nf))) j:=by
   intro j;rw [hSumAll j,hSub j,hL j,hL2 j,hL3 j,hL4 j]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte]
     cases w0.testBit (6*j) <;> cases w0.testBit (6*j+1) <;> cases w0.testBit (6*j+2) <;>
      cases w0.testBit (6*j+3) <;> cases w0.testBit (6*j+4) <;> cases w0.testBit (6*j+5) <;> decide
   . simp [hj]
 change z6 (_ - _) i=_
 rw [q188 hSubLe i,hSumAll i,hSub i,hL i,hL2 i,hL3 i,hL4 i]
 by_cases hi:i < m
 . simp only [hi,↓reduceIte,v6]
   omega
 . simp [hi]
lemma q51:∀ v1 v2:Nat,v1<=3->v2<=3 ->
  let u:=BF v1 v2
  let hi:=BE u 2
  BF hi (BF (BF (BE v1 (BM v1 1)) (BE v2 (BM v2 1)))
   (BE (BE u 1) (BY 1 (BM hi 1))))=max v1 v2:=by
 intro v1 v2 h1 h2
 interval_cases v1 <;> interval_cases v2 <;> decide
lemma ya {v:Nat} (hv:∀ j,z6 v j<=3) (i:Nat) :
   z6 (BE v (BM v 1)) i=BE (z6 v i) (BM (z6 v i) 1):=by
 apply nEQ;intro k
 rw [nLA,nLA,nTA,qo,qo]
 by_cases hk:k < 6
 . simp only [hk,↓reduceIte,nTA]
   change (v.testBit (6*i+k)&&(v >>> 1).testBit (6*i+k)) =
     (v.testBit (6*i+k)&&((z6 v i) >>> 1).testBit k)
   rw [nTS,nTS,qo]
   by_cases hk5:k < 5
   . have hk1 : 1+k < 6:=by omega
     simp only [hk1,↓reduceIte]
     have : 1+(6*i+k)=6*i+(1+k):=by omega
     rw [this]
   . have hk_eq:k=5:=by omega
     subst hk_eq
     have hvi:z6 v i < 4:=by have:=hv i;omega
     have htb5:(z6 v i).testBit 5=false:=BS (lt_of_lt_of_le hvi (by decide))
     rw [qo] at htb5
     simp only [show 5 < 6 by decide,↓reduceIte] at htb5
     simp [htb5]
 . simp [hk]
lemma jv {hi:Nat} (hhi:∀ j,z6 hi j=0\/z6 hi j=2) (i:Nat) :
   z6 (BE (BM hi 1) (qe m 1)) i =
    if i < m then BM (z6 hi i) 1 else 0:=by
 rw [v9,v0 m 1 i (by decide)]
 by_cases hm:i < m
 . simp only [hm,↓reduceIte]
   apply nEQ;intro k
   rw [nLA,nTA,qo]
   cases k with
   | zero =>
    simp only [BZ,↓reduceIte,nAZ,BU,bATR]
    change (hi >>> 1).testBit (6*i)=((z6 hi i) >>> 1).testBit 0
    rw [nTS,nTS,qo]
    simp [nAC]
   | succ k' =>
    rw [qp (by omega),Bool.and_false]
    rcases hhi i with h0 | h2
    . rw [h0];simp
    . rw [h2];change false=((2 >>> 1:Nat).testBit (k'+1));simp [qp (by omega:k'+1≠0)]
 . simp [hm,nLA]
lemma kh (sh1 m w i:Nat) :
   z6 (yg sh1 (qe m 1) (qe m 2) w) i =
     if i < m then
       zq (w.testBit (sh1+6*i)) (w.testBit (sh1+6*i+1)) (w.testBit (sh1+6*i+2))
         (w.testBit (sh1+6*i+3)) (w.testBit (sh1+6*i+4)) (w.testBit (sh1+6*i+5))
     else 0:=by
 unfold yg
 simp only [v5]
 set w0:=BM w sh1
 have hw0:∀ k,w0.testBit k=w.testBit (sh1+k):=fun k => by
   change (w >>> sh1).testBit k=_;rw [nTS,nAC]
 set a:=BE w0 (qe m 1)
 set b:=BE (BM w0 1) (qe m 1)
 set c:=BE (BM w0 2) (qe m 1)
 set d:=BE (BM w0 3) (qe m 1)
 set e:=BE (BM w0 4) (qe m 1)
 set f:=BE (BM w0 5) (qe m 1)
 set nd:=BY (qe m 1) d
 set ne:=BY (qe m 1) e
 set nf:=BY (qe m 1) f
 set na:=BY (qe m 1) a
 set nb:=BY (qe m 1) b
 set nc:=BY (qe m 1) c
 set v1:=BO (Bq (Bq (BE nd b) (BE nd c)) (Bq (BE a ne) (BE a nf)))
          (BE (BE a nd) (BE (BF b c) (BF ne nf)))
 set v2:=BO (Bq (Bq (BE d nb) (BE d nc)) (Bq (BE na e) (BE na f)))
          (BE (BE na d) (BE (BF nb nc) (BF e f)))
 have hv1_eq:v1=qi (qe m 1) w0:=by
   unfold qi;simp only [v5];rfl
 have hv1:∀ j,z6 v1 j=if j < m then
     v6 (w0.testBit (6*j)) (w0.testBit (6*j+1)) (w0.testBit (6*j+2))
        (w0.testBit (6*j+3)) (w0.testBit (6*j+4)) (w0.testBit (6*j+5)) else 0:=by
   intro j;rw [hv1_eq,yy]
 have hv2_eq:v2=qi (qe m 1) (BY w0 (2 ^ (6*m) - 1)):=by
   have hbit_inv:∀ s,s < 6->BE (BM (BY w0 (2 ^ (6*m) - 1)) s) (qe m 1) =
       BY (qe m 1) (BE (BM w0 s) (qe m 1)):=by
     intro s hs
     apply wg;intro j
     rw [wc,q110,v0 m 1 j (by decide),wc]
     by_cases hj:j < m
     . have hlt : 6*j+s < 6*m:=by omega
       simp only [hj,↓reduceIte,nXO,nTX,nTB,hlt,decide_true]
       cases w0.testBit (6*j+s) <;> decide
     . simp [hj]
   have hbit_inv0:BE (BY w0 (2 ^ (6*m) - 1)) (qe m 1) =
       BY (qe m 1) (BE w0 (qe m 1)):=by
     have:=hbit_inv 0 (by decide);simpa using this
   have hxor_inv:∀ x,BY (qe m 1) (BY (qe m 1) x)=x:=by
     intro x;apply nEQ;intro k
     rw [nXO,nXO,nTX,nTX]
     cases (qe m 1).testBit k <;> cases x.testBit k <;> decide
   unfold qi;simp only [v5]
   rw [hbit_inv0,hbit_inv 1 (by decide),hbit_inv 2 (by decide),
       hbit_inv 3 (by decide),hbit_inv 4 (by decide),hbit_inv 5 (by decide),
       hxor_inv,hxor_inv,hxor_inv]
 have hv2:∀ j,z6 v2 j=if j < m then
     v6 (!(w0.testBit (6*j))) (!(w0.testBit (6*j+1))) (!(w0.testBit (6*j+2)))
        (!(w0.testBit (6*j+3))) (!(w0.testBit (6*j+4))) (!(w0.testBit (6*j+5))) else 0:=by
   intro j;rw [hv2_eq,yy]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte,nXO,nTX,nTB]
     simp only [show 6*j < 6*m by omega,show 6*j+1 < 6*m by omega,
       show 6*j+2 < 6*m by omega,show 6*j+3 < 6*m by omega,
       show 6*j+4 < 6*m by omega,show 6*j+5 < 6*m by omega,
       decide_true,bBT]
   . simp [hj]
 have hv1_le3:∀ j,z6 v1 j<=3:=fun j => by
   rw [hv1 j];split;exact yr _ _ _ _ _ _;omega
 have hv2_le3:∀ j,z6 v2 j<=3:=fun j => by
   rw [hv2 j];split;exact yr _ _ _ _ _ _;omega
 set u:=BF v1 v2
 set hi:=BE u (qe m 2)
 have hhi_lane:∀ j,z6 hi j=if j < m then BE (BF (z6 v1 j) (z6 v2 j)) 2 else 0:=by
   intro j;rw [v9,wb,v0 m 2 j (by decide)]
   by_cases hj:j < m <;> simp [hj,nLA]
 have hhi02:∀ j,z6 hi j=0\/z6 hi j=2:=by
   intro j;rw [hhi_lane j]
   split
   . have h1:=hv1_le3 j;have h2:=hv2_le3 j
     generalize z6 v1 j=x at h1;generalize z6 v2 j=y at h2
     interval_cases x <;> interval_cases y <;> decide
   . left;rfl
 have hlast:z6 (BE (BE u (qe m 1)) (BY (qe m 1) (BM hi 1))) i =
     if i < m then BE (BE (BF (z6 v1 i) (z6 v2 i)) 1) (BY 1 (BM (z6 hi i) 1)) else 0:=by
   have hrew:BE (BE u (qe m 1)) (BY (qe m 1) (BM hi 1)) =
       BE (BE u (qe m 1)) (BY (qe m 1) (BE (BM hi 1) (qe m 1))):=by
     apply nEQ;intro k
     simp only [nLA,nXO,nTA,nTX]
     cases (qe m 1).testBit k <;> simp
   rw [hrew,v9,v9,wb,q110,v0 m 1 i (by decide),
       jv (m:=m) hhi02 i]
   by_cases hm:i < m <;> simp [hm,nLA]
 rw [wb,wb,wb,ya hv1_le3 i,
     ya hv2_le3 i,hlast,hhi_lane i]
 by_cases hm:i < m
 . simp only [hm,↓reduceIte]
   have hmain:=q51 (z6 v1 i) (z6 v2 i) (hv1_le3 i) (hv2_le3 i)
   simp only at hmain
   rw [hmain,hv1 i,hv2 i]
   simp only [hm,↓reduceIte,hw0,zq]
   have ha1:sh1+(6*i+1)=sh1+6*i+1:=by omega
   have ha2:sh1+(6*i+2)=sh1+6*i+2:=by omega
   have ha3:sh1+(6*i+3)=sh1+6*i+3:=by omega
   have ha4:sh1+(6*i+4)=sh1+6*i+4:=by omega
   have ha5:sh1+(6*i+5)=sh1+6*i+5:=by omega
   rw [ha1,ha2,ha3,ha4,ha5]
 . simp only [hm,↓reduceIte,hv1 i,hv2 i];decide
lemma q47 {α:Type} (f : α->Nat) (m:Nat)
  (hf:∀ x i,z6 (f x) i<=(if i < m then 3 else 0))
  (xs:List α) (hlen:xs.length<=11) (i:Nat) :
  z6 (xs.foldr (fun x acc => Bq (f x) acc) 0) i=(xs.map fun x => z6 (f x) i).sum /\
  (xs.map fun x => z6 (f x) i).sum<=if i < m then 3*xs.length else 0:=by
 induction xs generalizing i with
 | nil => simp [z6]
 | cons a t ih =>
  simp only [lLC] at hlen
  have ih_all:∀ j,z6 (t.foldr (fun x acc => Bq (f x) acc) 0) j =
     (t.map fun x => z6 (f x) j).sum /\
     (t.map fun x => z6 (f x) j).sum<=if j < m then 3*t.length else 0 :=
    fun j => ih (by omega) j
  have hlt:∀ j,z6 (f a) j+z6 (t.foldr (fun x acc => Bq (f x) acc) 0) j < 64:=by
    intro j
    have h1:=hf a j
    have ⟨h2,h3⟩:=ih_all j
    rw [h2]
    by_cases hj:j < m <;> simp only [hj,↓reduceIte] at h1 h3 <;> omega
  simp only [lFC,lMC,Bm,lLC]
  have hadd:=q25 hlt i
  have hfa:=hf a i
  have ⟨h2,h3⟩:=ih_all i
  refine ⟨?_,?_⟩
  . change z6 (_+_) i=_;rw [hadd,h2]
  . by_cases hi:i < m <;> simp only [hi,↓reduceIte] at hfa h3 ⊢ <;> omega
lemma ky (S m:Nat)
   (hS_bound:∀ i,z6 S i<=if i < m then 33 else 0)
   (hS_ge3:∀ i < m,3<=z6 S i) :
   Bu (BE (Bq S (qe m 29)) (qe m 32)) (qe m 32)=true:=by
 rw [Bv]
 apply wg;intro i
 have hlt:∀ j,z6 S j+z6 (qe m 29) j < 64:=by
   intro j;rw [v0 m 29 j (by decide)]
   have hb:=hS_bound j
   by_cases hj:j < m <;> simp only [hj,↓reduceIte] at hb ⊢ <;> omega
 rw [v9]
 change BE (z6 (S+qe m 29) i) (z6 (qe m 32) i)=z6 (qe m 32) i
 rw [q25 hlt i,v0 m 29 i (by decide),v0 m 32 i (by decide)]
 by_cases hi:i < m
 . simp only [hi,↓reduceIte]
   have hb:=hS_bound i;simp only [hi,↓reduceIte] at hb
   have hge:=hS_ge3 i hi
   have h1 : 32<=z6 S i+29:=by omega
   have h2:z6 S i+29 < 64:=by omega
   generalize z6 S i+29=v at h1 h2
   interval_cases v <;> decide
 . simp [hi,nLA]
def j5 (rp:Nat):Nat->Nat->List Nat
 | 0,_ => []
 | m+1,idx => BE (BM rp (Nat.mul 7 idx)) 127::j5 rp m (Bq idx 1)
lemma q32 (rp m idx:Nat):(j5 rp m idx).length=m:=by
 induction m generalizing idx with
 | zero => rfl
 | succ m ih => simp [j5,ih]
def q106 (rp shTT:Nat):List Nat:=j5 rp shTT 0
def CH (n rp shTT:Nat):List Nat:=q106 rp shTT++Bl (2 ^ n)
lemma jj (rp shTT:Nat):(q106 rp shTT).length=shTT :=
 q32 rp shTT 0
lemma zl (n rp shTT:Nat):(CH n rp shTT).length=shTT+2 ^ n:=by
 simp [CH,jj]
structure CfgOk (n:Nat) (f:BFn n) (rp:Nat) (c:Cfg):Prop where
 sh0_eq:c.sh0=2*c.k
 sh0_le:c.sh0<=c.sh1
 sh1_le:c.sh1<=c.shTT
 p0_dvd:(c.sh1 - c.sh0) % 6=0
 p1_dvd:(c.shTT - c.sh1) % 6=0
 all1v_eq:c.all1v=2 ^ (c.shTT+2 ^ n) - 1
 goalv_eq:c.goalv=encL (CH n rp c.shTT) f
 lok_eq:c.lok=2 ^ c.k - 1
 m0all_eq:c.m0all=2 ^ (6*((c.sh1 - c.sh0) / 6)) - 1
 m0_eq:c.m0=qe ((c.sh1 - c.sh0) / 6) 1
 a29_0_eq:c.a29_0=qe ((c.sh1 - c.sh0) / 6) 29
 b5_0_eq:c.b5_0=qe ((c.sh1 - c.sh0) / 6) 32
 m1_eq:c.m1=qe ((c.shTT - c.sh1) / 6) 1
 m12_eq:c.m12=qe ((c.shTT - c.sh1) / 6) 2
 a29_1_eq:c.a29_1=qe ((c.shTT - c.sh1) / 6) 29
 b5_1_eq:c.b5_1=qe ((c.shTT - c.sh1) / 6) 32
 cov_ok:∀ i < c.k,
  f (q1 n ((CH n rp c.shTT).getD i 0))=false /\
  f (q1 n ((CH n rp c.shTT).getD (c.k+i) 0))=true
 p0_ok:∀ i < (c.sh1 - c.sh0) / 6,
  f (q1 n ((CH n rp c.shTT).getD (c.sh0+6*i) 0))=true /\
  f (q1 n ((CH n rp c.shTT).getD (c.sh0+6*i+1) 0))=true /\
  f (q1 n ((CH n rp c.shTT).getD (c.sh0+6*i+2) 0))=true /\
  f (q1 n ((CH n rp c.shTT).getD (c.sh0+6*i+3) 0))=false /\
  f (q1 n ((CH n rp c.shTT).getD (c.sh0+6*i+4) 0))=false /\
  f (q1 n ((CH n rp c.shTT).getD (c.sh0+6*i+5) 0))=false
 p1_ok:∀ i < (c.shTT - c.sh1) / 6,
  f (q1 n ((CH n rp c.shTT).getD (c.sh1+6*i) 0))=true /\
  f (q1 n ((CH n rp c.shTT).getD (c.sh1+6*i+1) 0))=true /\
  f (q1 n ((CH n rp c.shTT).getD (c.sh1+6*i+2) 0))=true /\
  f (q1 n ((CH n rp c.shTT).getD (c.sh1+6*i+3) 0))=false /\
  f (q1 n ((CH n rp c.shTT).getD (c.sh1+6*i+4) 0))=false /\
  f (q1 n ((CH n rp c.shTT).getD (c.sh1+6*i+5) 0))=false
def w3 (n:Nat) (f:BFn n) (rp:Nat) (c:Cfg):Bool :=
 let np0:=(c.sh1 - c.sh0) / 6
 let np1:=(c.shTT - c.sh1) / 6
 Bu c.sh0 (2*c.k) &&
 Bw c.sh0 c.sh1 &&
 Bw c.sh1 c.shTT &&
 Bu ((c.sh1 - c.sh0) % 6) 0 &&
 Bu ((c.shTT - c.sh1) % 6) 0 &&
 Bu c.all1v (2 ^ (c.shTT+2 ^ n) - 1) &&
 Bu c.goalv (encL (CH n rp c.shTT) f) &&
 Bu c.lok (2 ^ c.k - 1) &&
 Bu c.m0all (2 ^ (6*np0) - 1) &&
 Bu c.m0 (qe np0 1) &&
 Bu c.a29_0 (qe np0 29) &&
 Bu c.b5_0 (qe np0 32) &&
 Bu c.m1 (qe np1 1) &&
 Bu c.m12 (qe np1 2) &&
 Bu c.a29_1 (qe np1 29) &&
 Bu c.b5_1 (qe np1 32) &&
 Bu (BE c.goalv c.lok) 0 &&
 Bu (BE (BM c.goalv c.k) c.lok) c.lok &&
 Bu (BE (BM c.goalv c.sh0) c.m0all) (qe np0 7) &&
 Bu (BE (BM c.goalv c.sh1) (2 ^ (6*np1) - 1)) (qe np1 7)
lemma qm {n:Nat} (rows:List Nat) (f:BFn n) {idx:Nat} (h:idx < rows.length) :
  (encL rows f).testBit idx=f (q1 n (rows.getD idx 0)):=by
 rw [z8,AM h,AI _ _ h]
lemma jn (n:Nat) (f:BFn n) (rp:Nat) (c:Cfg)
   (h:w3 n f rp c=true):CfgOk n f rp c:=by
 unfold w3 at h
 simp only [bAT,Bv,Bx] at h
 rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsh0,h01⟩,h1t⟩,hp0d⟩,hp1d⟩,hall1⟩,hgoal⟩,hlok⟩,hm0all⟩,
   hm0⟩,ha29_0⟩,hb5_0⟩,hm1⟩,hm12⟩,ha29_1⟩,hb5_1⟩,hcov0⟩,hcov1⟩,hp0m⟩,hp1m⟩
 have hlen:(CH n rp c.shTT).length=c.shTT+2 ^ n:=zl n rp c.shTT
 have hbit_goal:∀ idx < c.shTT,c.goalv.testBit idx=f (q1 n ((CH n rp c.shTT).getD idx 0)):=by
   intro idx hidx
   rw [hgoal,qm _ _ (by rw [hlen];exact Nat.lt_add_right (2 ^ n) hidx)]
 have hlane7:∀ (sh m:Nat),sh+6*m<=c.shTT ->
     BE (BM c.goalv sh) (2 ^ (6*m) - 1)=qe m 7 ->
     ∀ i < m,
      f (q1 n ((CH n rp c.shTT).getD (sh+6*i) 0))=true /\
      f (q1 n ((CH n rp c.shTT).getD (sh+6*i+1) 0))=true /\
      f (q1 n ((CH n rp c.shTT).getD (sh+6*i+2) 0))=true /\
      f (q1 n ((CH n rp c.shTT).getD (sh+6*i+3) 0))=false /\
      f (q1 n ((CH n rp c.shTT).getD (sh+6*i+4) 0))=false /\
      f (q1 n ((CH n rp c.shTT).getD (sh+6*i+5) 0))=false:=by
   intro sh m hbound heq i hi
   have htb:∀ off < 6,f (q1 n ((CH n rp c.shTT).getD (sh+6*i+off) 0))=(7:Nat).testBit off:=by
     intro off hoff
     have h1:=congrArg (fun z => z6 z i) heq
     rw [v0 m 7 i (by decide)] at h1
     simp only [hi,↓reduceIte] at h1
     have h2:=congrArg (fun z => z.testBit off) h1
     rw [qo] at h2
     simp only [hoff,↓reduceIte,nLA,nTA,nTB,
      show 6*i+off < 6*m by omega,decide_true,bATR] at h2
     change (c.goalv >>> sh).testBit (6*i+off)=_ at h2
     rw [nTS,← nAA] at h2
     rw [← hbit_goal (sh+6*i+off) (by omega)]
     exact h2
   exact ⟨by simpa using htb 0 (by decide),htb 1 (by decide),htb 2 (by decide),
       htb 3 (by decide),htb 4 (by decide),htb 5 (by decide)⟩
 refine ⟨hsh0,h01,h1t,hp0d,hp1d,hall1,hgoal,hlok,hm0all,hm0,ha29_0,hb5_0,hm1,hm12,ha29_1,hb5_1,?_,?_,?_⟩
 . intro i hi
   constructor
   . have h1:=congrArg (fun z => z.testBit i) hcov0
     rw [nLA,nTA,hlok,nTB,nZT] at h1
     simp only [hi,decide_true,bATR] at h1
     rw [← hbit_goal i (by omega)];exact h1
   . have h1:=congrArg (fun z => z.testBit i) hcov1
     rw [nLA,nTA,hlok,nTB] at h1
     simp only [hi,decide_true,bATR] at h1
     change (c.goalv >>> c.k).testBit i=true at h1
     rw [nTS] at h1
     rw [← hbit_goal (c.k+i) (by omega)];exact h1
 . apply hlane7 c.sh0 ((c.sh1 - c.sh0) / 6) (by omega)
   rw [← hm0all];exact hp0m
 . apply hlane7 c.sh1 ((c.shTT - c.sh1) / 6) (by omega) hp1m
def Cf {α:Type} (ws:List (α × Nat)):Prop:=∀ p ∈ ws,p.2<=3
lemma Cf.perm {α:Type} {xs ys:List (α × Nat)} (hp:xs.Perm ys)
  (h:Cf xs):Cf ys :=
 fun p hm => h p (hp.symm.subset hm)
lemma CA.inv_zero {α:Type} {inv : α->α} {meet join : α->α->α} {zero one goal : α}
  {ws:List (α × Nat)} (h:CA inv meet join zero one goal 0 ws) :
  ∃ tg,ws=[(goal,tg)]:=by
 generalize hs:(0:Nat)=s at h
 induction h with
 | done tg => exact ⟨tg,rfl⟩
 | perm hp _ ih =>
  obtain ⟨tg,rfl⟩:=ih hs
  exact ⟨tg,List.perm_singleton.1 hp.symm⟩
 | uNot _ _ _ _ _ _ _ _ _ => cases hs
 | bOr _ _ _ _ _ _ _ _ _ _ _ _ => cases hs
 | bAnd _ _ _ _ _ _ _ _ _ _ _ _ => cases hs
lemma CA.inv_succ {α:Type} {inv : α->α} {meet join : α->α->α} {zero one goal : α}
  {s:Nat} {ws:List (α × Nat)} (h:CA inv meet join zero one goal (s+1) ws) :
  (∃ a ta r save,ws.Perm ((a,ta)::r) /\
    ta≠1/\ta≠2/\(ta=3->save=false) /\
    inv a≠zero/\inv a≠one/\inv a≠a/\(∀ x ∈ r,x.1≠inv a) /\
    CA inv meet join zero one goal s ((inv a,if ta=3 then 2 else 0)::qk save (a,0) r)) \/
  (∃ a ta b tb r ka kb,ws.Perm ((a,ta)::(b,tb)::r) /\
    ta≠2/\tb≠2/\(ta=1->ka=false)/\(tb=1->kb=false) /\
    join a b≠zero/\join a b≠one/\join a b≠a/\join a b≠b/\(∀ x ∈ r,x.1≠join a b) /\
    CA inv meet join zero one goal s
     ((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r))) \/
  (∃ a ta b tb r ka kb,ws.Perm ((a,ta)::(b,tb)::r) /\
    ta≠1/\tb≠1/\(ta≠0->ka=false)/\(tb≠0->kb=false) /\
    meet a b≠zero/\meet a b≠one/\meet a b≠a/\meet a b≠b/\(∀ x ∈ r,x.1≠meet a b) /\
    CA inv meet join zero one goal s
     ((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r))):=by
 generalize hs:s+1=s' at h
 induction h with
 | done _ => cases hs
 | perm hp _ ih =>
  rcases ih hs with ⟨a,ta,r,save,hp',rest⟩ | ⟨a,ta,b,tb,r,ka,kb,hp',rest⟩ | ⟨a,ta,b,tb,r,ka,kb,hp',rest⟩
  . exact Ca ⟨a,ta,r,save,hp.symm.trans hp',rest⟩
  . exact Cb (Ca ⟨a,ta,b,tb,r,ka,kb,hp.symm.trans hp',rest⟩)
  . exact Cb (Cb ⟨a,ta,b,tb,r,ka,kb,hp.symm.trans hp',rest⟩)
 | @uNot s0 a ta r save h1 h2 h3 h4 h5 h6 h7 hsub _ =>
  cases hs
  exact Ca ⟨a,ta,r,save,lPR _,h1,h2,h3,h4,h5,h6,h7,hsub⟩
 | @bOr s0 a ta b tb r ka kb h1 h2 h3 h4 h5 h6 h7 h8 h9 hsub _ =>
  cases hs
  exact Cb (Ca ⟨a,ta,b,tb,r,ka,kb,lPR _,h1,h2,h3,h4,h5,h6,h7,h8,h9,hsub⟩)
 | @bAnd s0 a ta b tb r ka kb h1 h2 h3 h4 h5 h6 h7 h8 h9 hsub _ =>
  cases hs
  exact Cb (Cb ⟨a,ta,b,tb,r,ka,kb,lPR _,h1,h2,h3,h4,h5,h6,h7,h8,h9,hsub⟩)
lemma q68 {α:Type} {ws:List α} {a : α} {r:List α} (hp:ws.Perm (a::r)) :
  ∃ pre suf,ws=pre++a::suf/\r.Perm (pre++suf):=by
 have hmem:a ∈ ws:=hp.symm.subset (by simp)
 obtain ⟨pre,suf,hws⟩:=AB hmem
 refine ⟨pre,suf,hws,?_⟩
 rw [hws] at hp
 exact (List.perm_cons a).1 (hp.symm.trans lPM)
lemma q67 {α:Type} {ws:List α} {a b : α} {r:List α} (hp:ws.Perm (a::b::r)) :
   (∃ pre mid suf,ws=pre++a::mid++b::suf/\r.Perm (pre++mid++suf)) \/
   (∃ pre mid suf,ws=pre++b::mid++a::suf/\r.Perm (pre++mid++suf)):=by
 obtain ⟨p1,s1,hws,hbr⟩:=q68 hp
 have hmem:b ∈ p1++s1:=hbr.subset (by simp)
 rcases List.mem_append.1 hmem with hbp | hbs
 . obtain ⟨pre,mid,hp1⟩:=AB hbp
   right
   refine ⟨pre,mid,s1,by rw [hws,hp1,lAA,lCA],?_⟩
   rw [hp1,lAA] at hbr
   have hmid:(pre++b::(mid++s1)).Perm (b::(pre++(mid++s1))):=lPM
   have h1:=(List.perm_cons b).1 (hbr.trans hmid)
   simpa [lAA] using h1
 . obtain ⟨mid,suf,hs1⟩:=AB hbs
   left
   refine ⟨p1,mid,suf,by simp [hws,hs1,lAA],?_⟩
   rw [hs1] at hbr
   have hmid:((p1++mid)++b::suf).Perm (b::((p1++mid)++suf)):=lPM
   rw [← lAA] at hbr
   exact (List.perm_cons b).1 (hbr.trans hmid)
lemma z4 {α:Type} (k:Bool) (a : α) (r:List α) (x : α) :
  x ∈ qk k a r ↔ (k=true/\x=a)\/x ∈ r:=by
 cases k <;> simp [qk]
lemma yd {n:Nat} {f:BFn n} {s:Nat} {ws:List (BFn n × Nat)}
  (h:CA (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f s ws)
  (u v:Fin n->Bool) (hu:f u=false) (hv:f v=true) :
  ∃ p ∈ ws,p.1 u≠p.1 v:=by
 induction h with
 | done tg => exact ⟨(f,tg),by simp,by simp [hu,hv]⟩
 | perm hp _ ih =>
  obtain ⟨p,hm,hne⟩:=ih
  exact ⟨p,hp.subset hm,hne⟩
 | @uNot s a ta r save _ _ _ _ _ _ _ _ ih =>
  obtain ⟨p,hm,hne⟩:=ih
  rcases List.mem_cons.1 hm with rfl | hm2
  . exact ⟨(a,ta),by simp,fun e => hne (by dsimp only at e;simp [invF,e])⟩
  . rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
    . exact ⟨(a,ta),by simp,hne⟩
    . exact ⟨p,by simp [hm3],hne⟩
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
  obtain ⟨p,hm,hne⟩:=ih
  rcases List.mem_cons.1 hm with rfl | hm2
  . by_cases ha:a u=a v
    . exact ⟨(b,tb),by simp,fun hb => hne (by dsimp only at hb;simp [joinF,ha,hb])⟩
    . exact ⟨(a,ta),by simp,ha⟩
  . rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
    . exact ⟨(a,ta),by simp,hne⟩
    . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
      . exact ⟨(b,tb),by simp,hne⟩
      . exact ⟨p,by simp [hm4],hne⟩
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
  obtain ⟨p,hm,hne⟩:=ih
  rcases List.mem_cons.1 hm with rfl | hm2
  . by_cases ha:a u=a v
    . exact ⟨(b,tb),by simp,fun hb => hne (by dsimp only at hb;simp [meetF,ha,hb])⟩
    . exact ⟨(a,ta),by simp,ha⟩
  . rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
    . exact ⟨(a,ta),by simp,hne⟩
    . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
      . exact ⟨(b,tb),by simp,hne⟩
      . exact ⟨p,by simp [hm4],hne⟩
lemma zk {n:Nat} {a b:BFn n} {ta tb t0 t1 t2:Nat} {r:List (BFn n × Nat)}
   {ka kb:Bool} {u v:Fin n->Bool}
   (h:∃ p ∈ (joinF a b,t0)::qk ka (a,t1) (qk kb (b,t2) r),p.1 u=false/\p.1 v=true) :
   ∃ p ∈ (a,ta)::(b,tb)::r,p.1 u=false/\p.1 v=true:=by
 obtain ⟨p,hm,hu,hv⟩:=h
 rcases List.mem_cons.1 hm with rfl | hm2
 . simp only [joinF,Ad,bOT] at hu hv
   rcases hv with hva | hvb
   . exact ⟨(a,ta),by simp,hu.1,hva⟩
   . exact ⟨(b,tb),by simp,hu.2,hvb⟩
 . rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
   . exact ⟨(a,ta),by simp,hu,hv⟩
   . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
     . exact ⟨(b,tb),by simp,hu,hv⟩
     . exact ⟨p,by simp [hm4],hu,hv⟩
lemma za {n:Nat} {a b:BFn n} {ta tb t0 t1 t2:Nat} {r:List (BFn n × Nat)}
   {ka kb:Bool} {u v:Fin n->Bool}
   (h:∃ p ∈ (meetF a b,t0)::qk ka (a,t1) (qk kb (b,t2) r),p.1 u=false/\p.1 v=true) :
   ∃ p ∈ (a,ta)::(b,tb)::r,p.1 u=false/\p.1 v=true:=by
 obtain ⟨p,hm,hu,hv⟩:=h
 rcases List.mem_cons.1 hm with rfl | hm2
 . simp only [meetF,Bool.and_eq_false_iff,bAT] at hu hv
   rcases hu with hua | hub
   . exact ⟨(a,ta),by simp,hua,hv.1⟩
   . exact ⟨(b,tb),by simp,hub,hv.2⟩
 . rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
   . exact ⟨(a,ta),by simp,hu,hv⟩
   . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
     . exact ⟨(b,tb),by simp,hu,hv⟩
     . exact ⟨p,by simp [hm4],hu,hv⟩
lemma qf {n:Nat} {f:BFn n} {s:Nat} {ws:List (BFn n × Nat)}
  (h:CA (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f s ws)
  (hlen:ws.length=s+1) :
  ∀ u v:Fin n->Bool,f u=false->f v=true->∃ p ∈ ws,p.1 u=false/\p.1 v=true:=by
 induction h with
 | done tg => intro u v hu hv;exact ⟨(f,tg),by simp,hu,hv⟩
 | perm hp _ ih =>
  intro u v hu hv
  obtain ⟨p,hm,h1,h2⟩:=ih (by rw [hp.length_eq];exact hlen) u v hu hv
  exact ⟨p,hp.subset hm,h1,h2⟩
 | @uNot s a ta r save _ _ _ _ _ _ _ hsub _ =>
  have hle:=hsub.len_le
  cases save <;> simp [qk] at hlen hle <;> omega
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
  have hle:=hsub.len_le
  cases ka <;> cases kb <;> simp [qk] at hlen hle <;> try omega
  intro u v hu hv
  exact zk (ka:=false) (kb:=false) (ih (by simp [qk];omega) u v hu hv)
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
  have hle:=hsub.len_le
  cases ka <;> cases kb <;> simp [qk] at hlen hle <;> try omega
  intro u v hu hv
  exact za (ka:=false) (kb:=false) (ih (by simp [qk];omega) u v hu hv)
lemma kk {n:Nat} {f:BFn n} {s:Nat} {ws:List (BFn n × Nat)}
  (h:CA (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f s ws)
  (hlen:ws.length=s+1)
  (r0 r1 r2 r3 r4 r5:Fin n->Bool)
  (h0:f r0=true) (h1:f r1=true) (h2:f r2=true)
  (h3:f r3=false) (h4:f r4=false) (h5:f r5=false) :
  3<=(ws.map fun p => v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum:=by
 induction h with
 | done tg => simp [h0,h1,h2,h3,h4,h5,q122]
 | perm hp _ ih =>
  rw [← (hp.map _).sum_eq]
  exact ih (by rw [hp.length_eq];exact hlen)
 | @uNot s a ta r save _ _ _ _ _ _ _ hsub _ =>
  have hle:=hsub.len_le
  cases save <;> simp [qk] at hlen hle <;> omega
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
  have hle:=hsub.len_le
  cases ka <;> cases kb <;> simp [qk] at hlen hle <;> try omega
  have hih:=ih (by simp [qk];omega)
  simp only [qk,bFT,↓reduceIte,lMC,Bm,joinF] at hih ⊢
  have hsub6:=w4 (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
   (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
  omega
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
  have hle:=hsub.len_le
  cases ka <;> cases kb <;> simp [qk] at hlen hle <;> try omega
  have hih:=ih (by simp [qk];omega)
  simp only [qk,bFT,↓reduceIte,lMC,Bm,meetF] at hih ⊢
  have hsub6:=kl (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
   (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
  omega
lemma qh {n:Nat} {f:BFn n} {s:Nat} {ws:List (BFn n × Nat)}
  (h:CA (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f s ws)
  (hlen:ws.length=s) :
  (∀ u v:Fin n->Bool,f u=false->f v=true->∃ p ∈ ws,p.1 u=false/\p.1 v=true) \/
  (∀ r0 r1 r2 r3 r4 r5:Fin n->Bool,
    f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false ->
    3<=(ws.map fun p => zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):=by
 induction h with
 | done tg => simp at hlen
 | perm hp _ ih =>
  rcases ih (by rw [hp.length_eq];exact hlen) with hcov | hsym
  . left;intro u v hu hv
    obtain ⟨p,hm,h1,h2⟩:=hcov u v hu hv
    exact ⟨p,hp.subset hm,h1,h2⟩
  . right;intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
    rw [← (hp.map _).sum_eq]
    exact hsym r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
 | @uNot s a ta r save _ _ _ _ _ _ _ hsub _ =>
  have hle:=hsub.len_le
  cases save
  . right
    intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
    have hv:=kk hsub (by simp [qk] at hlen ⊢;omega) r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
    have hle_s:∀ l:List (BFn n × Nat),
       (l.map fun p => v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum <=
       (l.map fun p => zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum:=by
      intro l;induction l with
      | nil => simp
      | cons x t iht =>
       simp only [lMC,Bm]
       have:=k7 (x.1 r0) (x.1 r1) (x.1 r2) (x.1 r3) (x.1 r4) (x.1 r5)
       omega
    have hs:=le_trans hv (hle_s _)
    simp only [qk,bFT,↓reduceIte,lMC,Bm,invF,jp] at hs ⊢
    exact hs
  . simp [qk] at hlen hle;omega
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
  have hle:=hsub.len_le
  cases ka <;> cases kb
  . rcases ih (by simp [qk] at hlen ⊢;omega) with hcov | hsym
    . left;intro u v hu hv
      exact zk (ka:=false) (kb:=false) (hcov u v hu hv)
    . right;intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
      have h1:=hsym r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
      simp only [qk,bFT,↓reduceIte,lMC,Bm,joinF] at h1 ⊢
      have hsub6:=q14 (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
       (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
      omega
  . left;intro u v hu hv
    exact zk (ka:=false) (kb:=true) (qf hsub (by simp [qk] at hlen ⊢;omega) u v hu hv)
  . left;intro u v hu hv
    exact zk (ka:=true) (kb:=false) (qf hsub (by simp [qk] at hlen ⊢;omega) u v hu hv)
  . simp [qk] at hlen hle;omega
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
  have hle:=hsub.len_le
  cases ka <;> cases kb
  . rcases ih (by simp [qk] at hlen ⊢;omega) with hcov | hsym
    . left;intro u v hu hv
      exact za (ka:=false) (kb:=false) (hcov u v hu hv)
    . right;intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
      have h1:=hsym r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
      simp only [qk,bFT,↓reduceIte,lMC,Bm,meetF] at h1 ⊢
      have hsub6:=je (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
       (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
      omega
  . left;intro u v hu hv
    exact za (ka:=false) (kb:=true) (qf hsub (by simp [qk] at hlen ⊢;omega) u v hu hv)
  . left;intro u v hu hv
    exact za (ka:=true) (kb:=false) (qf hsub (by simp [qk] at hlen ⊢;omega) u v hu hv)
  . simp [qk] at hlen hle;omega
abbrev aR (n rp:Nat) (c:Cfg):=CH n rp c.shTT
abbrev TR {n:Nat} (f:BFn n):=CA (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f
lemma qz {a b:Nat} (h:a=b):Bu a b=true:=Eq.mpr Bv h
lemma q0 (a:Nat):Bu a a=true:=Eq.mpr Bv rfl
lemma q2 {a b:Nat} (h:a≠b):Bu a b=false:=by
 cases hb:Bu a b
 . rfl
 . exact absurd (Eq.mp Bv hb) h
lemma y3 {a b:Nat} (h:Bu a b=false):a≠b :=
 fun e => by subst e;rw [q0] at h;cases h
lemma zh {a b:Nat}:(Bu a b=false) ↔ a≠b :=
 ⟨y3,q2⟩
lemma q4 {b e:Bool} (h:e=true):(if b=true then true else e)=true:=by
 cases b <;> simp [h]
lemma q5 {b e:Bool} (h:b=true):(if b=true then true else e)=true:=by
 rw [h];rfl
lemma v8 (a b:Nat):Bq a b=a+b:=rfl
def encWs {n:Nat} (rows:List Nat) (ws:List (BFn n × Nat)):List (Nat × Nat) :=
 ws.map fun p => (encL rows p.1,p.2)
abbrev eW {n:Nat} (rp:Nat) (c:Cfg) (ws:List (BFn n × Nat)):=encWs (aR n rp c) ws
abbrev eL {n:Nat} (rp:Nat) (c:Cfg) (g:BFn n):=encL (aR n rp c) g
lemma q41 {n rp:Nat} {c:Cfg} (a b:BFn n):eL rp c (joinF a b)=BF (eL rp c a) (eL rp c b):=q144 _ a b
lemma q40 {n rp:Nat} {c:Cfg} (a b:BFn n):eL rp c (meetF a b)=BE (eL rp c a) (eL rp c b):=q143 _ a b
def DB (n:Nat) (ws:List (BFn n × Nat)):List (Nat × Nat) :=
 ws.map fun p => (encTT n p.1,p.2)
lemma qy {n:Nat} (rows:List Nat) (p:BFn n × Nat) (ws:List (BFn n × Nat)) :
 encWs rows (p::ws)=(encL rows p.1,p.2)::encWs rows ws:=rfl
lemma kj {n:Nat} (rows:List Nat) (xs ys:List (BFn n × Nat)) :
 encWs rows (xs++ys)=encWs rows xs++encWs rows ys:=lMA
lemma q49 {n:Nat} (p:BFn n × Nat) (ws:List (BFn n × Nat)) :
 DB n (p::ws)=(encTT n p.1,p.2)::DB n ws:=rfl
lemma q18 (xs ys:List (Nat × Nat)):qx xs ys=xs.reverse++ys:=by
 induction xs generalizing ys with
 | nil => rfl
 | cons a t ih => simp [qx,ih,lAA]
lemma q187 (ws:List (Nat × Nat)):q164 ws=ws.length:=by
 induction ws with
 | nil => rfl
 | cons _ t ih => simp [q164,ih,v8];omega
lemma wh (x:Nat) (ws:List (Nat × Nat)) :
  yz x ws=false ↔ ∀ p ∈ ws,p.1≠x:=by
 induction ws with
 | nil => simp [yz]
 | cons a t ih =>
  rcases a with ⟨w,tg⟩
  simp only [yz,lMM,forall_eq_or_imp]
  by_cases h:x=w
  . subst h;simp [q0]
  . simp [q2 h,ih,Ne.symm h]
lemma jo {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  (ws:List (BFn n × Nat)) (g:BFn n)
  (h0:g≠fun _ => false) (h1:g≠fun _ => true) (hmem:∀ p ∈ ws,p.1≠g) :
  qj c.all1v (eW rp c ws) (eL rp c g)=true:=by
 have hinj:=q89 (n:=n) (q106 rp c.shTT)
 have hlen:(aR n rp c).length=c.shTT+2 ^ n:=zl n rp c.shTT
 have hne0:eL rp c g≠0:=fun e => by
  rw [← q39 (n:=n) (aR n rp c)] at e;exact h0 (hinj e)
 have hne1:eL rp c g≠c.all1v:=fun e => by
  rw [hc.all1v_eq,← hlen,← q177 (n:=n) (aR n rp c)] at e;exact h1 (hinj e)
 have hnc:yz (eL rp c g) (eW rp c ws)=false:=by
  rw [wh]
  intro p hp;rcases List.mem_map.1 hp with ⟨q,hq,rfl⟩
  exact fun e => hmem q hq (hinj e)
 unfold qj
 simp [q2 hne0,q2 hne1,hnc]
lemma qc {n:Nat} (rows:List Nat) (a b:BFn n) :
 encL rows (joinF a b)=BF (encL rows a) (encL rows b):=q144 rows a b
lemma q9 {n:Nat} (rows:List Nat) (a b:BFn n) :
 encL rows (meetF a b)=BE (encL rows a) (encL rows b):=q143 rows a b
lemma q145 {n:Nat} (rows:List Nat) (a:BFn n) :
 encL rows (invF a)=BY (encL rows a) (2 ^ rows.length - 1):=q160 rows a
lemma qv {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:BFn n) :
  eL rp c (invF a)=BY (eL rp c a) c.all1v:=by
 unfold eL;rw [q160,zl,← hc.all1v_eq]
def wi (c:Cfg) (w:Nat):Nat:=BE w c.lok
def q63 (c:Cfg) (w:Nat):Nat:=BE (BM w c.k) c.lok
def k1 (c:Cfg) (w:Nat):Nat:=BY c.lok (q63 c w)
def wC (c:Cfg) (w:Nat):Nat:=BY (wi c w) (q63 c w)
def wU (c:Cfg) (w:Nat):Nat:=BE (wC c w) (q63 c w)
def wA0 (c:Cfg) (w:Nat):Nat:=BE (BM w c.sh0) c.m0all
def wV0 (c:Cfg) (w:Nat):Nat:=qi c.m0 (wA0 c w)
def wV1 (c:Cfg) (w:Nat):Nat:=yg c.sh1 c.m1 c.m12 w
def yx (c:Cfg) (ws:List (Nat × Nat)):Nat:=ws.foldr (fun p acc => BF (wC c p.1) acc) 0
def v4 (c:Cfg) (ws:List (Nat × Nat)):Nat:=ws.foldr (fun p acc => BF (wU c p.1) acc) 0
def zf (c:Cfg) (ws:List (Nat × Nat)):Nat:=ws.foldr (fun p acc => Bq (wV0 c p.1) acc) 0
def va (c:Cfg) (ws:List (Nat × Nat)):Nat:=ws.foldr (fun p acc => Bq (wV1 c p.1) acc) 0
lemma qq (a b d:Nat):BF (BF a b) d=BF a (BF b d):=by
 apply nEQ;intro i;simp [nLO,nTO,Bool.or_assoc]
lemma q7 (a b:Nat):BF a b=BF b a:=by
 apply nEQ;intro i;simp [nLO,nTO,Ac]
lemma q108 (a b:Nat):BE a b=BE b a:=by
 apply nEQ;intro i;simp [nLA,nTA,Azz]
lemma q46 (a:Nat):BF 0 a=a:=by
 apply nEQ;intro i;simp [nLO,nTO]
lemma qt (a b:Nat):Bq a b=Bq b a:=nAC a b
lemma y9 (a b d:Nat):Bq (Bq a b) d=Bq a (Bq b d):=nAA a b d
lemma yp (c:Cfg) (p:Nat × Nat) (ws:List (Nat × Nat)):yx c (p::ws)=BF (wC c p.1) (yx c ws):=rfl
lemma vo (c:Cfg) (p:Nat × Nat) (ws:List (Nat × Nat)):v4 c (p::ws)=BF (wU c p.1) (v4 c ws):=rfl
lemma k0 (c:Cfg) (p:Nat × Nat) (ws:List (Nat × Nat)):zf c (p::ws)=Bq (wV0 c p.1) (zf c ws):=rfl
lemma w1 (c:Cfg) (p:Nat × Nat) (ws:List (Nat × Nat)):va c (p::ws)=Bq (wV1 c p.1) (va c ws):=rfl
lemma vc (c:Cfg) (xs ys:List (Nat × Nat)):yx c (xs++ys)=BF (yx c xs) (yx c ys):=by
 induction xs with | nil => simp [yx,q46] | cons a t ih => simp only [lCA,yx,lFC] at ih ⊢;rw [ih,qq]
lemma zu (c:Cfg) (xs ys:List (Nat × Nat)):v4 c (xs++ys)=BF (v4 c xs) (v4 c ys):=by
 induction xs with | nil => simp [v4,q46] | cons a t ih => simp only [lCA,v4,lFC] at ih ⊢;rw [ih,qq]
lemma zy (c:Cfg) (xs ys:List (Nat × Nat)):zf c (xs++ys)=Bq (zf c xs) (zf c ys):=by
 induction xs with | nil => simp [zf,v8] | cons a t ih => simp only [lCA,zf,lFC,v8] at ih ⊢;omega
lemma y6 (c:Cfg) (xs ys:List (Nat × Nat)):va c (xs++ys)=Bq (va c xs) (va c ys):=by
 induction xs with | nil => simp [va,v8] | cons a t ih => simp only [lCA,va,lFC,v8] at ih ⊢;omega
lemma yo (c:Cfg) {xs ys:List (Nat × Nat)} (hp:xs.Perm ys):yx c xs=yx c ys:=by
 induction hp with
 | nil => rfl | cons _ _ ih => simp only [yx,lFC] at ih ⊢;rw [ih]
 | swap x y l => simp only [yx,lFC];rw [← qq,q7 (wC c y.1),qq]
 | trans _ _ ih1 ih2 => exact ih1.trans ih2
lemma y0 (c:Cfg) {xs ys:List (Nat × Nat)} (hp:xs.Perm ys):v4 c xs=v4 c ys:=by
 induction hp with
 | nil => rfl | cons _ _ ih => simp only [v4,lFC] at ih ⊢;rw [ih]
 | swap x y l => simp only [v4,lFC];rw [← qq,q7 (wU c y.1),qq]
 | trans _ _ ih1 ih2 => exact ih1.trans ih2
lemma vu (c:Cfg) {xs ys:List (Nat × Nat)} (hp:xs.Perm ys):zf c xs=zf c ys:=by
 induction hp with
 | nil => rfl | cons _ _ ih => simp only [zf,lFC] at ih ⊢;rw [ih]
 | swap _ _ _ => simp only [zf,lFC,v8];omega
 | trans _ _ ih1 ih2 => exact ih1.trans ih2
lemma kz (c:Cfg) {xs ys:List (Nat × Nat)} (hp:xs.Perm ys):va c xs=va c ys:=by
 induction hp with
 | nil => rfl | cons _ _ ih => simp only [va,lFC] at ih ⊢;rw [ih]
 | swap _ _ _ => simp only [va,lFC,v8];omega
 | trans _ _ ih1 ih2 => exact ih1.trans ih2
lemma q149 (c:Cfg) (ws:List (Nat × Nat)) (i:Nat) :
  (yx c ws).testBit i=ws.any (fun p => (wC c p.1).testBit i):=by
 induction ws with
 | nil => simp [yx]
 | cons _ _ ih => simp only [yx,lFC,nLO,nTO,Az] at ih ⊢;rw [ih]
lemma q148 (c:Cfg) (ws:List (Nat × Nat)) (i:Nat) :
  (v4 c ws).testBit i=ws.any (fun p => (wU c p.1).testBit i):=by
 induction ws with
 | nil => simp [v4]
 | cons _ _ ih => simp only [v4,lFC,nLO,nTO,Az] at ih ⊢;rw [ih]
lemma zw {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat) :
  (wi c w).testBit i=if i < c.k then w.testBit i else false:=by
 unfold wi;rw [nLA,nTA,hc.lok_eq,nTB]
 by_cases hi:i < c.k <;> simp [hi]
lemma vl {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat) :
  (q63 c w).testBit i=if i < c.k then w.testBit (c.k+i) else false:=by
 unfold q63;rw [nLA,nTA,hc.lok_eq,nTB]
 change ((w >>> c.k).testBit i&&decide (i < c.k))=_
 rw [nTS];by_cases hi:i < c.k <;> simp [hi]
lemma q13 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat) :
  (k1 c w).testBit i=if i < c.k then !(w.testBit (c.k+i)) else false:=by
 unfold k1;rw [nXO,nTX,hc.lok_eq,nTB,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma vp {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat) :
  (wC c w).testBit i=if i < c.k then (w.testBit i ^^ w.testBit (c.k+i)) else false:=by
 unfold wC;rw [nXO,nTX,zw hc,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma vd {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat) :
   (wU c w).testBit i=if i < c.k then (!(w.testBit i)&&w.testBit (c.k+i)) else false:=by
 unfold wU;rw [nLA,nTA,vp hc,vl hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte];cases w.testBit i <;> cases w.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q197 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat) :
   wC c (BY a c.all1v)=wC c a:=by
 have h2n:=n2P n
 have hk_le : 2*c.k<=c.shTT+2 ^ n:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [vp hc,vp hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,nXO,nTX,hc.all1v_eq,nTB,
    show i < c.shTT+2 ^ n by omega,show c.k+i < c.shTT+2 ^ n by omega,decide_true,bBT]
   cases a.testBit i <;> cases a.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q168 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat) :
   wU c (BY a c.all1v)=BE (wC c a) (wi c a):=by
 have h2n:=n2P n
 have hk_le : 2*c.k<=c.shTT+2 ^ n:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [vd hc,nLA,nTA,vp hc,zw hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,nXO,nTX,hc.all1v_eq,nTB,
    show i < c.shTT+2 ^ n by omega,show c.k+i < c.shTT+2 ^ n by omega,decide_true,bBT]
   cases a.testBit i <;> cases a.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q78 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat) :
   BF (wU c (BY a c.all1v)) (wU c a)=wC c a:=by
 rw [q168 hc];apply nEQ;intro i
 rw [nLO,nLA,nTO,nTA,vp hc,zw hc,vd hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte];cases a.testBit i <;> cases a.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q169 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a b:Nat) :
  wC c (BF a b)=BY (BF (wi c a) (wi c b)) (BF (q63 c a) (q63 c b)):=by
 apply nEQ;intro i
 rw [vp hc,nXO,nLO,nLO,nLO,
   nTX,nTO,nTO,nTO,nTO,
   zw hc,zw hc,vl hc,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma q121 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a b:Nat) :
  wC c (BE a b)=BY (BE (wi c a) (wi c b)) (BE (q63 c a) (q63 c b)):=by
 apply nEQ;intro i
 rw [vp hc,nXO,nLA,nLA,nLA,
   nTX,nTA,nTA,nTA,nTA,
   zw hc,zw hc,vl hc,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma q170 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat) :
   wA0 c (BY a c.all1v)=BY (wA0 c a) c.m0all:=by
 have h2n:=n2P n
 have hbound:c.sh0+6*((c.sh1 - c.sh0) / 6)<=c.shTT+2 ^ n:=by
   have:=hc.sh0_le;have:=hc.sh1_le;have:=hc.p0_dvd;omega
 apply nEQ;intro i;unfold wA0
 simp only [nLA,nXO,nTA,nTX,hc.m0all_eq,nTB]
 change (((a^^^c.all1v) >>> c.sh0).testBit i&&decide (i < 6*((c.sh1 - c.sh0) / 6))) =
   (((a >>> c.sh0).testBit i&&decide (i < 6*((c.sh1 - c.sh0) / 6))) ^^ decide (i < 6*((c.sh1 - c.sh0) / 6)))
 rw [nTS,nTS,nTX,hc.all1v_eq,nTB]
 by_cases hi:i < 6*((c.sh1 - c.sh0) / 6)
 . simp [hi,show c.sh0+i < c.shTT+2 ^ n by omega]
 . simp [hi]
lemma q198 (c:Cfg) (a b:Nat):wA0 c (BF a b)=BF (wA0 c a) (wA0 c b):=by
 apply nEQ;intro i;unfold wA0
 simp only [nLA,nLO,nTA,nTO]
 change (((a|||b) >>> c.sh0).testBit i&&c.m0all.testBit i) =
  (((a >>> c.sh0).testBit i&&c.m0all.testBit i)||((b >>> c.sh0).testBit i&&c.m0all.testBit i))
 rw [nTS,nTS,nTS,nTO]
 cases a.testBit (c.sh0+i) <;> cases b.testBit (c.sh0+i) <;> cases c.m0all.testBit i <;> decide
lemma q171 (c:Cfg) (a b:Nat):wA0 c (BE a b)=BE (wA0 c a) (wA0 c b):=by
 apply nEQ;intro i;unfold wA0
 simp only [nLA,nTA]
 change (((a&&&b) >>> c.sh0).testBit i&&c.m0all.testBit i) =
  (((a >>> c.sh0).testBit i&&c.m0all.testBit i)&&((b >>> c.sh0).testBit i&&c.m0all.testBit i))
 rw [nTS,nTS,nTS,nTA]
 cases a.testBit (c.sh0+i) <;> cases b.testBit (c.sh0+i) <;> cases c.m0all.testBit i <;> decide
lemma q200 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat) :
   wV1 c (BY a c.all1v)=wV1 c a:=by
 have h2n:=n2P n
 have hbound:c.sh1+6*((c.shTT - c.sh1) / 6)<=c.shTT+2 ^ n:=by
   have:=hc.sh1_le;have:=hc.p1_dvd;omega
 apply wg;intro i;unfold wV1
 rw [hc.m1_eq,hc.m12_eq,kh,kh]
 by_cases hi:i < (c.shTT - c.sh1) / 6
 . simp only [hi,↓reduceIte,nXO,nTX,hc.all1v_eq,nTB,
    show c.sh1+6*i < c.shTT+2 ^ n by omega,show c.sh1+6*i+1 < c.shTT+2 ^ n by omega,
    show c.sh1+6*i+2 < c.shTT+2 ^ n by omega,show c.sh1+6*i+3 < c.shTT+2 ^ n by omega,
    show c.sh1+6*i+4 < c.shTT+2 ^ n by omega,show c.sh1+6*i+5 < c.shTT+2 ^ n by omega,
    decide_true,bBT,jp]
 . simp [hi]
lemma y4 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  (rU a b:Nat) (hchild:BF rU (wU c (BF a b))=c.lok) :
  BE (BY c.lok rU) (wi c a)=0/\BE (BY c.lok rU) (wi c b)=0:=by
 constructor <;> (
  apply nEQ;intro i;
  have h1:=congrArg (fun z => z.testBit i) hchild;
  rw [nLA,nXO,nTA,nTX,nZT,
     hc.lok_eq,nTB,zw hc];
  rw [nLO,nTO,vd hc,hc.lok_eq,nTB] at h1;
  by_cases hi:i < c.k
  . simp only [hi,↓reduceIte,decide_true,Af,nLO,nTO] at h1 ⊢
    revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
     cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
  . simp [hi])
lemma q10 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (rU a b:Nat) (hchild:BF rU (BF (wU c a) (wU c (BF a b)))=c.lok) :
   BE (BY c.lok rU) (wi c a)=0:=by
 apply nEQ;intro i
 have h1:=congrArg (fun z => z.testBit i) hchild
 rw [nLA,nXO,nTA,nTX,nZT,
    hc.lok_eq,nTB,zw hc]
 rw [nLO,nLO,nTO,nTO,vd hc,vd hc,
    hc.lok_eq,nTB] at h1
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,decide_true,Af,nLO,nTO] at h1 ⊢
   revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
    cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
 . simp [hi]
lemma vw {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  (rU a b:Nat) (hchild:BF rU (wU c (BE a b))=c.lok) :
  BE (BY c.lok rU) (k1 c a)=0/\BE (BY c.lok rU) (k1 c b)=0:=by
 constructor <;> (
  apply nEQ;intro i;
  have h1:=congrArg (fun z => z.testBit i) hchild;
  rw [nLA,nXO,nTA,nTX,nZT,
     hc.lok_eq,nTB,q13 hc];
  rw [nLO,nTO,vd hc,hc.lok_eq,nTB] at h1;
  by_cases hi:i < c.k
  . simp only [hi,↓reduceIte,decide_true,Af,nLA,nTA] at h1 ⊢
    revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
     cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
  . simp [hi])
lemma jb {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (rU a b:Nat) (hchild:BF rU (BF (wU c a) (wU c (BE a b)))=c.lok) :
   BE (BY c.lok rU) (k1 c a)=0:=by
 apply nEQ;intro i
 have h1:=congrArg (fun z => z.testBit i) hchild
 rw [nLA,nXO,nTA,nTX,nZT,
    hc.lok_eq,nTB,q13 hc]
 rw [nLO,nLO,nTO,nTO,vd hc,vd hc,
    hc.lok_eq,nTB] at h1
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,decide_true,Af,nLA,nTA] at h1 ⊢
   revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
    cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
 . simp [hi]
lemma wk {m x y:Nat} (hx:BE m x=0) (hy:BE m y=0) :
  BE m (BF x y)=0:=by
 apply nEQ;intro i
 have h1:=congrArg (fun z => z.testBit i) hx
 have h2:=congrArg (fun z => z.testBit i) hy
 simp only [nLA,nLO,nTA,nTO,nZT] at h1 h2 ⊢
 revert h1 h2;cases m.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> decide
lemma zz {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:List (BFn n × Nat)}
   (hcov:∀ u v:Fin n->Bool,f u=false->f v=true->∃ p ∈ ws,p.1 u≠p.1 v) :
   yx c (eW rp c ws)=c.lok:=by
 have h2n:=n2P n
 have hlen:=zl n rp c.shTT
 have hk_le : 2*c.k<=c.shTT:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [q149,hc.lok_eq,nTB]
 by_cases hi:i < c.k
 . simp only [hi,decide_true,lAN]
   obtain ⟨hu,hv⟩:=hc.cov_ok i hi
   obtain ⟨p,hp,hne⟩:=hcov _ _ hu hv
   refine ⟨(eL rp c p.1,p.2),List.mem_map.2 ⟨p,hp,rfl⟩,?_⟩
   rw [vp hc,if_pos hi,qm _ _ (by rw [hlen];omega),
     qm _ _ (by rw [hlen];omega)]
   cases h1:p.1 (q1 n ((aR n rp c).getD i 0)) <;>
    cases h2:p.1 (q1 n ((aR n rp c).getD (c.k+i) 0)) <;> simp_all
 . simp only [hi,decide_false]
   rw [Bool.eq_false_iff];intro h;obtain ⟨q,_,htb⟩:=List.any_eq_true.1 h
   rw [vp hc,if_neg hi] at htb;cases htb
lemma q6 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:List (BFn n × Nat)}
   (hcov:∀ u v:Fin n->Bool,f u=false->f v=true->∃ p ∈ ws,p.1 u=false/\p.1 v=true) :
   v4 c (eW rp c ws)=c.lok:=by
 have h2n:=n2P n
 have hlen:=zl n rp c.shTT
 have hk_le : 2*c.k<=c.shTT:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [q148,hc.lok_eq,nTB]
 by_cases hi:i < c.k
 . simp only [hi,decide_true,lAN]
   obtain ⟨hu,hv⟩:=hc.cov_ok i hi
   obtain ⟨p,hp,hpu,hpv⟩:=hcov _ _ hu hv
   refine ⟨(eL rp c p.1,p.2),List.mem_map.2 ⟨p,hp,rfl⟩,?_⟩
   rw [vd hc,if_pos hi,qm _ _ (by rw [hlen];omega),
    qm _ _ (by rw [hlen];omega),hpu,hpv];rfl
 . simp only [hi,decide_false]
   rw [Bool.eq_false_iff];intro h;obtain ⟨q,_,htb⟩:=List.any_eq_true.1 h
   rw [vd hc,if_neg hi] at htb;cases htb
lemma q112 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (g:BFn n) (i:Nat) :
   z6 (wV0 c (eL rp c g)) i =
    if i < (c.sh1 - c.sh0) / 6 then
     let rows:=aR n rp c
     v6 (g (q1 n (rows.getD (c.sh0+6*i) 0)))
      (g (q1 n (rows.getD (c.sh0+6*i+1) 0)))
      (g (q1 n (rows.getD (c.sh0+6*i+2) 0)))
      (g (q1 n (rows.getD (c.sh0+6*i+3) 0)))
      (g (q1 n (rows.getD (c.sh0+6*i+4) 0)))
      (g (q1 n (rows.getD (c.sh0+6*i+5) 0)))
    else 0:=by
 have h2n:=n2P n
 have hlen:=zl n rp c.shTT
 have hbound:c.sh0+6*((c.sh1 - c.sh0) / 6)<=c.shTT:=by
   have:=hc.sh0_le;have:=hc.sh1_le;have:=hc.p0_dvd;omega
 unfold wV0;rw [hc.m0_eq,yy]
 by_cases hi:i < (c.sh1 - c.sh0) / 6
 . simp only [hi,↓reduceIte]
   have htb:∀ off < 6,(wA0 c (eL rp c g)).testBit (6*i+off) =
     g (q1 n ((aR n rp c).getD (c.sh0+6*i+off) 0)):=by
    intro off hoff;unfold wA0
    rw [nLA,nTA,hc.m0all_eq,nTB]
    simp only [show 6*i+off < 6*((c.sh1 - c.sh0) / 6) by omega,decide_true,bATR]
    change ((eL rp c g) >>> c.sh0).testBit (6*i+off)=_
    rw [nTS,← nAA,qm _ _ (by rw [hlen];omega)]
   rw [show 6*i=6*i+0 by omega,htb 0 (by decide),htb 1 (by decide),htb 2 (by decide),
     htb 3 (by decide),htb 4 (by decide),htb 5 (by decide)]
   simp only [nAZ]
 . simp [hi]
lemma q111 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (g:BFn n) (i:Nat) :
   z6 (wV1 c (eL rp c g)) i =
    if i < (c.shTT - c.sh1) / 6 then
     let rows:=aR n rp c
     zq (g (q1 n (rows.getD (c.sh1+6*i) 0)))
      (g (q1 n (rows.getD (c.sh1+6*i+1) 0)))
      (g (q1 n (rows.getD (c.sh1+6*i+2) 0)))
      (g (q1 n (rows.getD (c.sh1+6*i+3) 0)))
      (g (q1 n (rows.getD (c.sh1+6*i+4) 0)))
      (g (q1 n (rows.getD (c.sh1+6*i+5) 0)))
    else 0:=by
 have h2n:=n2P n
 have hlen:=zl n rp c.shTT
 have hbound:c.sh1+6*((c.shTT - c.sh1) / 6)<=c.shTT:=by
   have:=hc.sh1_le;have:=hc.p1_dvd;omega
 unfold wV1;rw [hc.m1_eq,hc.m12_eq,kh]
 by_cases hi:i < (c.shTT - c.sh1) / 6
 . simp only [hi,↓reduceIte]
   rw [qm _ _ (by rw [hlen];omega),qm _ _ (by rw [hlen];omega),
     qm _ _ (by rw [hlen];omega),qm _ _ (by rw [hlen];omega),
     qm _ _ (by rw [hlen];omega),qm _ _ (by rw [hlen];omega)]
 . simp [hi]
lemma zi {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} {g:BFn n} {tg:Nat} {r:List (BFn n × Nat)}
   (hs:s<=10)
   (htr:TR f s ((g,tg)::r))
   (hlen:((g,tg)::r).length=s+1) :
   qb c (zf c (eW rp c r)) (wV0 c (eL rp c g))=true:=by
 set rows:=aR n rp c
 set m:=(c.sh1 - c.sh0) / 6
 have hsum:Bq (zf c (encWs rows r)) (wV0 c (encL rows g))=zf c (encWs rows ((g,tg)::r)):=by
   simp only [encWs,lMC,zf,lFC,v8];omega
 unfold qb;rw [hsum,hc.a29_0_eq,hc.b5_0_eq]
 have hf_le:∀ (p:Nat × Nat) (i:Nat),z6 (wV0 c p.1) i<=if i < m then 3 else 0:=by
   intro p i;unfold wV0;rw [hc.m0_eq,yy];split;exact yr _ _ _ _ _ _;omega
 have hls:=fun i => q47 (fun p:Nat × Nat => wV0 c p.1) m hf_le (encWs rows ((g,tg)::r)) (by rw [encWs,lLM,hlen];omega) i
 apply ky _ m
 . intro i;have ⟨h1,h2⟩:=hls i
   change z6 ((encWs rows ((g,tg)::r)).foldr (fun p acc => Bq (wV0 c p.1) acc) 0) i<=_
   have hle_e:(encWs rows ((g,tg)::r)).length=s+1:=by rw [encWs,lLM,hlen]
   rw [h1];rw [hle_e] at h2
   by_cases hi:i < m <;> simp only [hi,↓reduceIte] at h2 ⊢ <;> omega
 . intro i hi;have ⟨h1,_⟩:=hls i
   change 3<=z6 ((encWs rows ((g,tg)::r)).foldr (fun p acc => Bq (wV0 c p.1) acc) 0) i
   rw [h1]
   have hmap:((encWs rows ((g,tg)::r)).map fun p => z6 (wV0 c p.1) i) =
     ((g,tg)::r).map fun p =>
      v6 (p.1 (q1 n (rows.getD (c.sh0+6*i) 0)))
       (p.1 (q1 n (rows.getD (c.sh0+6*i+1) 0)))
       (p.1 (q1 n (rows.getD (c.sh0+6*i+2) 0)))
       (p.1 (q1 n (rows.getD (c.sh0+6*i+3) 0)))
       (p.1 (q1 n (rows.getD (c.sh0+6*i+4) 0)))
       (p.1 (q1 n (rows.getD (c.sh0+6*i+5) 0))):=by
    simp only [encWs,lMMp];apply AW
    intro p _;dsimp only [Function.comp];rw [q112 hc p.1 i,if_pos hi]
   rw [hmap]
   obtain ⟨h0,h1',h2',h3',h4',h5'⟩:=hc.p0_ok i hi
   exact kk htr hlen _ _ _ _ _ _ h0 h1' h2' h3' h4' h5'
lemma vt {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:List (BFn n × Nat)} (hlen:ws.length<=11)
   (hsym:∀ r0 r1 r2 r3 r4 r5:Fin n->Bool,
    f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false ->
    3<=(ws.map fun p => zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum) :
   z3 c (va c (eW rp c ws))=true:=by
 set rows:=aR n rp c
 set m:=(c.shTT - c.sh1) / 6
 unfold z3;rw [hc.a29_1_eq,hc.b5_1_eq]
 have hf_le:∀ (p:Nat × Nat) (i:Nat),z6 (wV1 c p.1) i<=if i < m then 3 else 0:=by
   intro p i;unfold wV1;rw [hc.m1_eq,hc.m12_eq,kh];split;exact q52 _ _ _ _ _ _;omega
 have hls:=fun i => q47 (fun p:Nat × Nat => wV1 c p.1) m hf_le (encWs rows ws) (by rw [encWs,lLM];omega) i
 apply ky _ m
 . intro i;have ⟨h1,h2⟩:=hls i
   change z6 ((encWs rows ws).foldr (fun p acc => Bq (wV1 c p.1) acc) 0) i<=_
   have hle_e:(encWs rows ws).length=ws.length:=lLM _
   rw [h1];rw [hle_e] at h2
   by_cases hi:i < m <;> simp only [hi,↓reduceIte] at h2 ⊢ <;> omega
 . intro i hi;have ⟨h1,_⟩:=hls i
   change 3<=z6 ((encWs rows ws).foldr (fun p acc => Bq (wV1 c p.1) acc) 0) i
   rw [h1]
   have hmap:((encWs rows ws).map fun p => z6 (wV1 c p.1) i) =
     ws.map fun p =>
      zq (p.1 (q1 n (rows.getD (c.sh1+6*i) 0)))
       (p.1 (q1 n (rows.getD (c.sh1+6*i+1) 0)))
       (p.1 (q1 n (rows.getD (c.sh1+6*i+2) 0)))
       (p.1 (q1 n (rows.getD (c.sh1+6*i+3) 0)))
       (p.1 (q1 n (rows.getD (c.sh1+6*i+4) 0)))
       (p.1 (q1 n (rows.getD (c.sh1+6*i+5) 0))):=by
    simp only [encWs,lMMp];apply AW
    intro p _;dsimp only [Function.comp];rw [q111 hc p.1 i,if_pos hi]
   rw [hmap]
   obtain ⟨h0,h1',h2',h3',h4',h5'⟩:=hc.p1_ok i hi
   exact hsym _ _ _ _ _ _ h0 h1' h2' h3' h4' h5'
abbrev PN (c:Cfg) (w tg:Nat) (l2:List (Nat × Nat)) (pl2:PList):PList :=
 PList.cons w tg (wi c w) (q63 c w) (k1 c w) (wC c w) (wU c w) (wA0 c w) (wV0 c w) (wV1 c w)
  (yx c l2) (v4 c l2) (zf c l2) (va c l2) pl2
inductive Cn (c:Cfg):PList->List (Nat × Nat)->Prop where
 | nil:Cn c PList.nil []
 | cons (w tg:Nat) (tl:PList) (rest:List (Nat × Nat)) :
  Cn c tl rest ->
  Cn c
   (PN c w tg rest tl)
   ((w,tg)::rest)
lemma q82 (c:Cfg) (ws:List (Nat × Nat)) :
  ∃ pl,kt c ws=(yx c ws,v4 c ws,zf c ws,va c ws,pl)/\Cn c pl ws:=by
 induction ws with
 | nil => exact ⟨PList.nil,rfl,Cn.nil⟩
 | cons p rest ih =>
  rcases p with ⟨w,tg⟩;obtain ⟨tl,htl,hsp⟩:=ih
  refine ⟨_,?_,Cn.cons w tg tl rest hsp⟩;simp only [kt,htl];rfl
lemma Cn.EK {c:Cfg} {pl:PList} {ws:List (Nat × Nat)} (h:Cn c pl ws) :
  EK pl=ws:=by
 induction h with | nil => rfl | cons _ _ _ _ _ ih => exact congrArg _ ih
lemma q84 (c:Cfg) (ws:List (Nat × Nat)) (a ta alo nahi a0 v0a:Nat)
  (pre mid:List (Nat × Nat)) (pmU pmV0:Nat) (pl:PList) :
  we c ws a ta alo nahi a0 v0a pmU pmV0 pl =
   vx c ws (fun _ => true) a ta alo nahi a0 v0a pre pmU pmV0 mid pl:=by
 induction pl generalizing pmU pmV0 mid with
 | nil => rfl
 | cons b tb blo bhi nbhi cb ub b0 v0b v1b postC postU postV0 postV1 post ih =>
  simp only [we,vx]
  have hor :
   (if (ta.beq 2||tb.beq 2)=true then false
    else
      let okOrA:=((c.lok.xor (pmU.lor postU)).land alo).beq 0
      let okOrB:=((c.lok.xor (pmU.lor postU)).land blo).beq 0
      if okOrA=true then
        let w:=a.lor b;let rV0:=pmV0.add postV0;let v0w:=qi c.m0 (a0.lor b0)
        okOrB&&qj c.all1v ws w||!ta.beq 1&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w ||
         !tb.beq 1&&okOrB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w
      else if (okOrB&&!tb.beq 1)=true then
        qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.lor b0))&&qj c.all1v ws (a.lor b)
      else false) =
   (if (ta.beq 2||tb.beq 2)=true then false
    else
      let okOrA:=((c.lok.xor (pmU.lor postU)).land alo).beq 0
      let okOrB:=((c.lok.xor (pmU.lor postU)).land blo).beq 0
      if okOrA=true then
        let w:=a.lor b;let rV0:=pmV0.add postV0;let v0w:=qi c.m0 (a0.lor b0)
        if (okOrB&&qj c.all1v ws w&&true)=true then true
        else if (!ta.beq 1&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w&&true)=true then true
        else !tb.beq 1&&okOrB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w&&true
      else if (okOrB&&!tb.beq 1)=true then
        qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.lor b0))&&qj c.all1v ws (a.lor b)&&true
      else false):=by
   split
   . rfl
   . dsimp only;split
     . cases ((c.lok.xor (pmU.lor postU)).land blo).beq 0 <;> cases qj c.all1v ws (a.lor b) <;>
       cases ta.beq 1 <;> cases tb.beq 1 <;>
       cases qb c ((pmV0.add postV0).add v0a) (qi c.m0 (a0.lor b0)) <;>
       cases qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.lor b0)) <;> rfl
     . split <;> simp
  have hand :
   (if (ta.beq 1||tb.beq 1)=true then false
    else
      let okAndA:=((c.lok.xor (pmU.lor postU)).land nahi).beq 0
      let okAndB:=((c.lok.xor (pmU.lor postU)).land nbhi).beq 0
      if okAndA=true then
        let w:=a.land b;let rV0:=pmV0.add postV0;let v0w:=qi c.m0 (a0.land b0)
        okAndB&&qj c.all1v ws w||ta.beq 0&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w ||
         tb.beq 0&&okAndB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w
      else if (okAndB&&tb.beq 0)=true then
        qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.land b0))&&qj c.all1v ws (a.land b)
      else false) =
   (if (ta.beq 1||tb.beq 1)=true then false
    else
      let okAndA:=((c.lok.xor (pmU.lor postU)).land nahi).beq 0
      let okAndB:=((c.lok.xor (pmU.lor postU)).land nbhi).beq 0
      if okAndA=true then
        let w:=a.land b;let rV0:=pmV0.add postV0;let v0w:=qi c.m0 (a0.land b0)
        if (okAndB&&qj c.all1v ws w&&true)=true then true
        else if (ta.beq 0&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w&&true)=true then true
        else tb.beq 0&&okAndB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w&&true
      else if (okAndB&&tb.beq 0)=true then
        qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.land b0))&&qj c.all1v ws (a.land b)&&true
      else false):=by
   split
   . rfl
   . dsimp only;split
     . cases ((c.lok.xor (pmU.lor postU)).land nbhi).beq 0 <;> cases qj c.all1v ws (a.land b) <;>
       cases ta.beq 0 <;> cases tb.beq 0 <;>
       cases qb c ((pmV0.add postV0).add v0a) (qi c.m0 (a0.land b0)) <;>
       cases qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.land b0)) <;> rfl
     . split <;> simp
  rw [hor,hand,ih ((b,tb)::mid) (BF pmU ub) (Bq pmV0 v0b)]
lemma q140 (c:Cfg) (ws:List (Nat × Nat)) (preU preV0:Nat) (pre:List (Nat × Nat)) (pl:PList) :
  q26 c ws preU preV0 pl=js c ws (fun _ => true) preU preV0 pre pl:=by
 induction pl generalizing preU preV0 pre with
 | nil => rfl
 | cons a ta alo ahi nahi ca ua a0 v0a v1a postC postU postV0 postV1 suf ih =>
  simp only [q26,js,q84 c ws a ta alo nahi a0 v0a pre [] preU preV0 suf]
  split;rfl;exact ih _ _ _
lemma wu (c:Cfg) (s:Nat) (ws:List (Nat × Nat)) :
   Fg c s ws=Ff c s ws (fun _ => true):=by
 unfold Fg Ff
 split
 . rfl
 . cases kt c ws with
   | mk totC r1 => cases r1 with
   | mk totU r2 => cases r2 with
   | mk totV0 r3 => cases r3 with
   | mk totV1 pl =>
    dsimp only
    cases BO (Bq s 2) (q164 ws) with
    | zero => rfl
    | succ d =>
     cases d with
     | zero =>
      cases z3 c totV1
      . simp only [bFT,↓reduceIte];rw [q140 c ws 0 0 []]
      . rfl
     | succ d2 => cases d2 <;> rfl
lemma y8 {α:Type} (x : α) (a b:List α):(x::a++b).Perm (a++x::b) :=
 List.perm_middle.symm
lemma v7 {α:Type} (p:List α) (x : α) (a b:List α) :
  (p++x::a++b).Perm (p++a++x::b):=by
 simpa [lAA] using (lPM (a:=x) (l₁:=a) (l₂:=b)).symm.append_left p
lemma q130 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
  (l1 l2 pre:List (Nat × Nat)) (a ta preU preV0:Nat) (pl:PList)
  (hsp:Cn c pl (l1++(a,ta)::l2))
  (hU:preU=v4 c pre) (hV0:preV0=zf c pre)
  (hstep:∀ pl2,Cn c pl2 l2 ->
   w7 c ws onSurv (v4 c (pre++l1)) (zf c (pre++l1)) (l1.reverse++pre)
    (PN c a ta l2 pl2)=true) :
  w7 c ws onSurv preU preV0 pre pl=true:=by
 induction l1 generalizing pre preU preV0 pl with
 | nil =>
  cases hsp with | cons _ _ tl _ htl => rw [hU,hV0];simpa using hstep tl htl
 | cons x t ih =>
  cases hsp with
  | cons w tg tl _ htl =>
   unfold w7;dsimp only;apply q4
   apply ih ((w,tg)::pre) _ _ tl htl
    (by rw [hU];exact q7 _ _) (by rw [hV0];exact qt _ _)
   intro pl2 hpl2
   have hp:((w,tg)::(pre++t)).Perm (pre++(w,tg)::t):=List.perm_middle.symm
   rw [lCA,y0 c hp,vu c hp]
   simpa [lRC,lAA] using hstep pl2 hpl2
lemma q128 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
  (l1 l2 pre:List (Nat × Nat)) (a ta preC preU preV0 preV1:Nat) (pl:PList)
  (hsp:Cn c pl (l1++(a,ta)::l2))
  (hC:preC=yx c pre) (hU:preU=v4 c pre) (hV0:preV0=zf c pre) (hV1:preV1=va c pre)
  (hstep:∀ pl2,Cn c pl2 l2 ->
   w6 c ws onSurv (yx c (pre++l1)) (v4 c (pre++l1)) (zf c (pre++l1)) (va c (pre++l1)) (l1.reverse++pre)
    (PN c a ta l2 pl2)=true) :
  w6 c ws onSurv preC preU preV0 preV1 pre pl=true:=by
 induction l1 generalizing pre preC preU preV0 preV1 pl with
 | nil =>
  cases hsp with | cons _ _ tl _ htl => rw [hC,hU,hV0,hV1];simpa using hstep tl htl
 | cons x t ih =>
  cases hsp with
  | cons w tg tl _ htl =>
   unfold w6;dsimp only;apply q4
   apply ih ((w,tg)::pre) _ _ _ _ tl htl
    (by rw [hC];exact q7 _ _) (by rw [hU];exact q7 _ _)
    (by rw [hV0];exact qt _ _) (by rw [hV1];exact qt _ _)
   intro pl2 hpl2
   have hp:((w,tg)::(pre++t)).Perm (pre++(w,tg)::t):=List.perm_middle.symm
   rw [lCA,yo c hp,y0 c hp,vu c hp,kz c hp]
   simpa [lRC,lAA] using hstep pl2 hpl2
lemma q126 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
  (l1 l2 pre:List (Nat × Nat)) (a ta preC:Nat) (pl:PList)
  (hsp:Cn c pl (l1++(a,ta)::l2)) (hC:preC=yx c pre)
  (hstep:∀ pl2,Cn c pl2 l2 ->
   w5 c ws onSurv (yx c (pre++l1)) (l1.reverse++pre)
    (PN c a ta l2 pl2)=true) :
  w5 c ws onSurv preC pre pl=true:=by
 induction l1 generalizing pre preC pl with
 | nil => cases hsp with | cons _ _ tl _ htl => rw [hC];simpa using hstep tl htl
 | cons x t ih =>
  cases hsp with
  | cons w tg tl _ htl =>
   unfold w5;dsimp only;apply q4
   apply ih ((w,tg)::pre) _ tl htl (by rw [hC];exact q7 _ _)
   intro pl2 hpl2
   have hp:((w,tg)::(pre++t)).Perm (pre++(w,tg)::t):=List.perm_middle.symm
   rw [lCA,yo c hp]
   simpa [lRC,lAA] using hstep pl2 hpl2
lemma q132 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
  (a ta:Nat) (pre m1 m2 mid:List (Nat × Nat)) (b tb pmU pmV0:Nat) (pl:PList)
  (hsp:Cn c pl (m1++(b,tb)::m2))
  (hU:pmU=v4 c (pre++mid)) (hV0:pmV0=zf c (pre++mid))
  (hstep:∀ pl2,Cn c pl2 m2 ->
   ke c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) pre
    (v4 c (pre++mid++m1)) (zf c (pre++mid++m1)) (m1.reverse++mid)
    (PN c b tb m2 pl2)=true) :
  ke c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) pre pmU pmV0 mid pl=true:=by
 induction m1 generalizing mid pmU pmV0 pl with
 | nil => cases hsp with | cons _ _ tl _ htl => rw [hU,hV0];simpa using hstep tl htl
 | cons x t ih =>
  cases hsp with
  | cons w tg tl _ htl =>
   unfold ke;dsimp only;apply q4;apply q4
   apply ih ((w,tg)::mid) _ _ tl htl
    (by rw [hU,zu,zu,vo,qq,q7 (v4 c mid)])
    (by rw [hV0,zy,zy,k0,y9,qt (zf c mid)])
   intro pl2 hpl2
   have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
    simpa [lAA] using v7 pre (w,tg) mid t
   rw [y0 c hp,vu c hp]
   simpa [lRC,lAA] using hstep pl2 hpl2
lemma q97 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
  (l1 mid l2 pre:List (Nat × Nat)) (a ta b tb preU preV0:Nat) (pl:PList)
  (hsp:Cn c pl (l1++(a,ta)::mid++(b,tb)::l2))
  (hU:preU=v4 c pre) (hV0:preV0=zf c pre)
  (hstep:∀ pl2,Cn c pl2 l2 ->
   ke c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (l1.reverse++pre)
    (v4 c (pre++l1++mid)) (zf c (pre++l1++mid)) mid.reverse
    (PN c b tb l2 pl2)=true) :
  q98 c ws onSurv preU preV0 pre pl=true:=by
 induction l1 generalizing pre preU preV0 pl with
 | nil =>
  cases hsp with
  | cons _ _ tl _ htl =>
   unfold q98;apply q5
   apply q132 c ws onSurv a ta pre mid l2 [] b tb preU preV0 tl htl (by simp [hU]) (by simp [hV0])
   intro pl2 hpl2;simpa using hstep pl2 hpl2
 | cons x t ih =>
  cases hsp with
  | cons w tg tl _ htl =>
   unfold q98;apply q4
   apply ih ((w,tg)::pre) _ _ tl htl
    (by rw [hU];exact q7 _ _) (by rw [hV0];exact qt _ _)
   intro pl2 hpl2
   have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
    simpa [lAA] using y8 (w,tg) pre (t++mid)
   rw [y0 c hp,vu c hp]
   simpa [lRC,lAA] using hstep pl2 hpl2
lemma q105 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
  (a ta:Nat) (pre m1 m2 mid:List (Nat × Nat)) (b tb pmU pmV0:Nat) (pl:PList)
  (hsp:Cn c pl (m1++(b,tb)::m2))
  (hU:pmU=v4 c (pre++mid)) (hV0:pmV0=zf c (pre++mid))
  (hstep:∀ pl2,Cn c pl2 m2 ->
   vx c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (wV0 c a) pre
    (v4 c (pre++mid++m1)) (zf c (pre++mid++m1)) (m1.reverse++mid)
    (PN c b tb m2 pl2)=true) :
  vx c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (wV0 c a) pre pmU pmV0 mid pl=true:=by
 induction m1 generalizing mid pmU pmV0 pl with
 | nil => cases hsp with | cons _ _ tl _ htl => rw [hU,hV0];simpa using hstep tl htl
 | cons x t ih =>
  cases hsp with
  | cons w tg tl _ htl =>
   unfold vx;dsimp only;apply q4;apply q4
   apply ih ((w,tg)::mid) _ _ tl htl
    (by rw [hU,zu,zu,vo,qq,q7 (v4 c mid)])
    (by rw [hV0,zy,zy,k0,y9,qt (zf c mid)])
   intro pl2 hpl2
   have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
    simpa [lAA] using v7 pre (w,tg) mid t
   rw [y0 c hp,vu c hp]
   simpa [lRC,lAA] using hstep pl2 hpl2
lemma q65 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
  (l1 mid l2 pre:List (Nat × Nat)) (a ta b tb preU preV0:Nat) (pl:PList)
  (hsp:Cn c pl (l1++(a,ta)::mid++(b,tb)::l2))
  (hU:preU=v4 c pre) (hV0:preV0=zf c pre)
  (hstep:∀ pl2,Cn c pl2 l2 ->
   vx c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (wV0 c a) (l1.reverse++pre)
    (v4 c (pre++l1++mid)) (zf c (pre++l1++mid)) mid.reverse
    (PN c b tb l2 pl2)=true) :
  js c ws onSurv preU preV0 pre pl=true:=by
 induction l1 generalizing pre preU preV0 pl with
 | nil =>
  cases hsp with
  | cons _ _ tl _ htl =>
   unfold js;apply q5
   apply q105 c ws onSurv a ta pre mid l2 [] b tb preU preV0 tl htl (by simp [hU]) (by simp [hV0])
   intro pl2 hpl2;simpa using hstep pl2 hpl2
 | cons x t ih =>
  cases hsp with
  | cons w tg tl _ htl =>
   unfold js;apply q4
   apply ih ((w,tg)::pre) _ _ tl htl
    (by rw [hU];exact q7 _ _) (by rw [hV0];exact qt _ _)
   intro pl2 hpl2
   have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
    simpa [lAA] using y8 (w,tg) pre (t++mid)
   rw [y0 c hp,vu c hp]
   simpa [lRC,lAA] using hstep pl2 hpl2
lemma q131 (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (onSurv:List (Nat × Nat)->Bool)
  (a ta:Nat) (pre m1 m2 mid:List (Nat × Nat)) (b tb pmC pmU pmV0 pmV1:Nat) (pl:PList)
  (hsp:Cn c pl (m1++(b,tb)::m2))
  (hC:pmC=yx c (pre++mid)) (hU:pmU=v4 c (pre++mid))
  (hV0:pmV0=zf c (pre++mid)) (hV1:pmV1=va c (pre++mid))
  (hstep:∀ pl2,Cn c pl2 m2 ->
   kd c ws hasUp onSurv a ta (wi c a) (q63 c a) (k1 c a) (wA0 c a) (wV0 c a) pre
    (yx c (pre++mid++m1)) (v4 c (pre++mid++m1)) (zf c (pre++mid++m1)) (va c (pre++mid++m1)) (m1.reverse++mid)
    (PN c b tb m2 pl2)=true) :
  kd c ws hasUp onSurv a ta (wi c a) (q63 c a) (k1 c a) (wA0 c a) (wV0 c a) pre pmC pmU pmV0 pmV1 mid pl=true:=by
 induction m1 generalizing mid pmC pmU pmV0 pmV1 pl with
 | nil => cases hsp with | cons _ _ tl _ htl => rw [hC,hU,hV0,hV1];simpa using hstep tl htl
 | cons x t ih =>
  cases hsp with
  | cons w tg tl _ htl =>
   unfold kd;dsimp only;apply q4;apply q4
   apply ih ((w,tg)::mid) _ _ _ _ tl htl
    (by rw [hC,vc,vc,yp,qq,q7 (yx c mid)])
    (by rw [hU,zu,zu,vo,qq,q7 (v4 c mid)])
    (by rw [hV0,zy,zy,k0,y9,qt (zf c mid)])
    (by rw [hV1,y6,y6,w1,y9,qt (va c mid)])
   intro pl2 hpl2
   have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
    simpa [lAA] using v7 pre (w,tg) mid t
   rw [yo c hp,y0 c hp,vu c hp,kz c hp]
   simpa [lRC,lAA] using hstep pl2 hpl2
lemma q95 (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (onSurv:List (Nat × Nat)->Bool)
  (l1 mid l2 pre:List (Nat × Nat)) (a ta b tb preC preU preV0 preV1:Nat) (pl:PList)
  (hsp:Cn c pl (l1++(a,ta)::mid++(b,tb)::l2))
  (hC:preC=yx c pre) (hU:preU=v4 c pre) (hV0:preV0=zf c pre) (hV1:preV1=va c pre)
  (hstep:∀ pl2,Cn c pl2 l2 ->
   kd c ws hasUp onSurv a ta (wi c a) (q63 c a) (k1 c a) (wA0 c a) (wV0 c a) (l1.reverse++pre)
    (yx c (pre++l1++mid)) (v4 c (pre++l1++mid)) (zf c (pre++l1++mid)) (va c (pre++l1++mid)) mid.reverse
    (PN c b tb l2 pl2)=true) :
  q96 c ws hasUp onSurv preC preU preV0 preV1 pre pl=true:=by
 induction l1 generalizing pre preC preU preV0 preV1 pl with
 | nil =>
  cases hsp with
  | cons _ _ tl _ htl =>
   unfold q96;apply q5
   apply q131 c ws hasUp onSurv a ta pre mid l2 [] b tb preC preU preV0 preV1 tl htl
    (by simp [hC]) (by simp [hU]) (by simp [hV0]) (by simp [hV1])
   intro pl2 hpl2;simpa using hstep pl2 hpl2
 | cons x t ih =>
  cases hsp with
  | cons w tg tl _ htl =>
   unfold q96;apply q4
   apply ih ((w,tg)::pre) _ _ _ _ tl htl
    (by rw [hC];exact q7 _ _) (by rw [hU];exact q7 _ _)
    (by rw [hV0];exact qt _ _) (by rw [hV1];exact qt _ _)
   intro pl2 hpl2
   have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
    simpa [lAA] using y8 (w,tg) pre (t++mid)
   rw [yo c hp,y0 c hp,vu c hp,kz c hp]
   simpa [lRC,lAA] using hstep pl2 hpl2
lemma q129 (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (totV0:Nat) (onSurv:List (Nat × Nat)->Bool)
  (a ta:Nat) (pre m1 m2 mid:List (Nat × Nat)) (b tb pmC pmU pmV1:Nat) (pl:PList)
  (hsp:Cn c pl (m1++(b,tb)::m2))
  (hC:pmC=yx c (pre++mid)) (hU:pmU=v4 c (pre++mid)) (hV1:pmV1=va c (pre++mid))
  (hstep:∀ pl2,Cn c pl2 m2 ->
   kc c ws hasUp totV0 onSurv a ta (wi c a) (q63 c a) (k1 c a) (wC c a) (wA0 c a) (wV1 c a) pre
    (yx c (pre++mid++m1)) (v4 c (pre++mid++m1)) (va c (pre++mid++m1)) (m1.reverse++mid)
    (PN c b tb m2 pl2)=true) :
  kc c ws hasUp totV0 onSurv a ta (wi c a) (q63 c a) (k1 c a) (wC c a) (wA0 c a) (wV1 c a) pre pmC pmU pmV1 mid pl=true:=by
 induction m1 generalizing mid pmC pmU pmV1 pl with
 | nil => cases hsp with | cons _ _ tl _ htl => rw [hC,hU,hV1];simpa using hstep tl htl
 | cons x t ih =>
  cases hsp with
  | cons w tg tl _ htl =>
   unfold kc;dsimp only;apply q4;apply q4
   apply ih ((w,tg)::mid) _ _ _ tl htl
    (by rw [hC,vc,vc,yp,qq,q7 (yx c mid)])
    (by rw [hU,zu,zu,vo,qq,q7 (v4 c mid)])
    (by rw [hV1,y6,y6,w1,y9,qt (va c mid)])
   intro pl2 hpl2
   have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
    simpa [lAA] using v7 pre (w,tg) mid t
   rw [yo c hp,y0 c hp,kz c hp]
   simpa [lRC,lAA] using hstep pl2 hpl2
lemma q93 (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (totV0:Nat) (onSurv:List (Nat × Nat)->Bool)
  (l1 mid l2 pre:List (Nat × Nat)) (a ta b tb preC preU preV1:Nat) (pl:PList)
  (hsp:Cn c pl (l1++(a,ta)::mid++(b,tb)::l2))
  (hC:preC=yx c pre) (hU:preU=v4 c pre) (hV1:preV1=va c pre)
  (hstep:∀ pl2,Cn c pl2 l2 ->
   kc c ws hasUp totV0 onSurv a ta (wi c a) (q63 c a) (k1 c a) (wC c a) (wA0 c a) (wV1 c a) (l1.reverse++pre)
    (yx c (pre++l1++mid)) (v4 c (pre++l1++mid)) (va c (pre++l1++mid)) mid.reverse
    (PN c b tb l2 pl2)=true) :
  q94 c ws hasUp totV0 onSurv preC preU preV1 pre pl=true:=by
 induction l1 generalizing pre preC preU preV1 pl with
 | nil =>
  cases hsp with
  | cons _ _ tl _ htl =>
   unfold q94;apply q5
   apply q129 c ws hasUp totV0 onSurv a ta pre mid l2 [] b tb preC preU preV1 tl htl
    (by simp [hC]) (by simp [hU]) (by simp [hV1])
   intro pl2 hpl2;simpa using hstep pl2 hpl2
 | cons x t ih =>
  cases hsp with
  | cons w tg tl _ htl =>
   unfold q94;apply q4
   apply ih ((w,tg)::pre) _ _ _ tl htl
    (by rw [hC];exact q7 _ _) (by rw [hU];exact q7 _ _)
    (by rw [hV1];exact qt _ _)
   intro pl2 hpl2
   have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
    simpa [lAA] using y8 (w,tg) pre (t++mid)
   rw [yo c hp,y0 c hp,kz c hp]
   simpa [lRC,lAA] using hstep pl2 hpl2
lemma q127 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
  (a ta:Nat) (pre m1 m2 mid:List (Nat × Nat)) (b tb pmC:Nat) (pl:PList)
  (hsp:Cn c pl (m1++(b,tb)::m2)) (hC:pmC=yx c (pre++mid))
  (hstep:∀ pl2,Cn c pl2 m2 ->
   k9 c ws onSurv a ta (wi c a) (q63 c a) (wC c a) pre
    (yx c (pre++mid++m1)) (m1.reverse++mid)
    (PN c b tb m2 pl2)=true) :
  k9 c ws onSurv a ta (wi c a) (q63 c a) (wC c a) pre pmC mid pl=true:=by
 induction m1 generalizing mid pmC pl with
 | nil => cases hsp with | cons _ _ tl _ htl => rw [hC];simpa using hstep tl htl
 | cons x t ih =>
  cases hsp with
  | cons w tg tl _ htl =>
   unfold k9;dsimp only;apply q4;apply q4
   apply ih ((w,tg)::mid) _ tl htl
    (by rw [hC,vc,vc,yp,qq,q7 (yx c mid)])
   intro pl2 hpl2
   have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
    simpa [lAA] using v7 pre (w,tg) mid t
   rw [yo c hp]
   simpa [lRC,lAA] using hstep pl2 hpl2
lemma q91 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
  (l1 mid l2 pre:List (Nat × Nat)) (a ta b tb preC:Nat) (pl:PList)
  (hsp:Cn c pl (l1++(a,ta)::mid++(b,tb)::l2)) (hC:preC=yx c pre)
  (hstep:∀ pl2,Cn c pl2 l2 ->
   k9 c ws onSurv a ta (wi c a) (q63 c a) (wC c a) (l1.reverse++pre)
    (yx c (pre++l1++mid)) mid.reverse
    (PN c b tb l2 pl2)=true) :
  q92 c ws onSurv preC pre pl=true:=by
 induction l1 generalizing pre preC pl with
 | nil =>
  cases hsp with
  | cons _ _ tl _ htl =>
   unfold q92;apply q5
   apply q127 c ws onSurv a ta pre mid l2 [] b tb preC tl htl (by simp [hC])
   intro pl2 hpl2;simpa using hstep pl2 hpl2
 | cons x t ih =>
  cases hsp with
  | cons w tg tl _ htl =>
   unfold q92;apply q4
   apply ih ((w,tg)::pre) _ tl htl (by rw [hC];exact q7 _ _)
   intro pl2 hpl2
   have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
    simpa [lAA] using y8 (w,tg) pre (t++mid)
   rw [yo c hp]
   simpa [lRC,lAA] using hstep pl2 hpl2
lemma q81 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:List (BFn n × Nat)}
   (htr:TR f 1 ws) :
   j6 c (eW rp c ws)=true:=by
 set rows:=aR n rp c
 have hlen_rows:=zl n rp c.shTT
 rcases htr.inv_succ with
   ⟨a,ta,r,save,hperm,_,_,_,_,_,_,_,hsub⟩ |
   ⟨a,ta,b,tb,r,ka,kb,hperm,_,_,_,_,_,_,_,_,_,hsub⟩ |
   ⟨a,ta,b,tb,r,ka,kb,hperm,_,_,_,_,_,_,_,_,_,hsub⟩
 . obtain ⟨tg,heq⟩:=hsub.inv_zero
   cases save <;> simp only [qk,List.cons.injEq,Prod.mk.injEq,bFT,↓reduceIte] at heq
   . obtain ⟨⟨hinv,_⟩,rfl⟩:=heq
     rw [List.perm_singleton.1 hperm];simp only [encWs,lMC,AZ,j6,Bv]
     rw [← qv hc,hinv,hc.goalv_eq]
   . cases heq.2
 . obtain ⟨tg,heq⟩:=hsub.inv_zero
   cases ka <;> cases kb <;> simp only [qk,List.cons.injEq,Prod.mk.injEq,bFT,↓reduceIte] at heq
   . obtain ⟨⟨hj,_⟩,rfl⟩:=heq
     rcases List.perm_pair.1 hperm with rfl | rfl <;>
       simp only [encWs,lMC,AZ,j6,bOT,Bv]
     . left;rw [← qc,hj,hc.goalv_eq]
     . left;rw [q7,← qc,hj,hc.goalv_eq]
   all_goals cases heq.2
 . obtain ⟨tg,heq⟩:=hsub.inv_zero
   cases ka <;> cases kb <;> simp only [qk,List.cons.injEq,Prod.mk.injEq,bFT,↓reduceIte] at heq
   . obtain ⟨⟨hm,_⟩,rfl⟩:=heq
     rcases List.perm_pair.1 hperm with rfl | rfl <;>
       simp only [encWs,lMC,AZ,j6,bOT,Bv]
     . right;rw [← q9,hm,hc.goalv_eq]
     . right;rw [q108,← q9,hm,hc.goalv_eq]
   all_goals cases heq.2
lemma jc {α:Type} {a w : α} {ta:Nat} {r:List (α × Nat)} {save:Bool}
   (h:Cf ((a,ta)::r)):Cf ((w,if ta=3 then 2 else 0)::qk save (a,0) r):=by
 intro p hp
 rcases List.mem_cons.1 hp with rfl | hp2
 . dsimp only;split <;> omega
 . rcases (z4 _ _ _ _).1 hp2 with ⟨_,rfl⟩ | hp3
   . dsimp only;omega
   . exact h p (Bc _ hp3)
lemma k5 {α:Type} {a b w : α} {ta tb:Nat} {r:List (α × Nat)} {ka kb:Bool}
   (h:Cf ((a,ta)::(b,tb)::r)) :
   Cf ((w,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)):=by
 intro p hp
 rcases List.mem_cons.1 hp with rfl | hp2
 . dsimp only;omega
 . rcases (z4 _ _ _ _).1 hp2 with ⟨_,rfl⟩ | hp3
   . dsimp only;split <;> omega
   . rcases (z4 _ _ _ _).1 hp3 with ⟨_,rfl⟩ | hp4
     . dsimp only;split <;> omega
     . exact h p (Bc _ (Bc _ hp4))
lemma yw {α:Type} {a b w : α} {ta tb:Nat} {r:List (α × Nat)} {ka kb:Bool}
   (h:Cf ((a,ta)::(b,tb)::r)) :
   Cf ((w,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)):=by
 intro p hp
 rcases List.mem_cons.1 hp with rfl | hp2
 . dsimp only;split <;> omega
 . rcases (z4 _ _ _ _).1 hp2 with ⟨_,rfl⟩ | hp3
   . dsimp only;omega
   . rcases (z4 _ _ _ _).1 hp3 with ⟨_,rfl⟩ | hp4
     . dsimp only;omega
     . exact h p (Bc _ (Bc _ hp4))
lemma kv {n:Nat} (a b:BFn n):joinF a b=joinF b a:=by funext x;simp [joinF,Ac]
lemma ku {n:Nat} (a b:BFn n):meetF a b=meetF b a:=by funext x;simp [meetF,Azz]
lemma q137 {α:Type} (ka kb:Bool) (a b : α) (r:List α) :
   (qk ka a (qk kb b r)).Perm (qk kb b (qk ka a r)):=by
 cases ka <;> cases kb <;> simp only [qk,bFT,↓reduceIte]
 . exact lPR _
 . exact lPR _
 . exact lPR _
 . exact List.Perm.swap _ _ _
lemma ql {α:Type} (l1 mid l2:List α) (a b : α) :
  (l1++a::mid++b::l2).Perm (a::b::(l1++mid++l2)):=by
 have h1:(l1++a::(mid++b::l2)).Perm (a::(l1++mid++b::l2)):=by
  simpa [lAA] using (lPM (a:=a) (l₁:=l1) (l₂:=mid++b::l2))
 have h2:(l1++mid++b::l2).Perm (b::(l1++mid++l2)) :=
  lPM (a:=b) (l₁:=l1++mid) (l₂:=l2)
 simpa [lAA] using h1.trans (lPC a h2)
lemma q135 (a b d:Nat):BF (BF d b) a=BF a (BF b d):=by
 rw [q7 _ a,q7 d b]
lemma jq {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {s:Nat} {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
  (h:TR f s ((joinF a b,t)::r)) :
  BF (yx c (eW rp c r))
   (BY (BF (wi c (eL rp c a)) (wi c (eL rp c b)))
    (BF (q63 c (eL rp c a)) (q63 c (eL rp c b))))=c.lok:=by
 have h0:=zz hc (yd h)
 simp only [qy,yp,qc,q169 hc] at h0
 rw [q7];exact h0
lemma wq {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {s:Nat} {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
  (h:TR f s ((meetF a b,t)::r)) :
  BF (yx c (eW rp c r))
   (BY (BE (wi c (eL rp c a)) (wi c (eL rp c b)))
    (BE (q63 c (eL rp c a)) (q63 c (eL rp c b))))=c.lok:=by
 have h0:=zz hc (yd h)
 simp only [qy,yp,q9,q121 hc] at h0
 rw [q7];exact h0
lemma zx {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {s:Nat} {w x:BFn n} {tw tx:Nat} {r:List (BFn n × Nat)}
  (h:TR f s ((w,tw)::(x,tx)::r)) :
  BF (BF (yx c (eW rp c r)) (wC c (eL rp c x)))
   (wC c (eL rp c w))=c.lok:=by
 have h0:=zz hc (yd h)
 simp only [qy,yp] at h0
 rw [q135];exact h0
lemma zp {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {a b:BFn n} {t1 t2:Nat} {r:List (BFn n × Nat)}
  (h:∀ u v,f u=false->f v=true->∃ p ∈ (joinF a b,t1)::(a,t2)::r,p.1 u=false/\p.1 v=true) :
  BE (BY c.lok (v4 c (eW rp c r))) (wi c (eL rp c a))=0:=by
 apply q10 hc _ _ (eL rp c b)
 have h0:=q6 hc h
 simp only [qy,vo,qc] at h0
 rw [q7 (v4 c _),q7 (wU c (encL _ a)),qq];exact h0
lemma zn {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {a b:BFn n} {t1 t2:Nat} {r:List (BFn n × Nat)}
  (h:∀ u v,f u=false->f v=true->∃ p ∈ (meetF a b,t1)::(a,t2)::r,p.1 u=false/\p.1 v=true) :
  BE (BY c.lok (v4 c (eW rp c r))) (k1 c (eL rp c a))=0:=by
 apply jb hc _ _ (eL rp c b)
 have h0:=q6 hc h
 simp only [qy,vo,q9] at h0
 rw [q7 (v4 c _),q7 (wU c (encL _ a)),qq];exact h0
lemma yj {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {w x:BFn n} {tw tx:Nat} {r:List (BFn n × Nat)} (hlen:((w,tw)::(x,tx)::r).length<=11)
  (hsym:∀ r0 r1 r2 r3 r4 r5:Fin n->Bool,
   f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false ->
   3<=(((w,tw)::(x,tx)::r).map fun p => zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum) :
  z3 c (Bq (Bq (va c (eW rp c r)) (wV1 c (eL rp c x)))
   (yg c.sh1 c.m1 c.m12 (eL rp c w)))=true:=by
 have h1:=vt hc hlen hsym
 simp only [qy,w1] at h1
 have heq:Bq (Bq (va c (eW rp c r)) (wV1 c (eL rp c x)))
   (wV1 c (eL rp c w)) =
   Bq (wV1 c (eL rp c w))
    (Bq (wV1 c (eL rp c x)) (va c (eW rp c r))):=by
  simp only [v8];omega
 rw [show yg c.sh1 c.m1 c.m12 (eL rp c w)=wV1 c (eL rp c w) from rfl,heq]
 exact h1
lemma k2 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
  (h:∀ u v,f u=false->f v=true->∃ p ∈ (joinF a b,t)::r,p.1 u=false/\p.1 v=true) :
  BF (v4 c (eW rp c r)) (wU c (BF (eL rp c a) (eL rp c b)))=c.lok:=by
 have h0:=q6 hc h
 simp only [qy,vo,qc] at h0;rw [q7];exact h0
lemma yt {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
  (h:∀ u v,f u=false->f v=true->∃ p ∈ (meetF a b,t)::r,p.1 u=false/\p.1 v=true) :
  BF (v4 c (eW rp c r)) (wU c (BE (eL rp c a) (eL rp c b)))=c.lok:=by
 have h0:=q6 hc h
 simp only [qy,vo,q9] at h0;rw [q7];exact h0
lemma kr {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {s:Nat} (hs:s<=10) {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
  (htr:TR f s ((joinF a b,t)::r))
  (hlen:((joinF a b,t)::r).length=s+1) :
  qb c (zf c (eW rp c r)) (qi c.m0 (BF (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr hlen
 unfold wV0 at h0;rw [q41,q198] at h0;exact h0
lemma k8 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {s:Nat} (hs:s<=10) {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
  (htr:TR f s ((meetF a b,t)::r))
  (hlen:((meetF a b,t)::r).length=s+1) :
  qb c (zf c (eW rp c r)) (qi c.m0 (BE (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr hlen
 unfold wV0 at h0;rw [q40,q171] at h0;exact h0
lemma vq {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {s:Nat} (hs:s<=10) {a b x:BFn n} {t tx:Nat} {r:List (BFn n × Nat)}
  (htr:TR f s ((joinF a b,t)::(x,tx)::r))
  (hlen:((joinF a b,t)::(x,tx)::r).length=s+1) :
  qb c (Bq (zf c (eW rp c r)) (wV0 c (eL rp c x)))
   (qi c.m0 (BF (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr hlen
 simp only [qy,k0] at h0
 rw [qt] at h0;unfold wV0 at h0;rw [q41,q198] at h0;exact h0
lemma vf {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {s:Nat} (hs:s<=10) {a b x:BFn n} {t tx:Nat} {r:List (BFn n × Nat)}
  (htr:TR f s ((meetF a b,t)::(x,tx)::r))
  (hlen:((meetF a b,t)::(x,tx)::r).length=s+1) :
  qb c (Bq (zf c (eW rp c r)) (wV0 c (eL rp c x)))
   (qi c.m0 (BE (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr hlen
 simp only [qy,k0] at h0
 rw [qt] at h0;unfold wV0 at h0;rw [q40,q171] at h0;exact h0
lemma q16 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {s:Nat} (hs:s<=10) {a:BFn n} {t:Nat} {r:List (BFn n × Nat)}
  (htr:TR f s ((invF a,t)::r))
  (hlen:((invF a,t)::r).length=s+1) :
  qb c (zf c (eW rp c r)) (qi c.m0 (BY (wA0 c (eL rp c a)) c.m0all))=true:=by
 have h0:=zi hc hs htr hlen
 unfold wV0 at h0;rw [qv hc,q170 hc] at h0;exact h0
lemma q15 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {s:Nat} (hs:s<=10) {a:BFn n} {t tx:Nat} {r:List (BFn n × Nat)}
  (htr:TR f s ((invF a,t)::(a,tx)::r))
  (hlen:((invF a,t)::(a,tx)::r).length=s+1) :
  qb c (Bq (zf c (eW rp c r)) (wV0 c (eL rp c a)))
   (qi c.m0 (BY (wA0 c (eL rp c a)) c.m0all))=true:=by
 have h0:=zi hc hs htr hlen
 simp only [qy,k0] at h0
 rw [qt] at h0;unfold wV0 at h0;rw [qv hc,q170 hc] at h0;exact h0
lemma jf {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {w:BFn n} {t:Nat} {r:List (BFn n × Nat)} (hlen:((w,t)::r).length<=11)
  (hsym:∀ r0 r1 r2 r3 r4 r5:Fin n->Bool,f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false ->
   3<=(((w,t)::r).map fun p => zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum) :
  z3 c (Bq (va c (eW rp c r)) (yg c.sh1 c.m1 c.m12 (eL rp c w)))=true:=by
 have h0:=vt hc hlen hsym
 simp only [qy,w1] at h0;rw [qt] at h0;exact h0
lemma q17 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {s:Nat} (hs:s<=10) {ws_b:List (BFn n × Nat)}
  (htags:Cf ws_b)
  (htr:TR f (s+1) ws_b)
  (onSurv:List (Nat × Nat)->Bool)
  (hon:∀ zs_b,Cf zs_b ->
   TR f s zs_b ->
   onSurv (eW rp c zs_b)=true) :
  Ff c s (eW rp c ws_b) onSurv=true:=by
 cases s with
 | zero => unfold Ff;simp only [q0,↓reduceIte];exact q81 hc htr
 | succ s' =>
  have hs_nz:Bu (s'+1) 0=false:=q2 (Nat.succ_ne_zero s')
  unfold Ff;simp only [hs_nz,bFT,↓reduceIte]
  obtain ⟨pl,hprep,hsp⟩:=q82 c (eW rp c ws_b)
  rw [hprep];dsimp only;rw [q187,show (eW rp c ws_b).length=ws_b.length from lLM _]
  have hws_len_le:ws_b.length<=s'+3:=htr.len_le
  have hun_split:∀ {a ta r save},ws_b.Perm ((a,ta)::r) ->
     ta≠1->ta≠2->(ta=3->save=false) ->
     invF a≠(fun _ => false)->invF a≠(fun _ => true)->invF a≠a->(∀ x ∈ r,x.1≠invF a) ->
     TR f (s'+1) ((invF a,if ta=3 then 2 else 0)::qk save (a,0) r) ->
     ∃ l1 l2,ws_b=l1++(a,ta)::l2/\(save=true->ta=0) /\
       qj c.all1v (eW rp c ws_b) (eL rp c (invF a))=true /\
       Cf ((invF a,if ta=3 then 2 else 0)::qk save (a,0) (l1++l2)) /\
       TR f (s'+1)
         ((invF a,if ta=3 then 2 else 0)::qk save (a,0) (l1++l2)):=by
   intro a ta r save hp h1 h2 h3 h0 h1' hna hnr hsub
   have hvw:=jo hc ws_b (invF a) h0 h1' fun p hpm => by
     rcases List.mem_cons.1 (hp.subset hpm) with rfl | hpm2;exact hna.symm;exact hnr p hpm2
   have htags':=htags.perm hp
   have hta_le:ta<=3:=htags' (a,ta) (by simp)
   have hsave0:save=true->ta=0:=fun hst => by
     have hne3:ta≠3:=fun e => by rw [h3 e] at hst;cases hst
     omega
   obtain ⟨l1,l2,hws,hrp⟩:=q68 hp
   have hkp:((invF a,if ta=3 then 2 else 0)::qk save (a,0) r).Perm
       ((invF a,if ta=3 then 2 else 0)::qk save (a,0) (l1++l2)) :=
     lPC _ (by cases save <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _)
   exact ⟨l1,l2,hws,hsave0,hvw,(jc htags').perm hkp,CA.perm hkp hsub⟩
  have hor_split:∀ {a ta b tb r ka kb},ws_b.Perm ((a,ta)::(b,tb)::r) ->
     ta≠2->tb≠2->(ta=1->ka=false)->(tb=1->kb=false) ->
     joinF a b≠(fun _ => false)->joinF a b≠(fun _ => true)->joinF a b≠a->joinF a b≠b->(∀ x ∈ r,x.1≠joinF a b) ->
     TR f (s'+1)
       ((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)) ->
     ∃ l1 mid l2 a' ta' b' tb' ka' kb',ws_b=l1++(a',ta')::mid++(b',tb')::l2 /\
       ta'≠2/\tb'≠2/\(ta'=1->ka'=false)/\(tb'=1->kb'=false) /\
       qj c.all1v (eW rp c ws_b) (eL rp c (joinF a' b'))=true /\
       Cf ((joinF a' b',0)::qk ka' (a',if ta'=3 then 1 else 0) (qk kb' (b',if tb'=3 then 1 else 0) (l1++mid++l2))) /\
       TR f (s'+1)
         ((joinF a' b',0)::qk ka' (a',if ta'=3 then 1 else 0) (qk kb' (b',if tb'=3 then 1 else 0) (l1++mid++l2))):=by
   intro a ta b tb r ka kb hp hta htb hka hkb h0 h1 hna hnb hnr hsub
   have hvw:=jo hc ws_b (joinF a b) h0 h1 fun p hpm => by
     rcases List.mem_cons.1 (hp.subset hpm) with rfl | hpm2;exact hna.symm
     rcases List.mem_cons.1 hpm2 with rfl | hpm3;exact hnb.symm;exact hnr p hpm3
   have htags':=htags.perm hp
   rcases q67 hp with ⟨l1,mid,l2,hws,hrp⟩ | ⟨l1,mid,l2,hws,hrp⟩
   . have hkp:((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).Perm
         ((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) (l1++mid++l2))) :=
       lPC _ (by cases ka <;> cases kb <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _)
     exact ⟨l1,mid,l2,a,ta,b,tb,ka,kb,hws,hta,htb,hka,hkb,hvw,(k5 htags').perm hkp,CA.perm hkp hsub⟩
   . have hkp:((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).Perm
         ((joinF b a,0)::qk kb (b,if tb=3 then 1 else 0) (qk ka (a,if ta=3 then 1 else 0) (l1++mid++l2))):=by
       rw [kv b a];apply lPC;refine (q137 ka kb _ _ r).trans ?_
       cases kb <;> cases ka <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _
     rw [kv a b] at hvw
     exact ⟨l1,mid,l2,b,tb,a,ta,kb,ka,hws,htb,hta,hkb,hka,hvw,(k5 htags').perm hkp,CA.perm hkp hsub⟩
  have hand_split:∀ {a ta b tb r ka kb},ws_b.Perm ((a,ta)::(b,tb)::r) ->
     ta≠1->tb≠1->(ta≠0->ka=false)->(tb≠0->kb=false) ->
     meetF a b≠(fun _ => false)->meetF a b≠(fun _ => true)->meetF a b≠a->meetF a b≠b->(∀ x ∈ r,x.1≠meetF a b) ->
     TR f (s'+1)
       ((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)) ->
     ∃ l1 mid l2 a' ta' b' tb' ka' kb',ws_b=l1++(a',ta')::mid++(b',tb')::l2 /\
       ta'≠1/\tb'≠1/\(ta'≠0->ka'=false)/\(tb'≠0->kb'=false) /\
       qj c.all1v (eW rp c ws_b) (eL rp c (meetF a' b'))=true /\
       Cf ((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::qk ka' (a',0) (qk kb' (b',0) (l1++mid++l2))) /\
       TR f (s'+1)
         ((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::qk ka' (a',0) (qk kb' (b',0) (l1++mid++l2))):=by
   intro a ta b tb r ka kb hp hta htb hka hkb h0 h1 hna hnb hnr hsub
   have hvw:=jo hc ws_b (meetF a b) h0 h1 fun p hpm => by
     rcases List.mem_cons.1 (hp.subset hpm) with rfl | hpm2;exact hna.symm
     rcases List.mem_cons.1 hpm2 with rfl | hpm3;exact hnb.symm;exact hnr p hpm3
   have htags':=htags.perm hp
   rcases q67 hp with ⟨l1,mid,l2,hws,hrp⟩ | ⟨l1,mid,l2,hws,hrp⟩
   . have hkp:((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).Perm
         ((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) (l1++mid++l2))) :=
       lPC _ (by cases ka <;> cases kb <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _)
     exact ⟨l1,mid,l2,a,ta,b,tb,ka,kb,hws,hta,htb,hka,hkb,hvw,(yw htags').perm hkp,CA.perm hkp hsub⟩
   . have hkp:((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).Perm
         ((meetF b a,if tb=3\/ta=3 then 1 else 0)::qk kb (b,0) (qk ka (a,0) (l1++mid++l2))):=by
       have hcond:(if tb=3\/ta=3 then 1 else 0)=(if ta=3\/tb=3 then 1 else 0):=by
         by_cases h1:ta=3 <;> by_cases h2:tb=3 <;> simp [h1,h2]
       rw [ku b a,hcond]
       apply lPC;refine (q137 ka kb _ _ r).trans ?_
       cases kb <;> cases ka <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _
     rw [ku a b] at hvw
     exact ⟨l1,mid,l2,b,tb,a,ta,kb,ka,hws,htb,hta,hkb,hka,hvw,(yw htags').perm hkp,CA.perm hkp hsub⟩
  have hacc_rest:∀ (l1 mid l2:List (BFn n × Nat)),
     BF (yx c ([]++eW rp c l1++eW rp c mid)) (yx c (eW rp c l2))=yx c (eW rp c (l1++mid++l2)) /\
     BF (v4 c ([]++eW rp c l1++eW rp c mid)) (v4 c (eW rp c l2))=v4 c (eW rp c (l1++mid++l2)) /\
     Bq (zf c ([]++eW rp c l1++eW rp c mid)) (zf c (eW rp c l2))=zf c (eW rp c (l1++mid++l2)) /\
     Bq (va c ([]++eW rp c l1++eW rp c mid)) (va c (eW rp c l2))=va c (eW rp c (l1++mid++l2)) /\
     qx ((eW rp c l1).reverse++[]) (qx (eW rp c mid).reverse (eW rp c l2))=eW rp c (l1++mid++l2):=by
   intro l1 mid l2
   refine ⟨?_,?_,?_,?_,?_⟩
   . rw [← vc];simp [encWs,lAA]
   . rw [← zu];simp [encWs,lAA]
   . rw [← zy];simp [encWs,lAA]
   . rw [← y6];simp [encWs,lAA]
   . simp [q18,encWs,lAA]
  generalize hsl:BO (Bq (s'+1) 2) ws_b.length=slack
  cases slack with
  | zero =>
   have hlen:ws_b.length=s'+3:=by simp at hsl;omega
   have hup:v4 c (eW rp c ws_b)=c.lok:=q6 hc (qf htr hlen)
   simp only [hup,q0,bTA]
   rcases htr.inv_succ with
     ⟨a,ta,r,save,hp,_,_,_,_,_,_,_,hsub⟩ |
     ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩ |
     ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩
   . have hle:=hsub.len_le;have hp_len:=hp.length_eq
     cases save <;> simp [qk] at hlen hle hp_len <;> omega
   . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',_,_,hvw,htc,hsub'⟩ :=
       hor_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
     have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+3:=by have:=congrArg AQ hws;simp at this;omega
     cases ka' <;> cases kb' <;> simp only [qk,bFT,↓reduceIte,lLC,lLA] at hle <;> try omega
     simp only [qk,bFT,↓reduceIte] at htc hsub'
     have hsp':Cn c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
       simpa [hws,encWs,lAA] using hsp
     apply q97 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl hsp' rfl rfl
     intro pl2 hpl2;unfold ke;dsimp only;rw [hpl2.EK]
     obtain ⟨_,hU,hV0,_,hR⟩:=hacc_rest l1 mid l2;rw [hU,hV0,hR]
     apply q5
     have hch_len:((joinF a' b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
     have hch_up:=k2 hc (qf hsub' hch_len)
     have ⟨hm1,hm2⟩:=y4 hc _ _ _ hch_up
     have hval0:=kr hc hs hsub' hch_len
     have hsurv:=hon _ htc hsub'
     simp only [q2 hta',q2 htb',bNF,wk hm1 hm2,q0,hval0,← qc,hvw,bTA]
     exact hsurv
   . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',_,_,hvw,htc,hsub'⟩ :=
       hand_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
     have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+3:=by have:=congrArg AQ hws;simp at this;omega
     cases ka' <;> cases kb' <;> simp only [qk,bFT,↓reduceIte,lLC,lLA] at hle <;> try omega
     simp only [qk,bFT,↓reduceIte] at htc hsub'
     have hsp':Cn c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
       simpa [hws,encWs,lAA] using hsp
     apply q97 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl hsp' rfl rfl
     intro pl2 hpl2;unfold ke;dsimp only;rw [hpl2.EK]
     obtain ⟨_,hU,hV0,_,hR⟩:=hacc_rest l1 mid l2;rw [hU,hV0,hR]
     apply q4;apply q5
     have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
     have hch_up:=yt hc (qf hsub' hch_len)
     have ⟨hm1,hm2⟩:=vw hc _ _ _ hch_up
     have hval0:=k8 hc hs hsub' hch_len
     have hsurv:=hon _ htc hsub'
     have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Bv]
     simp only [q2 hta',q2 htb',bNF,wk hm1 hm2,q0,hval0,← q9,hvw,hwt,bTA]
     exact hsurv
  | succ slack' =>
   cases slack' with
   | zero =>
     have hlen:ws_b.length=s'+2:=by simp at hsl;omega
     have hlen11:ws_b.length<=11:=by omega
     cases hsym1:z3 c (va c (eW rp c ws_b))
     . have hno_sym : ¬ (∀ r0 r1 r2 r3 r4 r5:Fin n->Bool,f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false ->
           3<=(ws_b.map fun p => zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum) :=
         fun h => by rw [vt hc hlen11 h] at hsym1;cases hsym1
       have hup:v4 c (eW rp c ws_b)=c.lok:=q6 hc ((qh htr hlen).resolve_right hno_sym)
       simp only [bFT,↓reduceIte,hup,q0,bTA]
       rcases htr.inv_succ with
         ⟨a,ta,r,save,hp,_,_,_,_,_,_,_,hsub⟩ |
         ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩ |
         ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩
       . exfalso;have hle:=hsub.len_le;have hp_len:=hp.length_eq
         cases save
         . apply hno_sym;intro r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
           have hv:=kk hsub (by simp [qk] at hlen hp_len ⊢;omega) r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
           have hle_s:∀ l:List (BFn n × Nat),(l.map fun p => v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum <=
               (l.map fun p => zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum:=by
             intro l;induction l with | nil => simp | cons x t iht => simp only [lMC,Bm];have:=k7 (x.1 r0) (x.1 r1) (x.1 r2) (x.1 r3) (x.1 r4) (x.1 r5);omega
           have hs1:=le_trans hv (hle_s _)
           simp only [qk,bFT,↓reduceIte,lMC,Bm,invF,jp] at hs1
           rw [(hp.map _).sum_eq];exact hs1
         . simp [qk] at hlen hle hp_len;omega
       . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
           hor_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
         have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg AQ hws;simp at this;omega
         have hsp':Cn c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
           simpa [hws,encWs,lAA] using hsp
         apply q65 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl hsp' rfl rfl
         intro pl2 hpl2;unfold vx;dsimp only;rw [hpl2.EK]
         obtain ⟨_,hU,hV0,_,hR⟩:=hacc_rest l1 mid l2;rw [hU,hV0,hR]
         apply q5
         simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
         cases ka' <;> cases kb'
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hch_len:((joinF a' b',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
           have hch_up_p:=(qh hsub' hch_len).resolve_right fun hcs => hno_sym fun r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5' => by
             have h1s:=hcs r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
             rw [hws,((ql l1 mid l2 _ _).map _).sum_eq]
             simp only [lMC,Bm,joinF] at h1s ⊢
             have:=q14 (a' r0) (a' r1) (a' r2) (a' r3) (a' r4) (a' r5) (b' r0) (b' r1) (b' r2) (b' r3) (b' r4) (b' r5);omega
           have hch_up:=k2 hc hch_up_p
           have ⟨hm1,hm2⟩:=y4 hc _ _ _ hch_up
           have hsurv:=hon _ htc hsub'
           simp only [hm1,hm2,q0,↓reduceIte];apply q5
           simp only [bTA,← qc,hvw];exact hsurv
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have htb1:tb'≠1:=fun e => by have:=hkb' e;cases this
           have hch_len:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
           have hm2:BE (BY c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))=0:=by
             have h0:=qf hsub' hch_len;rw [kv] at h0;exact zp hc h0
           have hval0:=vq hc hs hsub' hch_len
           have hsurv:=hon _ htc hsub'
           have htb3:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Bv]
           have hokB:Bu (BE (BY c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))) 0=true:=qz hm2
           split
           . apply q4;apply q4
             simp only [q2 htb1,bNF,hokB,hval0,← qc,hvw,bTA,htb3];exact hsurv
           . simp only [hokB,q2 htb1,bNF,bTA,↓reduceIte,hval0,← qc,hvw,htb3];exact hsurv
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hta1:ta'≠1:=fun e => by have:=hka' e;cases this
           have hch_len:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
           have hm1:=zp hc (qf hsub' hch_len)
           have hval0:=vq hc hs hsub' hch_len
           have hsurv:=hon _ htc hsub'
           have hta3:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Bv]
           simp only [hm1,q0,↓reduceIte]
           apply q4;apply q5
           simp only [q2 hta1,bNF,hval0,← qc,hvw,bTA,hta3];exact hsurv
         . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
       . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
           hand_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
         have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg AQ hws;simp at this;omega
         have hsp':Cn c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
           simpa [hws,encWs,lAA] using hsp
         apply q65 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl hsp' rfl rfl
         intro pl2 hpl2;unfold vx;dsimp only;rw [hpl2.EK]
         obtain ⟨_,hU,hV0,_,hR⟩:=hacc_rest l1 mid l2;rw [hU,hV0,hR]
         apply q4;apply q5
         have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Bv]
         simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
         cases ka' <;> cases kb'
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
           have hch_up_p:=(qh hsub' hch_len).resolve_right fun hcs => hno_sym fun r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5' => by
             have h1s:=hcs r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
             rw [hws,((ql l1 mid l2 _ _).map _).sum_eq]
             simp only [lMC,Bm,meetF] at h1s ⊢
             have:=je (a' r0) (a' r1) (a' r2) (a' r3) (a' r4) (a' r5) (b' r0) (b' r1) (b' r2) (b' r3) (b' r4) (b' r5);omega
           have hch_up:=yt hc hch_up_p
           have ⟨hm1,hm2⟩:=vw hc _ _ _ hch_up
           have hsurv:=hon _ htc hsub'
           simp only [hm1,hm2,q0,↓reduceIte];apply q5
           simp only [bTA,← q9,hvw,hwt];exact hsurv
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have htb0:tb'=0:=Classical.byContradiction fun hne => by have:=hkb' hne;cases this
           have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
           have hm2:BE (BY c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))=0:=by
             have h0:=qf hsub' hch_len;rw [ku] at h0;exact zn hc h0
           have hval0:=vf hc hs hsub' hch_len
           have hsurv:=hon _ htc hsub'
           have hokB:Bu (BE (BY c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))) 0=true:=qz hm2
           have hwt0:(if ta'.beq 3=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by subst htb0;simp [Bv]
           split
           . apply q4;apply q4
             rw [hwt];simp only [qz htb0,hokB,hval0,← q9,hvw,bTA];exact hsurv
           . rw [hwt0];simp only [hokB,qz htb0,bTA,↓reduceIte,hval0,← q9,hvw];exact hsurv
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hta0:ta'=0:=Classical.byContradiction fun hne => by have:=hka' hne;cases this
           have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
           have hm1:=zn hc (qf hsub' hch_len)
           have hval0:=vf hc hs hsub' hch_len
           have hsurv:=hon _ htc hsub'
           simp only [hm1,q0,↓reduceIte]
           apply q4;apply q5
           rw [hwt];simp only [qz hta0,hval0,← q9,hvw,bTA];exact hsurv
         . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
     ·
       simp only [↓reduceIte,bOT]
       rcases htr.inv_succ with
         ⟨a,ta,r,save,hp,hta1,hta2,hta3,h0,h1,hna,hnr,hsub⟩ |
         ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩ |
         ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩
       . left
         obtain ⟨l1,l2,hws,_,hvw,htc,hsub'⟩:=hun_split hp hta1 hta2 hta3 h0 h1 hna hnr hsub
         have hle:=hsub'.len_le;have hl_eq:l1.length+l2.length+1=s'+2:=by have:=congrArg AQ hws;simp at this;omega
         cases save
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hch_len:((invF a,if ta=3 then 2 else 0)::(l1++l2)).length=s'+2:=by simp;omega
           have hch_up:BF (v4 c (eW rp c (l1++l2))) (BE (wC c (eL rp c a)) (wi c (eL rp c a)))=c.lok:=by
             have h0u:=q6 hc (qf hsub' hch_len)
             simp only [qy,vo,qv hc,q168 hc] at h0u
             rw [q7];exact h0u
           have hval0:=q16 hc hs hsub' hch_len
           have hsurv:=hon _ htc hsub'
           have hsp':Cn c pl (eW rp c l1++(eL rp c a,ta)::eW rp c l2):=by simpa [hws,encWs] using hsp
           apply q130 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c l2) [] (eL rp c a) ta 0 0 pl hsp' rfl rfl
           intro pl2 hpl2;unfold w7;dsimp only;rw [hpl2.EK,q18];apply q5
           have h1u:BF (v4 c ([]++eW rp c l1)) (v4 c (eW rp c l2))=v4 c (eW rp c (l1++l2)):=by rw [← zu];simp [encWs]
           have h1v:Bq (zf c ([]++eW rp c l1)) (zf c (eW rp c l2))=zf c (eW rp c (l1++l2)):=by rw [← zy];simp [encWs]
           have hta3b:(if ta.beq 3=true then 2 else 0)=(if ta=3 then 2 else 0):=by simp [Bv]
           simp only [h1u,h1v,lANil,lRR,← kj,q2 hta1,q2 hta2,
             bNF,hch_up,q0,hval0,← qv hc,hvw,hta3b,bTA]
           exact hsurv
         . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
       . right
         obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
           hor_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
         have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg AQ hws;simp at this;omega
         have hsp':Cn c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
           simpa [hws,encWs,lAA] using hsp
         apply q95 c (eW rp c ws_b) (Bu (v4 c (eW rp c ws_b)) c.lok) onSurv
           (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 0 pl hsp' rfl rfl rfl rfl
         intro pl2 hpl2;unfold kd;dsimp only;rw [hpl2.EK]
         obtain ⟨hC,hU,hV0,hV1,hR⟩:=hacc_rest l1 mid l2;rw [hC,hU,hV0,hV1,hR]
         apply q5
         simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
         cases ka' <;> cases kb'
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hch_len:((joinF a' b',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
           have hcov:=jq hc hsub'
           have hsurv:=hon _ htc hsub'
           rcases qh hsub' hch_len with hcu | hcs
           . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
               obtain ⟨p,hpm,h1u,h2v⟩:=zk (t1:=0) (t2:=0) (ka:=false) (kb:=false) (hcu u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hch_up:=k2 hc hcu
             have ⟨hm1,hm2⟩:=y4 hc _ _ _ hch_up
             simp only [hws_up,q0,↓reduceIte];apply q5
             simp only [hcov,q0,hm1,hm2,bTA,bTOR,← qc,hvw];exact hsurv
           . have hcs':=jf hc (by omega:((joinF a' b',0)::(l1++mid++l2)).length<=11) hcs
             split
             . apply q5;simp only [hcov,q0,← qc,hcs',bOTR,bTA,hvw];exact hsurv
             . simp only [hcov,q0,← qc,hcs',bTA,hvw];exact hsurv
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have htb1:tb'≠1:=fun e => by have:=hkb' e;cases this
           have hch_len:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
           have hcu:=qf hsub' hch_len
           have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
             obtain ⟨p,hpm,h1u,h2v⟩:=zk (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
             exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
           have hm2:BE (BY c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))=0:=by
             rw [kv] at hcu;exact zp hc hcu
           have hval0:=vq hc hs hsub' hch_len
           have hsurv:=hon _ htc hsub'
           have htb3:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Bv]
           simp only [hws_up,q0,↓reduceIte];apply q4;apply q4
           simp only [q2 htb1,bNF,hm2,q0,hval0,← qc,hvw,bTA,htb3];exact hsurv
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hta1:ta'≠1:=fun e => by have:=hka' e;cases this
           have hch_len:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
           have hcu:=qf hsub' hch_len
           have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
             obtain ⟨p,hpm,h1u,h2v⟩:=zk (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
             exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
           have hm1:=zp hc hcu
           have hval0:=vq hc hs hsub' hch_len
           have hsurv:=hon _ htc hsub'
           have hta3:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Bv]
           simp only [hws_up,q0,↓reduceIte];apply q4;apply q5
           simp only [q2 hta1,bNF,hm1,q0,hval0,← qc,hvw,bTA,hta3];exact hsurv
         . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
       . right
         obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
           hand_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
         have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg AQ hws;simp at this;omega
         have hsp':Cn c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
           simpa [hws,encWs,lAA] using hsp
         apply q95 c (eW rp c ws_b) (Bu (v4 c (eW rp c ws_b)) c.lok) onSurv
           (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 0 pl hsp' rfl rfl rfl rfl
         intro pl2 hpl2;unfold kd;dsimp only;rw [hpl2.EK]
         obtain ⟨hC,hU,hV0,hV1,hR⟩:=hacc_rest l1 mid l2;rw [hC,hU,hV0,hV1,hR]
         apply q4;apply q5
         have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Bv]
         simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
         cases ka' <;> cases kb'
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
           have hcov:=wq hc hsub'
           have hsurv:=hon _ htc hsub'
           rcases qh hsub' hch_len with hcu | hcs
           . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
               obtain ⟨p,hpm,h1u,h2v⟩:=za (t1:=0) (t2:=0) (ka:=false) (kb:=false) (hcu u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hch_up:=yt hc hcu
             have ⟨hm1,hm2⟩:=vw hc _ _ _ hch_up
             simp only [hws_up,q0,↓reduceIte];apply q5
             simp only [hcov,q0,hm1,hm2,bTA,bTOR,← q9,hvw,hwt];exact hsurv
           . have hcs':=jf hc (by omega:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length<=11) hcs
             split
             . apply q5;simp only [hcov,q0,← q9,hcs',bOTR,bTA,hvw,hwt];exact hsurv
             . simp only [hcov,q0,← q9,hcs',bTA,hvw,hwt];exact hsurv
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have htb0:tb'=0:=Classical.byContradiction fun hne => by have:=hkb' hne;cases this
           have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
           have hcu:=qf hsub' hch_len
           have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
             obtain ⟨p,hpm,h1u,h2v⟩:=za (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
             exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
           have hm2:BE (BY c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))=0:=by
             rw [ku] at hcu;exact zn hc hcu
           have hval0:=vf hc hs hsub' hch_len
           have hsurv:=hon _ htc hsub'
           simp only [hws_up,q0,↓reduceIte];apply q4;apply q4
           rw [hwt];simp only [qz htb0,hm2,q0,hval0,← q9,hvw,bTA];exact hsurv
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hta0:ta'=0:=Classical.byContradiction fun hne => by have:=hka' hne;cases this
           have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
           have hcu:=qf hsub' hch_len
           have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
             obtain ⟨p,hpm,h1u,h2v⟩:=za (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
             exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
           have hm1:=zn hc hcu
           have hval0:=vf hc hs hsub' hch_len
           have hsurv:=hon _ htc hsub'
           simp only [hws_up,q0,↓reduceIte];apply q4;apply q5
           rw [hwt];simp only [qz hta0,hm1,q0,hval0,← q9,hvw,bTA];exact hsurv
         . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
   | succ slack'' =>
     cases slack'' with
     | zero =>
       have hlen:ws_b.length=s'+1:=by simp at hsl;omega
       simp only [bOT]
       rcases htr.inv_succ with
         ⟨a,ta,r,save,hp,hta1,hta2,hta3,h0,h1,hna,hnr,hsub⟩ |
         ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩ |
         ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩
       . left
         obtain ⟨l1,l2,hws,hsave0,hvw,htc,hsub'⟩:=hun_split hp hta1 hta2 hta3 h0 h1 hna hnr hsub
         have hl_eq:l1.length+l2.length+1=s'+1:=by have:=congrArg AQ hws;simp at this;omega
         have hsp':Cn c pl (eW rp c l1++(eL rp c a,ta)::eW rp c l2):=by simpa [hws,encWs] using hsp
         apply q128 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c l2) [] (eL rp c a) ta 0 0 0 0 pl hsp' rfl rfl rfl rfl
         intro pl2 hpl2;unfold w6;dsimp only;rw [hpl2.EK,q18];apply q5
         have h1c:BF (yx c ([]++eW rp c l1)) (yx c (eW rp c l2))=yx c (eW rp c (l1++l2)):=by rw [← vc];simp [encWs]
         have h1u:BF (v4 c ([]++eW rp c l1)) (v4 c (eW rp c l2))=v4 c (eW rp c (l1++l2)):=by rw [← zu];simp [encWs]
         have h1v0:Bq (zf c ([]++eW rp c l1)) (zf c (eW rp c l2))=zf c (eW rp c (l1++l2)):=by rw [← zy];simp [encWs]
         have h1v1:Bq (va c ([]++eW rp c l1)) (va c (eW rp c l2))=va c (eW rp c (l1++l2)):=by rw [← y6];simp [encWs]
         simp only [h1c,h1u,h1v0,h1v1,lANil,lRR,q2 hta1,q2 hta2,
           bOS,bFT,↓reduceIte,bOT]
         cases save
         . left;simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hch_len:((invF a,if ta=3 then 2 else 0)::(l1++l2)).length=s'+1:=by simp;omega
           have hcov:BF (yx c (eW rp c (l1++l2))) (wC c (eL rp c a))=c.lok:=by
             have hc0:=zz hc (yd hsub')
             simp only [qy,yp,qv hc,q197 hc] at hc0;rw [q7];exact hc0
           have hor_u:(Bu (BF (v4 c (eW rp c (l1++l2))) (BE (wC c (eL rp c a)) (wi c (eL rp c a)))) c.lok ||
               z3 c (Bq (va c (eW rp c (l1++l2))) (wV1 c (eL rp c a))))=true:=by
             rcases qh hsub' hch_len with hcu | hcs
             . have h0u:=q6 hc hcu
               simp only [qy,vo,qv hc,q168 hc] at h0u
               rw [q7] at h0u;rw [h0u,q0];rfl
             . have h1s:=vt hc (by omega:((invF a,if ta=3 then 2 else 0)::(l1++l2)).length<=11) hcs
               simp only [qy,w1,qv hc,q200 hc] at h1s
               have hcomm:Bq (va c (eW rp c (l1++l2))) (wV1 c (eL rp c a)) =
                Bq (wV1 c (eL rp c a)) (va c (eW rp c (l1++l2))):=by simp;omega
               rw [hcomm,h1s];simp
           have hsurv:=hon _ htc hsub'
           have hta3b:(if ta.beq 3=true then 2 else 0)=(if ta=3 then 2 else 0):=by simp [Bv]
           simp only [hcov,q0,hor_u,← qv hc,hvw,hta3b,← kj,bTA];exact hsurv
         . right;have hta0:=hsave0 rfl;simp only [qk,↓reduceIte,hta0] at htc hsub'
           have h03:(if (0:Nat)=3 then 2 else 0)=0:=rfl
           rw [h03] at htc hsub'
           have hch_len:((invF a,0)::(a,0)::(l1++l2)).length=s'+2:=by simp;omega
           have hch_up:BF (v4 c (eW rp c (l1++l2))) (wC c (eL rp c a))=c.lok:=by
             have h0u:=q6 hc (qf hsub' hch_len)
             simp only [qy,vo,qv hc] at h0u
             rw [← qq,q78 hc,q7] at h0u;exact h0u
           have hval0:=q15 hc hs hsub' hch_len
           have hsurv:=hon _ htc hsub'
           simp only [hta0,q0,hch_up,hval0,← qv hc,hvw,← kj,bTA];exact hsurv
       . right
         obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
           hor_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
         have hl_eq:l1.length+mid.length+l2.length+2=s'+1:=by have:=congrArg AQ hws;simp at this;omega
         have hsp':Cn c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
           simpa [hws,encWs,lAA] using hsp
         apply q93 c (eW rp c ws_b) (Bu (v4 c (eW rp c ws_b)) c.lok) (zf c (eW rp c ws_b)) onSurv
           (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 pl hsp' rfl rfl rfl
         intro pl2 hpl2;unfold kc;dsimp only;rw [hpl2.EK]
         obtain ⟨hC,hU,_,hV1,hR⟩:=hacc_rest l1 mid l2;rw [hC,hU,hV1,hR]
         apply q5
         have hta3b:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Bv]
         have htb3b:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Bv]
         simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
         cases ka' <;> cases kb'
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hcov:=jq hc hsub';have hsurv:=hon _ htc hsub'
           split <;> simp only [hcov,q0,← qc,hvw,bTA,bOT]
           . left;left;left;exact hsurv
           . left;left;exact hsurv
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have htb1:tb'≠1:=fun e => by have:=hkb' e;cases this
           have hch_len:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
           have hcov:=zx hc hsub';rw [q41,q169 hc] at hcov
           have hsurv:=hon _ htc hsub'
           rcases qh hsub' hch_len with hcu | hcs
           . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
               obtain ⟨p,hpm,h1u,h2v⟩:=zk (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hm2:BE (BY c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))=0:=by
               rw [kv] at hcu;exact zp hc hcu
             simp only [hws_up,q0,↓reduceIte,bOT];left;right
             simp only [q2 htb1,bNF,hcov,hm2,q0,bTOR,← qc,hvw,htb3b,bTA]
             exact hsurv
           . have h2s:=yj hc (by omega:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length<=11) hcs
             split <;> simp only [bOT]
             . left;right;simp only [q2 htb1,bNF,hcov,q0,← qc,h2s,bOTR,hvw,htb3b,bTA];exact hsurv
             . right;simp only [q2 htb1,bNF,hcov,q0,← qc,h2s,hvw,htb3b,bTA];exact hsurv
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hta1:ta'≠1:=fun e => by have:=hka' e;cases this
           have hch_len:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
           have hcov:=zx hc hsub';rw [q41,q169 hc] at hcov
           have hsurv:=hon _ htc hsub'
           rcases qh hsub' hch_len with hcu | hcs
           . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
               obtain ⟨p,hpm,h1u,h2v⟩:=zk (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hm1:=zp hc hcu
             simp only [hws_up,q0,↓reduceIte,bOT];left;left;right
             simp only [q2 hta1,bNF,hcov,hm1,q0,bTOR,← qc,hvw,hta3b,bTA]
             exact hsurv
           . have h2s:=yj hc (by omega:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length<=11) hcs
             split <;> simp only [bOT]
             . left;left;right;simp only [q2 hta1,bNF,hcov,q0,← qc,h2s,bOTR,hvw,hta3b,bTA];exact hsurv
             . left;right;simp only [q2 hta1,bNF,hcov,q0,← qc,h2s,hvw,hta3b,bTA];exact hsurv
         . simp only [qk,↓reduceIte] at htc hsub'
           have hta1:ta'≠1:=fun e => by have:=hka' e;cases this
           have htb1:tb'≠1:=fun e => by have:=hkb' e;cases this
           have hch_len:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
           have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
             obtain ⟨p,hpm,h1u,h2v⟩:=zk (ka:=true) (kb:=true) (qf hsub' hch_len u v hu hv)
             exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
           have htot_eq:zf c (eW rp c ((a',if ta'=3 then 1 else 0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)))=zf c (eW rp c ws_b):=by
             have h1:zf c (eW rp c ws_b)=zf c (eW rp c ((a',ta')::(b',tb')::(l1++mid++l2))):=by
               rw [hws];exact vu c ((ql l1 mid l2 _ _).map _)
             rw [h1];rfl
           have hval0:=kr hc hs hsub' hch_len;rw [htot_eq] at hval0
           have hsurv:=hon _ htc hsub'
           simp only [hws_up,q0,↓reduceIte,bOT];right
           simp only [q2 hta1,q2 htb1,bNF,hval0,← qc,hvw,hta3b,htb3b,bTA]
           exact hsurv
       . right
         obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
           hand_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
         have hl_eq:l1.length+mid.length+l2.length+2=s'+1:=by have:=congrArg AQ hws;simp at this;omega
         have hsp':Cn c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
           simpa [hws,encWs,lAA] using hsp
         apply q93 c (eW rp c ws_b) (Bu (v4 c (eW rp c ws_b)) c.lok) (zf c (eW rp c ws_b)) onSurv
           (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 pl hsp' rfl rfl rfl
         intro pl2 hpl2;unfold kc;dsimp only;rw [hpl2.EK]
         obtain ⟨hC,hU,_,hV1,hR⟩:=hacc_rest l1 mid l2;rw [hC,hU,hV1,hR]
         apply q4;apply q5
         have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Bv]
         have hwt_or:(if ta'.beq 3=true\/tb'.beq 3=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [Bv]
         simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
         cases ka' <;> cases kb'
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hcov:=wq hc hsub';have hsurv:=hon _ htc hsub'
           split <;> simp only [hcov,q0,← q9,hvw,bTA,bOT,hwt_or]
           . left;left;left;exact hsurv
           . left;left;exact hsurv
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have htb0:tb'=0:=Classical.byContradiction fun hne => by have:=hkb' hne;cases this
           have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
           have hcov:=zx hc hsub';rw [q40,q121 hc] at hcov
           have hsurv:=hon _ htc hsub'
           rcases qh hsub' hch_len with hcu | hcs
           . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
               obtain ⟨p,hpm,h1u,h2v⟩:=za (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hm2:BE (BY c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))=0:=by
               rw [ku] at hcu;exact zn hc hcu
             simp only [hws_up,q0,↓reduceIte,bOT];left;right
             rw [hwt_or];simp only [qz htb0,hcov,hm2,q0,bTOR,← q9,hvw,bTA];exact hsurv
           . have h2s:=yj hc (by omega:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length<=11) hcs
             split <;> simp only [bOT]
             . left;right;simp only [hwt_or,qz htb0,hcov,q0,← q9,h2s,bOTR,hvw,bTA];exact hsurv
             . right;simp only [hwt_or,qz htb0,hcov,q0,← q9,h2s,hvw,bTA];exact hsurv
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hta0:ta'=0:=Classical.byContradiction fun hne => by have:=hka' hne;cases this
           have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
           have hcov:=zx hc hsub';rw [q40,q121 hc] at hcov
           have hsurv:=hon _ htc hsub'
           rcases qh hsub' hch_len with hcu | hcs
           . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
               obtain ⟨p,hpm,h1u,h2v⟩:=za (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hm1:=zn hc hcu
             simp only [hws_up,q0,↓reduceIte,bOT];left;left;right
             rw [hwt_or];simp only [qz hta0,hcov,hm1,q0,bTOR,← q9,hvw,bTA];exact hsurv
           . have h2s:=yj hc (by omega:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length<=11) hcs
             split <;> simp only [bOT]
             . left;left;right;simp only [hwt_or,qz hta0,hcov,q0,← q9,h2s,bOTR,hvw,bTA];exact hsurv
             . left;right;simp only [hwt_or,qz hta0,hcov,q0,← q9,h2s,hvw,bTA];exact hsurv
         . have hta0:ta'=0:=Classical.byContradiction fun hne => by have:=hka' hne;cases this
           have htb0:tb'=0:=Classical.byContradiction fun hne => by have:=hkb' hne;cases this
           simp only [qk,↓reduceIte,hta0,htb0] at htc hsub'
           have h03:(if (0:Nat)=3\/(0:Nat)=3 then 1 else 0)=0:=by decide
           rw [h03] at htc hsub'
           have hch_len:((meetF a' b',0)::(a',0)::(b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
           have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
             obtain ⟨p,hpm,h1u,h2v⟩:=za (ka:=true) (kb:=true) (qf hsub' hch_len u v hu hv)
             exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
           have hch_perm:((meetF a' b',0)::(a',0)::(b',0)::(l1++mid++l2)).Perm ((meetF a' b',0)::ws_b):=by
             apply lPC;rw [hws,hta0,htb0];exact (ql l1 mid l2 _ _).symm
           have hval0:=k8 hc hs (CA.perm hch_perm hsub') (by rw [← hch_perm.length_eq];exact hch_len)
           have hsurv:=hon _ (htc.perm hch_perm) (CA.perm hch_perm hsub')
           simp only [hws_up,q0,↓reduceIte,bOT];right
           simp only [hta0,htb0,q0,hval0,← q9,hvw,bTA];exact hsurv
     | succ _ =>
       simp only [bOT]
       rcases htr.inv_succ with
         ⟨a,ta,r,save,hp,hta1,hta2,hta3,h0,h1,hna,hnr,hsub⟩ |
         ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩ |
         ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩
       . left
         obtain ⟨l1,l2,hws,hsave0,hvw,htc,hsub'⟩:=hun_split hp hta1 hta2 hta3 h0 h1 hna hnr hsub
         have hsp':Cn c pl (eW rp c l1++(eL rp c a,ta)::eW rp c l2):=by simpa [hws,encWs] using hsp
         apply q126 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c l2) [] (eL rp c a) ta 0 pl hsp' rfl
         intro pl2 hpl2;unfold w5;dsimp only;rw [hpl2.EK,q18];apply q5
         have h1c:BF (yx c ([]++eW rp c l1)) (yx c (eW rp c l2))=yx c (eW rp c (l1++l2)):=by rw [← vc];simp [encWs]
         simp only [h1c,lANil,lRR,q2 hta1,q2 hta2,
           bNF,bTA,← qv hc,hvw,bOT]
         cases save
         . left;simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hcov:BF (yx c (eW rp c (l1++l2))) (wC c (eL rp c a))=c.lok:=by
             have hc0:=zz hc (yd hsub')
             simp only [qy,yp,qv hc,q197 hc] at hc0;rw [q7];exact hc0
           have hsurv:=hon _ htc hsub'
           have hta3b:(if ta.beq 3=true then 2 else 0)=(if ta=3 then 2 else 0):=by simp [Bv]
           simp only [hcov,q0,bTA,hta3b,← kj];exact hsurv
         . right;have hta0:=hsave0 rfl;simp only [qk,↓reduceIte,hta0] at htc hsub'
           have h03:(if (0:Nat)=3 then 2 else 0)=0:=rfl;rw [h03] at htc hsub'
           have hch_perm:((invF a,0)::(a,0)::(l1++l2)).Perm ((invF a,0)::ws_b) :=
             lPC _ (by rw [hws,hta0];exact List.perm_middle.symm)
           have hsurv:=hon _ (htc.perm hch_perm) (CA.perm hch_perm hsub')
           simp only [hta0,q0,bTA];exact hsurv
       . right
         obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
           hor_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
         have hsp':Cn c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
           simpa [hws,encWs,lAA] using hsp
         apply q91 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 pl hsp' rfl
         intro pl2 hpl2;unfold k9;dsimp only;rw [hpl2.EK]
         obtain ⟨hC,_,_,_,hR⟩:=hacc_rest l1 mid l2;rw [hC,hR]
         apply q5
         have hta3b:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Bv]
         have htb3b:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Bv]
         simp only [q2 hta',q2 htb',bNF,bTA,← qc,hvw,bOT]
         cases ka' <;> cases kb'
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           left;left;left;simp only [jq hc hsub',q0,bTA];exact hon _ htc hsub'
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have htb1:tb'≠1:=fun e => by have:=hkb' e;cases this
           have hcov:=zx hc hsub';rw [q41,q169 hc] at hcov
           left;right;simp only [q2 htb1,bNF,hcov,q0,htb3b,bTA];exact hon _ htc hsub'
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hta1:ta'≠1:=fun e => by have:=hka' e;cases this
           have hcov:=zx hc hsub';rw [q41,q169 hc] at hcov
           left;left;right;simp only [q2 hta1,bNF,hcov,q0,hta3b,bTA];exact hon _ htc hsub'
         . simp only [qk,↓reduceIte] at htc hsub'
           have hta1:ta'≠1:=fun e => by have:=hka' e;cases this
           have htb1:tb'≠1:=fun e => by have:=hkb' e;cases this
           right;simp only [q2 hta1,q2 htb1,bNF,hta3b,htb3b,bTA];exact hon _ htc hsub'
       . right
         obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
           hand_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
         have hsp':Cn c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
           simpa [hws,encWs,lAA] using hsp
         apply q91 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 pl hsp' rfl
         intro pl2 hpl2;unfold k9;dsimp only;rw [hpl2.EK]
         obtain ⟨hC,_,_,_,hR⟩:=hacc_rest l1 mid l2;rw [hC,hR]
         apply q4;apply q5
         have hwt_or:(if ta'.beq 3=true\/tb'.beq 3=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [Bv]
         simp only [q2 hta',q2 htb',bNF,bTA,← q9,hvw,bOT,hwt_or]
         cases ka' <;> cases kb'
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           left;left;left;simp only [wq hc hsub',q0,bTA];exact hon _ htc hsub'
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have htb0:tb'=0:=Classical.byContradiction fun hne => by have:=hkb' hne;cases this
           have hcov:=zx hc hsub';rw [q40,q121 hc] at hcov
           left;right;simp only [qz htb0,q0,hcov,bTA];exact hon _ htc hsub'
         . simp only [qk,bFT,↓reduceIte] at htc hsub'
           have hta0:ta'=0:=Classical.byContradiction fun hne => by have:=hka' hne;cases this
           have hcov:=zx hc hsub';rw [q40,q121 hc] at hcov
           left;left;right;simp only [qz hta0,q0,hcov,bTA];exact hon _ htc hsub'
         . have hta0:ta'=0:=Classical.byContradiction fun hne => by have:=hka' hne;cases this
           have htb0:tb'=0:=Classical.byContradiction fun hne => by have:=hkb' hne;cases this
           simp only [qk,↓reduceIte,hta0,htb0] at htc hsub'
           have h03:(if (0:Nat)=3\/(0:Nat)=3 then 1 else 0)=0:=by decide
           rw [h03] at htc hsub'
           have hch_perm:((meetF a' b',0)::(a',0)::(b',0)::(l1++mid++l2)).Perm ((meetF a' b',0)::ws_b):=by
             apply lPC;rw [hws,hta0,htb0];exact (ql l1 mid l2 _ _).symm
           right;simp only [hta0,htb0,q0,bTA]
           exact hon _ (htc.perm hch_perm) (CA.perm hch_perm hsub')
lemma wj {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  {s:Nat} (hs:s<=10) {ws_b:List (BFn n × Nat)}
  (htags:Cf ws_b)
  (htr:TR f (s+1) ws_b) :
  Fg c s (eW rp c ws_b)=true:=by
 rw [wu]
 exact q17 hc hs htags htr (fun _ => true) (fun _ _ _ => rfl)
def ki {n:Nat}:Nat->List (BFn n × Nat)->BFn n × Nat
 | _,[] => ((fun _ => false),0)
 | 0,a::_ => a
 | k+1,_::rest => ki k rest
def yl {n:Nat}:Nat->List (BFn n × Nat)->List (BFn n × Nat)
 | _,[] => []
 | 0,_::rest => rest
 | k+1,a::rest => a::yl k rest
def q136 {n:Nat} (code:Nat) (ws:List (BFn n × Nat)):List (BFn n × Nat) :=
 if Bw code 32 then
  let c:=BO code 1;let i:=BM c 1;let save:=Bu (BE c 1) 1
  let (a,ta):=ki i ws;let wt:=if Bu ta 3 then 2 else 0
  let w:=invF a;let r:=yl i ws
  if save then (w,wt)::(a,0)::r else (w,wt)::r
 else
  let rem:=BO code 33
  let kb:=Bu (BE rem 1) 1
  let ka:=Bu (BE (BM rem 1) 1) 1
  let conj:=Bu (BE (BM rem 2) 1) 1
  let (i,j):=q42 (BM rem 3) 16 1
  let (a,ta):=ki i ws;let (b,tb):=ki j ws
  let r:=yl i (yl j ws)
  if conj then
   let wt:=if Bu ta 3||Bu tb 3 then 1 else 0
   let r1:=if kb then (b,0)::r else r
   let r2:=if ka then (a,0)::r1 else r1
   (meetF a b,wt)::r2
  else
   let r1:=if kb then (b,if Bu tb 3 then 1 else 0)::r else r
   let r2:=if ka then (a,if Bu ta 3 then 1 else 0)::r1 else r1
   (joinF a b,0)::r2
def q31 {n:Nat} (xs_b:List (BFn n × Nat)) (PT:Nat->Nat):Nat->Nat->Nat->List (BFn n × Nat)
 | 0,_,_ => xs_b
 | d+1,s,j =>
  let e:=q192 (PT s) j;let code:=BE e 1023
  if Bu code 0 then xs_b
  else q136 code (q31 xs_b PT d (Bq s 1) (BE (BM e 10) 8191))
def RgenB {n:Nat} (cap:Nat) (xs_b:List (BFn n × Nat)) (PT:Nat->Nat) (s j:Nat):List (BFn n × Nat) :=
 q31 xs_b PT (BO cap s) s j
lemma q27 {n:Nat} (rows:List Nat) (i:Nat) (ws:List (BFn n × Nat)) :
  jw i (encWs rows ws)=(encL rows (ki i ws).1,(ki i ws).2):=by
 induction i generalizing ws with
 | zero => cases ws with | nil => simp [jw,ki,encWs,q39] | cons _ _ => rfl
 | succ k ih => cases ws with | nil => simp [jw,ki,encWs,q39] | cons _ t => exact ih t
lemma q28 {n:Nat} (rows:List Nat) (i:Nat) (ws:List (BFn n × Nat)) :
  q38 i (encWs rows ws)=encWs rows (yl i ws):=by
 induction i generalizing ws with
 | zero => cases ws <;> rfl
 | succ k ih => cases ws with | nil => rfl | cons p t => simp only [qy,q38,yl,ih]
lemma q153 {n:Nat} (rows:List Nat) (code:Nat) (ws:List (BFn n × Nat)) :
   q203 (2 ^ rows.length - 1) code (encWs rows ws)=encWs rows (q136 code ws):=by
 unfold q203 q136;simp only [v5]
 split
 . simp only [q27,q28];split <;> simp [encWs,q145]
 . simp only [q27,q28]
   split
   . cases Bu (BE (BO code 33) 1) 1 <;> cases Bu (BE (BM (BO code 33) 1) 1) 1 <;> simp [encWs,q9]
   . cases Bu (BE (BO code 33) 1) 1 <;> cases Bu (BE (BM (BO code 33) 1) 1) 1 <;> simp [encWs,qc]
lemma q119 {n:Nat} (rows:List Nat) (xs_b:List (BFn n × Nat)) (PT:Nat->Nat) (d s j:Nat) :
  q120 (2 ^ rows.length - 1) (encWs rows xs_b) PT d s j=encWs rows (q31 xs_b PT d s j):=by
 induction d generalizing s j with
 | zero => rfl
 | succ d ih => simp only [q120,q31,v5];split;rfl;rw [ih,q153]
lemma q102 {n:Nat} (rows:List Nat) (cap:Nat) (xs_b:List (BFn n × Nat)) (PT:Nat->Nat) (s j:Nat) :
  Rgen (2 ^ rows.length - 1) cap (encWs rows xs_b) PT s j=encWs rows (RgenB cap xs_b PT s j) :=
 q119 rows xs_b PT (BO cap s) s j
lemma q150 {n:Nat} (cap:Nat) (xs_b:List (BFn n × Nat)) (PT:Nat->Nat) (s j:Nat) :
  Rgen (2 ^ (2 ^ n) - 1) cap (DB n xs_b) PT s j=DB n (RgenB cap xs_b PT s j):=by
 have hlen:(Bl (2 ^ n)).length=2 ^ n:=List.length_range
 simpa [DB,encWs,encTT,hlen] using q102 (Bl (2 ^ n)) cap xs_b PT s j
lemma wm {n:Nat} (i:Nat) (ws:List (BFn n × Nat)):(yl i ws).Sublist ws:=by
 induction i generalizing ws with
 | zero => cases ws with | nil => exact List.Sublist.slnil | cons a t => exact List.Sublist.cons a (List.Sublist.refl t)
 | succ k ih => cases ws with | nil => exact List.Sublist.slnil | cons a t => exact List.Sublist.cons_cons a (ih t)
lemma vj {α:Type} (b:Bool) (x : α × Nat) (l:List (α × Nat))
   (hx:x.2<=3) (hl:Cf l):Cf (if b then x::l else l):=by
 intro p hp;cases b
 . exact hl p hp
 . rcases List.mem_cons.1 hp with rfl | h'
   . exact hx
   . exact hl p h'
lemma vn {α:Type} (x : α × Nat) (l:List (α × Nat))
  (hx:x.2<=3) (hl:Cf l):Cf (x::l):=by
 intro p hp;rcases List.mem_cons.1 hp with rfl | h';exact hx;exact hl p h'
lemma q43 {n:Nat} (code:Nat) {ws:List (BFn n × Nat)} (h:Cf ws) :
   Cf (q136 code ws):=by
 unfold q136
 have her:∀ i,Cf (yl i ws):=fun i p hp => h p ((wm i ws).subset hp)
 have her2:∀ i j,Cf (yl i (yl j ws)):=fun i j p hp => her j p ((wm i _).subset hp)
 split
 . dsimp only;split
   . exact vn _ _ (by split <;> omega) (vn _ _ (by omega) (her _))
   . exact vn _ _ (by split <;> omega) (her _)
 . dsimp only;split
   . exact vn _ _ (by split <;> omega)
       (vj _ _ _ (by omega) (vj _ _ _ (by omega) (her2 _ _)))
   . exact vn _ _ (by omega)
       (vj _ _ _ (by split <;> omega) (vj _ _ _ (by split <;> omega) (her2 _ _)))
lemma q59 {n:Nat} (cap:Nat) {xs_b:List (BFn n × Nat)} (h:Cf xs_b)
  (PT:Nat->Nat) (s j:Nat):Cf (RgenB cap xs_b PT s j):=by
 unfold RgenB;generalize BO cap s=d
 induction d generalizing s j with
 | zero => exact h
 | succ d ih => simp only [q31];split;exact h;exact q43 _ (ih _ _)
lemma q195 (T h fuel lo hi:Nat) (hlo:lo < hi):q167 T h fuel lo hi < hi:=by
 induction fuel generalizing lo hi with
 | zero => exact hlo
 | succ fuel ih =>
  simp only [q167,v5];split
  . rename_i hle;have hle':lo+2<=hi:=Eq.mp Bx hle
    have hdiv:Nat.div (Bq lo hi) 2=(lo+hi) / 2:=rfl
    have hmid_lt:Nat.div (Bq lo hi) 2 < hi:=by rw [hdiv];omega
    have hlo_lt_mid:lo < Nat.div (Bq lo hi) 2:=by rw [hdiv];omega
    split;exact ih _ hi hmid_lt;exact lt_trans (ih lo _ hlo_lt_mid) hmid_lt
  . exact hlo
lemma j8 (NN FL HT:Nat->Nat) (s h:Nat) (hne:q85 NN FL HT s h≠999999) :
   q85 NN FL HT s h < NN s:=by
 unfold q85 at hne ⊢;simp only [v5] at hne ⊢
 cases hz:Bu (NN s) 0
 . rw [hz] at hne;simp only [bFT,↓reduceIte] at hne ⊢
   have hpos : 0 < NN s:=by have:=y3 hz;omega
   cases hm:Bu (q205 (HT s) (q167 (HT s) h (FL s) 0 (NN s))) h
   . rw [hm] at hne;simp only [bFT,↓reduceIte] at hne;exact absurd rfl hne
   . simp only [↓reduceIte];exact q195 (HT s) h (FL s) 0 (NN s) hpos
 . rw [hz] at hne;exact absurd rfl hne
lemma q181 (a b:Nat × Nat):twEq a b=true ↔ a=b:=by
 rcases a with ⟨a1,a2⟩;rcases b with ⟨b1,b2⟩;simp [twEq,Bv]
lemma q142 (x:Nat × Nat) (bs bs':List (Nat × Nat)) (h:jy x bs=some bs'):bs.Perm (x::bs'):=by
 induction bs generalizing bs' with
 | nil => simp [jy] at h
 | cons a t ih =>
  simp only [jy] at h;split at h
  . rename_i heq;cases h;rw [(q181 x a).1 heq]
  . cases he:jy x t with
    | none => rw [he] at h;cases h
    | some r => rw [he] at h;cases h;exact (lPC a (ih r he)).trans (List.Perm.swap x a r)
lemma y5 (xs ys:List (Nat × Nat)) (h:jk xs ys=true):xs.Perm ys:=by
 induction xs generalizing ys with
 | nil => cases ys with | nil => exact List.Perm.nil | cons _ _ => simp [jk] at h
 | cons a t ih =>
  simp only [jk] at h
  cases he:jy a ys with
  | none => rw [he] at h;cases h
  | some ys' => rw [he] at h;exact (lPC a (ih ys' h)).trans (q142 a ys ys' he).symm
lemma q113 (x:Nat × Nat) (xs:List (Nat × Nat)):(q62 x xs).Perm (x::xs):=by
 induction xs with | nil => exact lPR _ | cons a t ih => simp only [q62];split;exact lPR _;exact (lPC a ih).trans (List.Perm.swap x a t)
lemma q64 (xs:List (Nat × Nat)):(q125 xs).Perm xs:=by
 induction xs with | nil => exact List.Perm.nil | cons a t ih => exact (q113 a (q125 t)).trans (lPC a ih)
lemma kg {n:Nat} (rp shTT:Nat) (ws:List (BFn n × Nat)) :
  q72 shTT (encWs (CH n rp shTT) ws)=DB n ws:=by
 induction ws with
 | nil => rfl
 | cons p t ih =>
  rcases p with ⟨g,tg⟩;simp only [qy,q49,q72,v5,ih]
  have hsh:=q116 (n:=n) (q106 rp shTT) g
  rw [jj rp shTT] at hsh;rw [CH,hsh]
lemma yk {n:Nat} {f:BFn n} {g:List (Nat × Nat × Nat × Nat)} (hg:vh f g) (ws:List (BFn n × Nat)) :
  ∃ π:(Fin n->Bool)->(Fin n->Bool),Ar π/\(∀ x,f (π x)=f x) /\
   wx g (DB n ws)=DB n (ws.map fun p => ((fun x => p.1 (π x)),p.2)):=by
 obtain ⟨π,hbij,hfix,happ⟩:=hg;refine ⟨π,hbij,hfix,?_⟩
 induction ws with | nil => rfl | cons p t ih => rcases p with ⟨h,tg⟩;simp only [q49,lMC,wx,v5,happ,ih]
lemma yv {α β:Type} {f : α->β} (hf:As f) :
  ∀ {xs ys:List α},(xs.map f).Perm (ys.map f)->xs.Perm ys
 | [],ys,hp => by cases ys with | nil => exact List.Perm.nil | cons _ _ => exact absurd hp.length_eq (by simp)
 | x::xs,ys,hp => by
  have hmem:f x ∈ ys.map f:=hp.subset (by simp)
  obtain ⟨y,hy,heq⟩:=List.mem_map.1 hmem
  have hxy:y=x:=hf heq;subst hxy
  obtain ⟨l1,l2,rfl⟩:=AB hy
  have hp2:(f y::xs.map f).Perm (f y::(l1++l2).map f) :=
   hp.trans (by simpa [lMA] using (lPM (a:=f y) (l₁:=l1.map f) (l₂:=l2.map f)))
  exact (lPC y (yv hf (List.Perm.cons_inv hp2))).trans List.perm_middle.symm
lemma zv {n:Nat} (xs ys:List (BFn n × Nat)):(DB n xs).Perm (DB n ys) ↔ xs.Perm ys:=by
 constructor
 . intro hp
   have hinj:As (fun p:BFn n × Nat => (encTT n p.1,p.2)):=fun ⟨_,_⟩ ⟨_,_⟩ e => by
    simp only [Prod.mk.injEq] at e;exact Prod.ext (yc e.1) e.2
   exact yv hinj hp
 . exact fun hp => hp.map _
lemma q19 {n:Nat} {f:BFn n} {g:List (Nat × Nat × Nat × Nat)} (hg:vh f g)
   (ws:List (Nat × Nat)) (ws_b:List (BFn n × Nat)) (hp:ws.Perm (DB n ws_b)) :
   ∃ π:(Fin n->Bool)->(Fin n->Bool),Ar π/\(∀ x,f (π x)=f x) /\
    (q69 g ws).Perm (DB n (ws_b.map fun p => ((fun x => p.1 (π x)),p.2))):=by
 unfold q69;dsimp only;split
 . obtain ⟨π,hbij,hfix,hmg⟩:=yk hg ws_b;refine ⟨π,hbij,hfix,?_⟩
   have hmap_eq:∀ l,wx g l=l.map (fun p => (ym g p.1,p.2)):=fun l => by
    induction l with | nil => rfl | cons p t ih => simp [wx,v5,ih]
   have hmgp:(wx g ws).Perm (wx g (DB n ws_b)):=by rw [hmap_eq,hmap_eq];exact hp.map _
   exact (q64 _).trans (hmgp.trans (by rw [hmg]))
 . exact ⟨id,At,fun _ => rfl,by simpa using hp⟩
lemma q20 {n:Nat} {f:BFn n} (gens:List (List (Nat × Nat × Nat × Nat)))
  (hgens:∀ g ∈ gens,vh f g) (ws:List (Nat × Nat)) (ws_b:List (BFn n × Nat)) (hp:ws.Perm (DB n ws_b)) :
  ∃ π:(Fin n->Bool)->(Fin n->Bool),Ar π/\(∀ x,f (π x)=f x) /\
   (q35 gens ws).Perm (DB n (ws_b.map fun p => ((fun x => p.1 (π x)),p.2))):=by
 induction gens generalizing ws ws_b with
 | nil => exact ⟨id,At,fun _ => rfl,by simpa [q35] using hp⟩
 | cons g rest ih =>
  obtain ⟨π1,hb1,hf1,hp1⟩:=q19 (hgens g (by simp)) ws ws_b hp
  obtain ⟨π2,hb2,hf2,hp2⟩:=ih (fun g' hm => hgens g' (Bc g hm)) (q69 g ws) _ hp1
  exact ⟨π1 ∘ π2,hb1.comp hb2,fun x => by simp [hf1,hf2],by simpa [q35,lMMp,fCD] using hp2⟩
lemma q152 {n:Nat} {f:BFn n} (gens:List (List (Nat × Nat × Nat × Nat)))
  (hgens:∀ g ∈ gens,vh f g) (ws_b:List (BFn n × Nat)) :
  ∃ π:(Fin n->Bool)->(Fin n->Bool),Ar π/\(∀ x,f (π x)=f x) /\
   (q186 gens (DB n ws_b)).Perm (DB n (ws_b.map fun p => ((fun x => p.1 (π x)),p.2))):=by
 unfold q186;have hs0:=q64 (DB n ws_b)
 cases gens with
 | nil => exact ⟨id,At,fun _ => rfl,by simpa using hs0⟩
 | cons g rest =>
  cases rest with
  | nil => exact q19 (hgens g (by simp)) _ ws_b hs0
  | cons g2 rest2 =>
   obtain ⟨π1,hb1,hf1,hp1⟩:=q20 (g::g2::rest2) hgens _ ws_b hs0
   obtain ⟨π2,hb2,hf2,hp2⟩:=q20 (g::g2::rest2) hgens _ _ hp1
   exact ⟨π1 ∘ π2,hb1.comp hb2,fun x => by simp [hf1,hf2],by simpa [lMMp,fCD] using hp2⟩
def w2 {n:Nat} (f:BFn n) (rows:List Nat) (NN:Nat->Nat)
  (R_bfn:Nat->Nat->List (BFn n × Nat)) (findFn:Nat->List (Nat × Nat)->Bool):Prop :=
 ∀ s zs_b,findFn s (encWs rows zs_b)=true ->
  ∃ j < NN s,∃ π:(Fin n->Bool)->(Fin n->Bool),
   Ar π/\(∀ x,f (π x)=f x) /\
   (zs_b.map fun p => ((fun x => p.1 (π x)),p.2)).Perm (R_bfn s j)
lemma q86 {n:Nat} (f:BFn n) (rp shTT salt:Nat)
   (g0:List (Nat × Nat × Nat × Nat)) (hg0:vh f g0) (NN FL HT:Nat->Nat)
   (R_bfn:Nat->Nat->List (BFn n × Nat)) (Rtt:Nat->Nat->List (Nat × Nat))
   (hRtt:∀ s j,Rtt s j=DB n (R_bfn s j)) :
   w2 f (CH n rp shTT) NN R_bfn (DG shTT salt g0 Rtt NN FL HT):=by
 intro s zs_b h;unfold DG at h;simp only [v5,kg] at h
 split at h
 . rename_i h0;simp only [bAT,bNT,zh] at h0
   obtain ⟨hne,hpeq⟩:=h0;rw [hRtt] at hpeq
   exact ⟨_,j8 NN FL HT s _ hne,id,At,fun _ => rfl,
    by simpa using (zv zs_b (R_bfn s _)).1 (y5 _ _ hpeq)⟩
 . simp only [bAT,bNT,zh] at h
   obtain ⟨hne,hpeq⟩:=h;obtain ⟨π,hbij,hfix,hmg⟩:=yk hg0 zs_b
   rw [hmg] at hne hpeq;rw [hRtt] at hpeq
   exact ⟨_,j8 NN FL HT s _ hne,π,hbij,hfix,(zv _ _).1 (y5 _ _ hpeq)⟩
lemma q37 {n:Nat} (f:BFn n) (rp shTT salt:Nat)
  (path:List (List (Nat × Nat × Nat × Nat))) (hpath:∀ g ∈ path,vh f g)
  (NN FL HT:Nat->Nat) (R_bfn:Nat->Nat->List (BFn n × Nat)) (Rtt:Nat->Nat->List (Nat × Nat))
  (hRtt:∀ s j,Rtt s j=DB n (R_bfn s j)) :
  w2 f (CH n rp shTT) NN R_bfn (DJ shTT salt path Rtt NN FL HT):=by
 have hloop:∀ p:List (List (Nat × Nat × Nat × Nat)),(∀ g ∈ p,vh f g)->∀ s (zs_b:List (BFn n × Nat)),
   vm salt Rtt NN FL HT s p (DB n zs_b)=true ->
   ∃ j < NN s,∃ π:(Fin n->Bool)->(Fin n->Bool),Ar π/\(∀ x,f (π x)=f x) /\
     (zs_b.map fun q => ((fun x => q.1 (π x)),q.2)).Perm (R_bfn s j):=by
  intro p;induction p with
  | nil =>
   intro _ s zs_b h
   simp only [vm,v5,bAT,bNT,zh] at h
   obtain ⟨hne,hpeq⟩:=h;rw [hRtt] at hpeq
   exact ⟨_,j8 NN FL HT s _ hne,id,At,fun _ => rfl,
     by simpa using (zv zs_b (R_bfn s _)).1 (y5 _ _ hpeq)⟩
  | cons g rest ih =>
   intro hp s zs_b h;simp only [vm,v5] at h
   split at h
   . rename_i h0;simp only [bAT,bNT,zh] at h0
     obtain ⟨hne,hpeq⟩:=h0;rw [hRtt] at hpeq
     exact ⟨_,j8 NN FL HT s _ hne,id,At,fun _ => rfl,
      by simpa using (zv zs_b (R_bfn s _)).1 (y5 _ _ hpeq)⟩
   . obtain ⟨π1,hb1,hf1,hmg⟩:=yk (hp g (by simp)) zs_b;rw [hmg] at h
     obtain ⟨j,hj,π2,hb2,hf2,hperm⟩:=ih (fun g' hm => hp g' (Bc g hm)) s _ h
     exact ⟨j,hj,π1 ∘ π2,hb1.comp hb2,fun x => by simp [hf1,hf2],by simpa [lMMp,fCD] using hperm⟩
 intro s zs_b h;unfold DJ at h;rw [kg] at h;exact hloop path hpath s zs_b h
lemma q55 {n:Nat} (f:BFn n) (rp shTT salt:Nat)
   (gens:List (List (Nat × Nat × Nat × Nat))) (hgens:∀ g ∈ gens,vh f g)
   (aut:Nat->List (Nat × Nat × Nat × Nat)) (haut:∀ k,vh f (aut k))
   (NN FL HT PT:Nat->Nat) (R_bfn:Nat->Nat->List (BFn n × Nat)) (Rtt:Nat->Nat->List (Nat × Nat))
   (hRtt:∀ s j,Rtt s j=DB n (R_bfn s j)) :
   w2 f (CH n rp shTT) NN R_bfn (DI shTT salt gens aut Rtt NN FL HT PT):=by
 intro s zs_b h;unfold DI at h;simp only [v5,kg] at h
 split at h;· cases h
 . rename_i hne_b
   have hne:=y3 (Bool.eq_false_iff.2 hne_b)
   set j:=q85 NN FL HT s (q75 salt (q186 gens (DB n zs_b)))
   have hj:j < NN s:=j8 NN FL HT s _ hne
   set aidx:=BM (q192 (PT s) j) 23
   obtain ⟨π1,hb1,hf1,hori⟩:=q152 gens hgens zs_b
   obtain ⟨π2,hb2,hf2,hmg⟩:=yk (haut aidx) (R_bfn s j)
   rw [hRtt,hmg] at h
   have hperm_b:=(zv _ _).1 (hori.symm.trans (y5 _ _ h))
   obtain ⟨π2_inv,hleft,hright⟩:=Function.bijective_iff_has_inverse.1 hb2
   have hinv_bij:Ar π2_inv:=Function.bijective_iff_has_inverse.2 ⟨π2,hright,hleft⟩
   have hinv_fix:∀ x,f (π2_inv x)=f x:=fun x => by have:=hf2 (π2_inv x);rw [hright x] at this;exact this.symm
   refine ⟨j,hj,π1 ∘ π2_inv,hb1.comp hinv_bij,fun x => by simp [hf1,hinv_fix],?_⟩
   have hmap_inv:=hperm_b.map (fun p:BFn n × Nat => ((fun x => p.1 (π2_inv x)),p.2))
   have hrhs:(((R_bfn s j).map fun p => ((fun x => p.1 (π2 x)),p.2)).map fun p => ((fun x => p.1 (π2_inv x)),p.2))=R_bfn s j:=by
    rw [lMMp]
    have hfg:((fun p:BFn n × Nat => ((fun x => p.1 (π2_inv x)),p.2)) ∘ fun p:BFn n × Nat => ((fun x => p.1 (π2 x)),p.2))=id:=by
     funext ⟨g,tg⟩;simp only [fCD,id];congr 1;funext x;exact congrArg g (hright x)
    rw [hfg,List.map_id]
   rw [hrhs] at hmap_inv
   simpa [lMMp,fCD] using hmap_inv
lemma Fw (P:Nat->Bool) (len start:Nat) (h:span P len start=true) :
  ∀ i,start<=i->i < start+len->P i=true:=by
 induction len generalizing start with
 | zero => intro i h1 h2;omega
 | succ m ih =>
  simp only [span,bAT] at h;intro i h1 h2
  by_cases heq:i=start
  . subst heq;exact h.1
  . exact ih (start+1) h.2 i (by omega) (by omega)
lemma q179 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
  (cap:Nat) (hcap:cap<=11) (NN:Nat->Nat)
  (R_bfn:Nat->Nat->List (BFn n × Nat)) (R:Nat->Nat->List (Nat × Nat))
  (hR:∀ s j,R s j=eW rp c (R_bfn s j))
  (hTags:∀ s j,Cf (R_bfn s j))
  (findFn:Nat->List (Nat × Nat)->Bool)
  (hFind:w2 f (aR n rp c) NN R_bfn findFn)
  (hBar:∀ s ≤ cap,∀ i < NN s,bar c findFn R s i=true) :
  ∀ s ≤ cap,∀ i < NN s,
   ¬ TR f s (R_bfn s i):=by
 intro s;induction s with
 | zero =>
  intro _ i hi htr;have hb:=hBar 0 (nZL cap) i hi;obtain ⟨tg,heq⟩:=htr.inv_zero
  simp only [bar,hR,heq,encWs,lMC,AZ,hc.goalv_eq,q0] at hb;cases hb
 | succ s ih =>
  intro hs i hi htr
  have hih:=ih (by omega)
  have hb:=hBar (s+1) hs i hi
  simp only [bar,v8] at hb
  have hscan_false:Ff c s (R (s+1) i)
    (fun zs => !(findFn s zs)&&(Bu s 0||Fg c (BO s 1) zs))=false:=by simpa using hb
  have hscan_true:Ff c s (eW rp c (R_bfn (s+1) i))
    (fun zs => !(findFn s zs)&&(Bu s 0||Fg c (BO s 1) zs))=true:=by
   apply q17 hc (by omega:s<=10) (hTags (s+1) i) htr
   intro zs_b hzt htr_z
   have hnf:findFn s (eW rp c zs_b)=false:=by
    cases hf:findFn s (eW rp c zs_b)
    . rfl
    . exfalso;obtain ⟨j,hj,π,hbij,hfix,hperm⟩:=hFind s zs_b hf
      exact hih j hj (CA.perm hperm (wp π hbij hfix htr_z))
   simp only [hnf,bNF,bTA]
   cases s with
   | zero => rfl
   | succ s' =>
    simp only [q2 (Nat.succ_ne_zero s'),Bool.false_or]
    exact wj hc (by omega:s'<=10) hzt htr_z
  rw [hR,hscan_true] at hscan_false;cases hscan_false
def CW (n:Nat) (f:BFn n):List (List (Nat × Nat × Nat × Nat))->List (List (Nat × Nat))->Bool
 | [],[] => true
 | sw::sws,ps::pss =>
  kq n ps&&(q163 n ps==sw)&&(ym sw (encTT n f)==encTT n f)&&CW n f sws pss
 | _,_ => false
lemma ye (n:Nat) (f:BFn n) (gsw:List (List (Nat × Nat × Nat × Nat)))
  (gsp:List (List (Nat × Nat))) (h:CW n f gsw gsp=true) :
  ∀ sw ∈ gsw,vh f sw:=by
 induction gsw generalizing gsp with
 | nil => intro _ hm;cases hm
 | cons sw sws ih =>
  cases gsp with
  | nil => simp [CW] at h
  | cons ps pss =>
   simp only [CW,bAT,beq_iff_eq] at h
   obtain ⟨⟨⟨hv,hmk⟩,hfix⟩,hrest⟩:=h
   intro g hg;rcases List.mem_cons.1 hg with rfl | hg2
   . rw [← hmk] at hfix ⊢;exact kw f ps hv hfix
   . exact ih pss hrest g hg2
def CT (n:Nat) (f:BFn n) (aut:Nat->List (Nat × Nat × Nat × Nat)) (autp:List (List (Nat × Nat))):Bool :=
 (Bl autp.length).all fun i =>
  let ps:=autp.getD i []
  kq n ps&&(q163 n ps==aut i)&&(ym (aut i) (encTT n f)==encTT n f)
lemma q58 (n:Nat) (f:BFn n) (aut:Nat->List (Nat × Nat × Nat × Nat))
   (autp:List (List (Nat × Nat))) (h:CT n f aut autp=true) (hdef:∀ i ≥ autp.length,aut i=[]) :
   ∀ i,vh f (aut i):=by
 intro i;by_cases hi:i < autp.length
 . have h1:=List.all_eq_true.1 h i (List.mem_range.2 hi)
   simp only [bAT,beq_iff_eq] at h1
   obtain ⟨⟨hv,hmk⟩,hfix⟩:=h1;rw [← hmk] at hfix ⊢;exact kw f (autp.getD i []) hv hfix
 . rw [hdef i (by omega)];exact q138 f
def w8 (n:Nat) (f:BFn n):Bool :=
 let t:=encTT n f;!(Bu t 0)&&!(Bu t (2 ^ (2 ^ n) - 1))
lemma ju (n:Nat) (f:BFn n) (h:w8 n f=true) :
  ∃ y y':Fin n->Bool,f y≠f y':=by
 unfold w8 at h;simp only [bAT,bNT,zh] at h
 obtain ⟨hne0,hne1⟩:=h
 have hex1:∃ r < 2 ^ n,f (q1 n r)=true:=by
  by_contra hall;push Not at hall;apply hne0;apply nEQ;intro r
  rw [vr,nZT];split;exact Bool.eq_false_iff.2 (hall r ‹_›);rfl
 have hex0:∃ r < 2 ^ n,f (q1 n r)=false:=by
  by_contra hall;push Not at hall;apply hne1;apply nEQ;intro r
  rw [vr,nTB];split
  . rename_i hr;have:f (q1 n r)=true:=by cases hf:f (q1 n r);exact absurd hf (hall r hr);rfl
    simp [hr,this]
  . rename_i hr;simp [hr]
 obtain ⟨r1,_,h1⟩:=hex1;obtain ⟨r0,_,h0⟩:=hex0
 exact ⟨q1 n r1,q1 n r0,by rw [h1,h0];decide⟩
def q77 (n:Nat) (f:BFn n):Bool :=
 (AE n).all fun v =>
  (Bl (2 ^ n)).any fun r => let x:=q1 n r;f (Av x v (!x v))!=f x
lemma q44 (n:Nat) (f:BFn n) (h:q77 n f=true) :
  ∀ v:Fin n,∃ x:Fin n->Bool,f (Av x v (!x v))≠f x:=by
 intro v;have h1:=List.all_eq_true.1 h v (Be v)
 obtain ⟨r,_,hr⟩:=List.any_eq_true.1 h1;exact ⟨q1 n r,bne_iff_ne.1 hr⟩
def q147 (c:Cfg) (findFn:Nat->List (Nat × Nat)->Bool) (xs:List (Nat × Nat)) (s0:Nat):Bool :=
 findFn s0 xs||!(Bu s0 0||Fg c (BO s0 1) xs)
def Ga (n cap:Nat) (f:BFn n) (rp:Nat) (c:Cfg) (initTags:Fin n->Nat)
  (xs xstt:List (Nat × Nat)) (findFn:Nat->List (Nat × Nat)->Bool):Bool :=
 let rows:=aR n rp c
 let xs_b:=Bi fun i:Fin n => ((fun x:Fin n->Bool => x i),initTags i)
 Bw cap 11&&w3 n f rp c&&w8 n f&&q77 n f &&
 ((AE n).all fun i => Bw (initTags i) 3) &&
 (xs==encWs rows xs_b)&&(xstt==DB n xs_b) &&
 ((Bl (cap+1)).all fun s0 => Nat.blt (Bq s0 1) n||q147 c findFn xs s0)
lemma EL {n cap:Nat} (f:BFn n) (rp:Nat) (c:Cfg) (initTags:Fin n->Nat)
   (xs xstt:List (Nat × Nat)) (NN PT:Nat->Nat) (findFn:Nat->List (Nat × Nat)->Bool)
   (hBase:Ga n cap f rp c initTags xs xstt findFn=true)
   (hFind:w2 f (aR n rp c) NN
     (RgenB cap (Bi fun i:Fin n => ((fun x:Fin n->Bool => x i),initTags i)) PT) findFn)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c findFn (Rgen c.all1v cap xs PT) s i=true)
   (htag:∀ v:Fin n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (Av x v false)≠f (Av y v false)) /\
      ∀ s',Aa n (fun x => f (Av x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (Av x v false)≠f (Av y v false)) /\
      ∀ s',Aa n (fun x => f (Av x v false)) s'->cap - 2<=s')) :
   ∀ t:Nat,Aa n f t->cap+1<=t:=by
 unfold Ga at hBase
 simp only [bAT,Bx,beq_iff_eq] at hBase
 rcases hBase with ⟨⟨⟨⟨⟨⟨⟨hcap,hcfg_b⟩,hnc_b⟩,hdep_b⟩,htags_b⟩,hxs⟩,hxstt⟩,hroots⟩
 have hc:=jn n f rp c hcfg_b
 have hnc:=ju n f hnc_b
 have hdep:=q44 n f hdep_b
 set xs_b:List (BFn n × Nat):=Bi fun i:Fin n => ((fun x:Fin n->Bool => x i),initTags i)
 have hTags_xs:Cf xs_b:=fun p hp => by
   rw [List.mem_ofFn] at hp;obtain ⟨i,rfl⟩:=hp
   exact Eq.mp Bx (List.all_eq_true.1 htags_b i (Be i))
 have hlen_rows:=zl n rp c.shTT
 have hR:∀ s j,Rgen c.all1v cap xs PT s j=eW rp c (RgenB cap xs_b PT s j):=fun s j => by
   rw [hxs,hc.all1v_eq,← hlen_rows,q102]
 have hNoRun:=q179 hc cap hcap NN (RgenB cap xs_b PT) (Rgen c.all1v cap xs PT) hR
   (fun s j => q59 cap hTags_xs PT s j) findFn hFind hBar
 intro t hcirc;by_contra hlt;have hle:t<=cap:=by omega
 obtain ⟨s0,hs0,htr⟩:=q88 f cap initTags hnc hdep htag t hle hcirc
 have hroot:=List.all_eq_true.1 hroots s0 (List.mem_range.2 (by omega))
 simp only [bOT] at hroot
 rcases hroot with hlen_small | hchk
 . have hlt_n:s0+1 < n:=by simpa [Nat.blt_eq,v8] using hlen_small
   have htr_len:n<=s0+1:=by simpa using htr.len_le
   omega
 . unfold q147 at hchk;simp only [bOT] at hchk
   rcases hchk with hfound | hkill
   . rw [hxs] at hfound;obtain ⟨j,hj,π,hbij,hfix,hperm⟩:=hFind s0 xs_b hfound
     exact hNoRun s0 hs0 j hj (CA.perm hperm (wp π hbij hfix htr))
   . simp only [bNT,Ad,zh] at hkill
     obtain ⟨hs0_nz,hinl_f⟩:=hkill
     cases s0 with
     | zero => exact hs0_nz rfl
     | succ s' =>
      rw [hxs] at hinl_f;have hinl_t:=wj hc (by omega:s'<=10) hTags_xs htr
      change Fg c s' (eW rp c xs_b)=false at hinl_f
      rw [hinl_t] at hinl_f;cases hinl_f
lemma Cq {n all1tt cap:Nat} (hall:all1tt=2 ^ 2 ^ n - 1)
  (xs_b:List (BFn n × Nat)) (xstt:List (Nat × Nat)) (hxs:xstt=DB n xs_b)
  (PT:Nat->Nat) (s j:Nat) :
  Rgen all1tt cap xstt PT s j=DB n (RgenB cap xs_b PT s j):=by
 rw [hall,hxs];exact q150 cap xs_b PT s j
lemma Fv {P:Nat->Nat->Bool} {cap:Nat} {NN:Nat->Nat}
  (h:(Bl (cap+1)).all (fun s => span (P s) (NN s) 0)=true) :
  ∀ s ≤ cap,∀ i < NN s,P s i=true:=fun s hs i hi =>
 Fw (P s) (NN s) 0 (List.all_eq_true.1 h s (List.mem_range.2 (by omega))) i (nZL _) (by omega)
lemma DV {n:Nat} (f g:BFn n) (h:Bu (encTT n f) (encTT n g)=true):f=g :=
 yc (Eq.mp Bv h)
lemma EM {n cap all1tt:Nat} (f:BFn n) (rp salt:Nat) (c:Cfg) (initTags:Fin n->Nat)
  (xs xstt:List (Nat × Nat)) (g0:List (Nat × Nat × Nat × Nat)) (g0p:List (Nat × Nat))
  (NN FL HT PT:Nat->Nat)
  (hall:all1tt=2 ^ 2 ^ n - 1)
  (hxstt:xstt=DB n (Bi fun i:Fin n => ((fun x:Fin n->Bool => x i),initTags i)))
  (hg0:CW n f [g0] [g0p]=true)
  (hBase:Ga n cap f rp c initTags xs xstt
   (DG c.shTT salt g0 (Rgen all1tt cap xstt PT) NN FL HT)=true)
  (hBar:∀ s ≤ cap,∀ i < NN s,bar c (DG c.shTT salt g0 (Rgen all1tt cap xstt PT) NN FL HT) (Rgen c.all1v cap xs PT) s i=true)
  (htag:∀ v:Fin n,initTags v=0 \/
   (initTags v=1/\(∃ x y,f (Av x v false)≠f (Av y v false)) /\
    ∀ s',Aa n (fun x => f (Av x v false)) s'->cap - 1<=s') \/
   (initTags v=3/\(∃ x y,f (Av x v false)≠f (Av y v false)) /\
    ∀ s',Aa n (fun x => f (Av x v false)) s'->cap - 2<=s')) :
  ∀ t:Nat,Aa n f t->cap+1<=t :=
 EL f rp c initTags xs xstt NN PT _ hBase
  (q86 f rp c.shTT salt g0 (ye n f [g0] [g0p] hg0 g0 (by simp))
   NN FL HT _ _ (Cq hall _ xstt hxstt PT)) hBar htag
lemma EO {n cap all1tt:Nat} (f:BFn n) (rp salt:Nat) (c:Cfg) (initTags:Fin n->Nat)
  (xs xstt:List (Nat × Nat)) (gsw path:List (List (Nat × Nat × Nat × Nat))) (gsp:List (List (Nat × Nat)))
  (NN FL HT PT:Nat->Nat)
  (hall:all1tt=2 ^ 2 ^ n - 1)
  (hxstt:xstt=DB n (Bi fun i:Fin n => ((fun x:Fin n->Bool => x i),initTags i)))
  (hgen:CW n f gsw gsp=true)
  (hsub:path.all (fun g => gsw.contains g)=true)
  (hBase:Ga n cap f rp c initTags xs xstt
   (DJ c.shTT salt path (Rgen all1tt cap xstt PT) NN FL HT)=true)
  (hBar:∀ s ≤ cap,∀ i < NN s,bar c (DJ c.shTT salt path (Rgen all1tt cap xstt PT) NN FL HT) (Rgen c.all1v cap xs PT) s i=true)
  (htag:∀ v:Fin n,initTags v=0 \/
   (initTags v=1/\(∃ x y,f (Av x v false)≠f (Av y v false)) /\
    ∀ s',Aa n (fun x => f (Av x v false)) s'->cap - 1<=s') \/
   (initTags v=3/\(∃ x y,f (Av x v false)≠f (Av y v false)) /\
    ∀ s',Aa n (fun x => f (Av x v false)) s'->cap - 2<=s')) :
  ∀ t:Nat,Aa n f t->cap+1<=t:=by
 have hg:=ye n f gsw gsp hgen
 have hp:∀ g ∈ path,vh f g:=fun g hgp =>
  hg g (List.contains_iff_mem.1 (List.all_eq_true.1 hsub g hgp))
 exact EL f rp c initTags xs xstt NN PT _ hBase
  (q37 f rp c.shTT salt path hp NN FL HT _ _ (Cq hall _ xstt hxstt PT)) hBar htag
lemma EN {n cap all1tt:Nat} (f:BFn n) (rp salt:Nat) (c:Cfg) (initTags:Fin n->Nat)
  (xs xstt:List (Nat × Nat)) (gsw:List (List (Nat × Nat × Nat × Nat))) (gsp:List (List (Nat × Nat)))
  (aut:Nat->List (Nat × Nat × Nat × Nat)) (autp:List (List (Nat × Nat)))
  (NN FL HT PT:Nat->Nat)
  (hall:all1tt=2 ^ 2 ^ n - 1)
  (hxstt:xstt=DB n (Bi fun i:Fin n => ((fun x:Fin n->Bool => x i),initTags i)))
  (hgen:CW n f gsw gsp=true)
  (haut:CT n f aut autp=true)
  (hdef:∀ i ≥ autp.length,aut i=[])
  (hBase:Ga n cap f rp c initTags xs xstt
   (DI c.shTT salt gsw aut (Rgen all1tt cap xstt PT) NN FL HT PT)=true)
  (hBar:∀ s ≤ cap,∀ i < NN s,bar c (DI c.shTT salt gsw aut (Rgen all1tt cap xstt PT) NN FL HT PT) (Rgen c.all1v cap xs PT) s i=true)
  (htag:∀ v:Fin n,initTags v=0 \/
   (initTags v=1/\(∃ x y,f (Av x v false)≠f (Av y v false)) /\
    ∀ s',Aa n (fun x => f (Av x v false)) s'->cap - 1<=s') \/
   (initTags v=3/\(∃ x y,f (Av x v false)≠f (Av y v false)) /\
    ∀ s',Aa n (fun x => f (Av x v false)) s'->cap - 2<=s')) :
  ∀ t:Nat,Aa n f t->cap+1<=t :=
 EL f rp c initTags xs xstt NN PT _ hBase
  (q55 f rp c.shTT salt gsw (ye n f gsw gsp hgen)
   aut (q58 n f aut autp haut hdef) NN FL HT PT _ _ (Cq hall _ xstt hxstt PT)) hBar htag
structure Cg where
 k:Nat
 E:List (Fin k × Fin k)
 lb:Nat
def Ch (bs:List Cg):Prop :=
 ∀ b ∈ bs,∀ s:Nat,Aa b.k (gfn [] b.E) s->b.lb<=s
def q61 {n:Nat}:List (Fin n)->Bool
 | [] => true
 | a::t => !t.contains a&&q61 t
lemma q83 {n:Nat} (l:List (Fin n)) (h:q61 l=true):l.Nodup:=by
 induction l with
 | nil => exact List.nodup_nil
 | cons a t ih =>
  simp only [q61,bAT,bNT] at h
  exact List.nodup_cons.2 ⟨by simpa [AC] using h.1,ih h.2⟩
inductive GTree (n:Nat) where
 | emp
 | base (idx:Nat) (π:List Nat)
 | f0 (p:Fin n) (t:GTree n)
 | f1 (p:Fin n) (t:GTree n)
 | b2 (p:Fin n) (t0 t1:GTree n)
def CU (bs:List Cg) (n:Nat)
  (A:List (Fin (n+1))) (E:List (Fin (n+1) × Fin (n+1))) (req:Nat):GTree (n+1)->Bool
 | GTree.emp => E.isEmpty&&q61 A&&Bw req (A.length - 1)
 | GTree.base idx π =>
  match bs[idx]? with
  | none => false
  | some b =>
   if h : 0 < b.k then
    A.isEmpty&&Bw req b.lb &&
    Eu E b.E (fun i => ⟨π.getD i.1 0 % b.k,BH _ h⟩)
   else false
 | GTree.f0 p t =>
  let A':=fix0A A p;let E':=fix0E E p
  Dh A E p&&(!A'.isEmpty||!E'.isEmpty)&&CU bs n A' E' (req - 1) t
 | GTree.f1 p t =>
  let A':=fix1A A E p;let E':=fix1E A E p
  Dh A E p&&!A.contains p&&E.all (fun e => e.1!=e.2) &&
   (!A'.isEmpty||!E'.isEmpty)&&CU bs n A' E' (req - 1) t
 | GTree.b2 p t0 t1 =>
  let A0:=fix0A A p;let E0:=fix0E E p
  let A1:=fix1A A E p;let E1:=fix1E A E p
  Dh A E p&&!A.contains p&&E.all (fun e => e.1!=e.2) &&
   (!A0.isEmpty||!E0.isEmpty)&&(!A1.isEmpty||!E1.isEmpty) &&
   CU bs n A0 E0 (req - 2) t0&&CU bs n A1 E1 (req - 2) t1
lemma CV (bs:List Cg) (hbs:Ch bs) {n:Nat}
  (t:GTree (n+1)) (A:List (Fin (n+1))) (E:List (Fin (n+1) × Fin (n+1))) (req:Nat)
  (h:CU bs n A E req t=true) :
  ∀ s:Nat,Aa (n+1) (gfn A E) s->req<=s:=by
 induction t generalizing A E req with
 | emp =>
  simp only [CU,bAT,List.isEmpty_iff] at h
  rcases h with ⟨⟨rfl,hnd⟩,hle⟩
  intro s hs;have h1:=q176 A (q83 A hnd) s hs
  have h2:req<=A.length - 1:=Eq.mp Bx hle;omega
 | base idx π =>
  unfold CU at h
  cases hb:bs[idx]? with
  | none => rw [hb] at h;cases h
  | some b =>
   rw [hb] at h;dsimp only at h
   split at h
   . rename_i hk
     simp only [bAT,List.isEmpty_iff] at h
     rcases h with ⟨⟨rfl,hle⟩,hiso⟩
     have hbmem:b ∈ bs:=List.mem_of_getElem? hb
     intro s hs
     have h1:=q191 E b.E (fun i => ⟨π.getD i.1 0 % b.k,BH _ hk⟩) hiso (hbs b hbmem) s hs
     have h2:req<=b.lb:=Eq.mp Bx hle;omega
   . cases h
 | f0 p t ih =>
  simp only [CU,bAT] at h
  rcases h with ⟨⟨hdep,hnc⟩,hsub⟩
  intro s hs;have h1:=q190 A E p (fix0A A p) (fix0E E p) (req - 1) hdep rfl rfl hnc (ih _ _ _ hsub) s hs;omega
 | f1 p t ih =>
  simp only [CU,bAT] at h
  rcases h with ⟨⟨⟨⟨hdep,hpA⟩,hloop⟩,hnc⟩,hsub⟩
  intro s hs;have h1:=q189 A E p (fix1A A E p) (fix1E A E p) (req - 1) hdep hpA hloop rfl rfl hnc (ih _ _ _ hsub) s hs;omega
 | b2 p t0 t1 ih0 ih1 =>
  simp only [CU,bAT] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hdep,hpA⟩,hloop⟩,hnc0⟩,hnc1⟩,hsub0⟩,hsub1⟩
  intro s hs
  have h1:=q155 A E p (fix0A A p) (fix0E E p) (fix1A A E p) (fix1E A E p) (req - 2)
   hdep hpA hloop rfl rfl rfl rfl hnc0 hnc1 (ih0 _ _ _ hsub0) (ih1 _ _ _ hsub1) s hs;omega
def CX (bs:List Cg) (n cap:Nat) (E:List (Fin (n+1) × Fin (n+1)))
  (initTags:Fin (n+1)->Nat) (trees:List (GTree (n+1))):Bool :=
 (AE (n+1)).all fun v =>
  let tg:=initTags v
  let E0:=fix0E E v
  let tr:=trees.getD v.1 GTree.emp
  Bu tg 0 ||
  (Bu tg 1&&!E0.isEmpty&&CU bs n [] E0 (cap - 1) tr) ||
  (Bu tg 3&&!E0.isEmpty&&CU bs n [] E0 (cap - 2) tr)
lemma CY (bs:List Cg) (hbs:Ch bs) {n cap:Nat}
   (f:BFn (n+1)) (E:List (Fin (n+1) × Fin (n+1))) (initTags:Fin (n+1)->Nat)
   (trees:List (GTree (n+1)))
   (hf:Bu (encTT (n+1) f) (encTT (n+1) (gfn [] E))=true)
   (h:CX bs n cap E initTags trees=true) :
   ∀ v:Fin (n+1),initTags v=0 \/
     (initTags v=1/\(∃ x y,f (Av x v false)≠f (Av y v false)) /\
      ∀ s',Aa (n+1) (fun x => f (Av x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (Av x v false)≠f (Av y v false)) /\
      ∀ s',Aa (n+1) (fun x => f (Av x v false)) s'->cap - 2<=s'):=by
 have hfeq:f=gfn [] E:=DV _ _ hf
 intro v
 have hv:=List.all_eq_true.1 h v (Be v)
 simp only [bOT,bAT] at hv
 rcases hv with (h0 | ⟨⟨h1,hnc⟩,htr⟩) | ⟨⟨h3,hnc⟩,htr⟩
 . exact Ca (Eq.mp Bv h0)
 . refine Cb (Ca ⟨Eq.mp Bv h1,?_,?_⟩)
   . have hres:(fun x => f (Av x v false))=gfn [] (fix0E E v):=by
      rw [hfeq];exact zo [] E v
     obtain ⟨x,y,hxy⟩:=q99 [] (fix0E E v) (by simp [hnc])
     exact ⟨x,y,by simpa [congrFun hres] using hxy⟩
   . intro s' hs'
     have hres:(fun x => f (Av x v false))=gfn [] (fix0E E v):=by
      rw [hfeq];exact zo [] E v
     rw [hres] at hs';exact CV bs hbs _ [] (fix0E E v) (cap - 1) htr s' hs'
 . refine Cb (Cb ⟨Eq.mp Bv h3,?_,?_⟩)
   . have hres:(fun x => f (Av x v false))=gfn [] (fix0E E v):=by
      rw [hfeq];exact zo [] E v
     obtain ⟨x,y,hxy⟩:=q99 [] (fix0E E v) (by simp [hnc])
     exact ⟨x,y,by simpa [congrFun hres] using hxy⟩
   . intro s' hs'
     have hres:(fun x => f (Av x v false))=gfn [] (fix0E E v):=by
      rw [hfeq];exact zo [] E v
     rw [hres] at hs';exact CV bs hbs _ [] (fix0E E v) (cap - 2) htr s' hs'
lemma Dc (bs:List Cg) (hbs:Ch bs) {n req:Nat}
  (f:BFn (n+1)) (E:List (Fin (n+1) × Fin (n+1))) (t:GTree (n+1))
  (hf:Bu (encTT (n+1) f) (encTT (n+1) (gfn [] E))=true)
  (h:CU bs n [] E req t=true) :
  ∀ s:Nat,Aa (n+1) f s->req<=s:=by
 rw [DV _ _ hf]
 exact CV bs hbs t [] E req h
lemma CS (b:Cg) (bs:List Cg)
  (hb:∀ s:Nat,Aa b.k (gfn [] b.E) s->b.lb<=s)
  (hbs:Ch bs):Ch (b::bs):=fun x hx => by
 rcases List.mem_cons.1 hx with rfl | hx2;exact hb;exact hbs x hx2
lemma CR {k lb:Nat} (f:BFn k) (E:List (Fin k × Fin k))
  (hf:Bu (encTT k f) (encTT k (gfn [] E))=true)
  (h:∀ s:Nat,Aa k f s->lb<=s) :
  ∀ s:Nat,Aa k (gfn [] E) s->lb<=s:=by
 rw [← DV _ _ hf];exact h
def a1t3:=0xff
def a1t6:=0xffffffffffffffff
def a1t7:=0xffffffffffffffffffffffffffffffff
def tv0:=0xaaaaaaaaaaaaaaaa
def tv1:=0xcccccccccccccccc
def tv2:=0xf0f0f0f0f0f0f0f0
def tv3:=0xff00ff00ff00ff00
def tv4:=0xffff0000ffff0000
def tv5:=0xffffffff00000000
def tv6:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def tv7:=0xcccccccccccccccccccccccccccccccc
def tv8:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def tv9:=0xff00ff00ff00ff00ff00ff00ff00ff00
def tv10:=0xffff0000ffff0000ffff0000ffff0000
def tv11:=0xffffffff00000000ffffffff00000000
def tv12:=0xffffffffffffffff0000000000000000
def sw0:Nat×Nat×Nat×Nat:=(2,0x30,0xc,0xc3)
def sw1:Nat×Nat×Nat×Nat:=(1,0x44,0x22,0x99)
def sw9:Nat×Nat×Nat×Nat:=(16,0xffff00000000,0xffff0000,0xffff00000000ffff)
def sw10:Nat×Nat×Nat×Nat:=(2,0x3030303030303030,0xc0c0c0c0c0c0c0c,0xc3c3c3c3c3c3c3c3)
def sw11:Nat×Nat×Nat×Nat:=(8,0xff000000ff0000,0xff000000ff00,0xff0000ffff0000ff)
def sw12:Nat×Nat×Nat×Nat:=(1,0x4444444444444444,0x2222222222222222,0x9999999999999999)
def sw13:Nat×Nat×Nat×Nat:=(28,0xf0f0f0f00000000,0xf0f0f0f0,0xf0f0f0f00f0f0f0f)
def sw14:Nat×Nat×Nat×Nat:=(7,0x5500550055005500,0xaa00aa00aa00aa,0xaa55aa55aa55aa55)
def sw15:Nat×Nat×Nat×Nat:=(4,0xf000f000f000f00,0xf000f000f000f0,0xf00ff00ff00ff00f)
def sw23:Nat×Nat×Nat×Nat:=(32,0xffffffff0000000000000000,0xffffffff00000000,0xffffffff0000000000000000ffffffff)
def sw24:Nat×Nat×Nat×Nat:=(8,0xff000000ff000000ff000000ff0000,0xff000000ff000000ff000000ff00,0xff0000ffff0000ffff0000ffff0000ff)
def sw28:Nat×Nat×Nat×Nat:=(1,0x44444444444444444444444444444444,0x22222222222222222222222222222222,0x99999999999999999999999999999999)
def mk0:=0x9e3779b97f4a7c15f39cc0605cedc835
def mk1:=0x3fffffffff
def mk2:=0x1ff
def mk3:=0x3f
def mk4:=0x1
def mk5:=0x1d
def mk6:=0x20
def mk7:=0x2
def mk8:=0xffffffffffffffffffffffffffffffffffffffffff
def mk9:=0x3ffffffffffff
def mk10:=0x3fffffff
def mk11:=0x1041041
def mk12:=0x1d75d75d
def mk13:=0x20820820
def mk15:=0xfffffffffffffffffffffffffffffffffffffffffffff
def mk16:=0xfffffffff
def mk17:=0x41041041
def mk18:=0x75d75d75d
def mk19:=0x820820820
def mk20:=0x41
def mk21:=0x82
def mk22:=0x75d
def mk23:=0x820
def mk30:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mk31:=0x3fffffffffffffffffff
def mk73:=0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mk74:=0x3fffffffffffffffffffffffffffffffffff
def mk75:=0x3ffffffffffffffffffffff
def mk76:=0x1041041041041041041041
def mk77:=0x1d75d75d75d75d75d75d75d
def mk78:=0x20820820820820820820820
def mk79:=0x82082082
def E0:List (Fin 3×Fin 3):=[(0,1),(0,2),(1,2)]
abbrev f0:=gfn [] E0
def r0:=0x101081828304042060a0c1850c18286061418404041010804202
def x0:=[(0x2a934f2e54,0),(0x332596daa1,0),(0x3c0e39f50a,0)]
def xt0:=[(0xaa,0),(0xcc,0),(0xf0,0)]
def c0:Cfg:=⟨9,18,24,30,mk1,0x3a071ffe00,mk2,mk3,mk4,mk5,mk6,mk4,mk7,mk5,mk6⟩
def N0:Nat->Nat
 | 3=>1
 | _=>0
def L0:Nat->Nat
 | 3=>0
 | _=>0
def H0:Nat->Nat
 | 3=>0x790df1
 | _=>0
def P0:Nat->Nat
 | 3=>0x0
 | _=>0
def g0_0:=[sw0]
def g0_1:=[sw1]
def gs0:=[g0_0,g0_1]
def pa0:=[g0_0,g0_1,g0_0,g0_1,g0_0]
lemma b0_ok:(Bl 4).all (fun s=>span ((bar c0 (DJ c0.shTT mk0 pa0 (Rgen a1t3 3 xt0 P0) N0 L0 H0) (Rgen c0.all1v 3 x0 P0)) s) (N0 s) 0)=true:=by decide +kernel
lemma lb0:∀ t,Aa 3 f0 t->4<=t:=EO f0 r0 mk0 c0 (fun _=>0) x0 xt0 gs0 pa0 [[(1,2)],[(0,1)]] N0 L0 H0 P0 rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (Fv b0_ok) (fun _=>Ca rfl)
def E1:List (Fin 5×Fin 5):=[(0,1),(0,4),(1,2),(2,3),(3,4)]
abbrev f1:=gfn [] E1
def r1:=0x404a162a0c8080a446180404a110c0c404246030c20045180644282123018622606060644c0c0c0c8981818191303030322606060668c982a44e1a30346161c346062c2c3860654991160ca142850a122448912142850a142448912242850a1428a1220281284880508485091008a090a100942440502
def c1:Cfg:=⟨50,100,130,136,mk8,0xffeaf8c81c71c71c7ffffffffffffc000000000000,mk9,mk10,mk11,mk12,mk13,mk4,mk7,mk5,mk6⟩
def E2:List (Fin 5×Fin 5):=[(0,1),(0,2),(0,3),(0,4),(1,2),(3,4)]
abbrev f2:=gfn [] E2
def r2:=0x8041060614808024449818045060614201244430520200911260202021418624045180644501246088930188890a0cc06222428330188890a0cc0622242833018e1a3044e1a3024b0e0c14b0e0c0ca9322345890a0ca142850a142448912244860c183060c142850a14280811828401284880124281012830201284880c1420202
def c2:Cfg:=⟨50,100,136,148,mk15,0xffeaeae81c71c71c71c7ffffffffffffc000000000000,mk9,mk16,mk17,mk18,mk19,mk20,mk21,mk22,mk23⟩
def r3:=0xa0170f148504042060a0c88470904854209c12120c60270909064405c12120c50470909060804106061410108182832805c241214202021418648483090a0d2120c2428348483090a0d2120c2428378d162474c8d1272a4c8978d5a2e58992a42a3830574cd9233c68b13243830372ad4a33a64a8d162428370e1c3870e18b162c58b154a952a54a8e1c3870e1c38506045488502628488170c582a50890a0222810170c58213860a11203020170a94223860a0c1420202
def E4:List (Fin 6×Fin 6):=[(0,1),(0,2),(1,3),(2,4),(3,5),(4,5)]
abbrev f4:=gfn [] E4
def r4:=0x40460e1a0d00824c0528040460a0a0c80442c029410090a80628301245018560a0a0a0a0d828282828360a0a0a0a0d828282828360a0a0a0a0dcb864c582c52a1b3464c581c2c5172c54a541a1c2929d3858a941a1519b344c70b140d3a5464c6870a0d3264c9932642850a14284c993264c992448912244860c183060c326091120304884c9112140303044c9112140483024264c1222404814264c1118244014c911121818202
def x4:=[(0xaaaaaaaaaaaaaaaa4c04ca2930c30c30e4840432f57fc0fff000921010cbd500,0),(0xcccccccccccccccc94a9404ea14514514828a9c43fed7f000fc020a2a71000b5,0),(0xf0f0f0f0f0f0f0f038029302528a28a28131f0bfc233bf00003f04c7c20008ce,0),(0xff00ff00ff00ff00393300940514514531c13fd89b820003f03fc70400626e08,0),(0xffff0000ffff000000c02500ca28a28a3e3fc11f1c040003ffc0f800047c7010,0),(0xffffffff0000000002500c300c30c30c3ffe3e2020383ffc000000f8f88080e0,0)]
def xt4:=[(tv0,0),(tv1,0),(tv2,0),(tv3,0),(tv4,0),(tv5,0)]
def c4:Cfg:=⟨78,156,186,192,mk30,0xffffffa8fcf8eca81c71c71c7fffffffffffffffffffc0000000000000000000,mk31,mk10,mk11,mk12,mk13,mk4,mk7,mk5,mk6⟩
def N4:Nat->Nat
 | 6=>1
 | 7=>1
 | _=>0
def L4:Nat->Nat
 | 6=>0
 | 7=>0
 | _=>0
def H4:Nat->Nat
 | 6=>0x3a0f39
 | 7=>0x3a0f39
 | _=>0
def P4:Nat->Nat
 | 6=>0x0
 | 7=>0x0
 | _=>0
def gs4:=[[sw11,sw10],[sw13,sw14],[sw9,sw15,sw12]]
def au4:Nat->List (Nat×Nat×Nat×Nat)
 | 0=>[]
 | _=>[]
def ap4:List (List (Nat×Nat)):=[[]]
lemma b4_ok:(Bl 8).all (fun s=>span ((bar c4 (DI c4.shTT mk0 gs4 au4 (Rgen a1t6 7 xt4 P4) N4 L4 H4 P4) (Rgen c4.all1v 7 x4 P4)) s) (N4 s) 0)=true:=by decide +kernel
lemma lb4:∀ t,Aa 6 f4 t->8<=t:=EN f4 r4 mk0 c4 (fun _=>0) x4 xt4 gs4 [[(3,4),(1,2)],[(2,5),(0,3)],[(4,5),(2,3),(0,1)]] au4 ap4 N4 L4 H4 P4 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun i hi=>by rcases Nat.exists_eq_add_of_le (show 1<=i from hi) with ⟨k,rfl⟩;rw [nAC];rfl) (by decide +kernel) (Fv b4_ok) (fun _=>Ca rfl)
def r5:=0x20202141862021030506091108182832208a060a0c901281828314246060a0c80840c141860a0c060a0d828301828360a0c060a0d828301828360a0c060a0d828301828360a0c060a0d828301828360a0c060a0da3262c162a52a1a3262c0e1a326162a52a0e1a32613252c5470d0c153232c4c70b0c0d2a32a4c68b0a0d2244891224448912244890a142850a12850a14285091224489122244891224460c183060c142850a142848912244892848890182848848890a0182848848890a02848890448491114241014884a1118242014888a121828202
def bsT2:List Cg:=[⟨3,E0,4⟩,⟨6,E4,8⟩]
lemma hT2:Ch bsT2:=(CS _ _ lb0 (CS _ _ lb4 (fun _ h=>by cases h)))
def E13:List (Fin 7×Fin 7):=[(0,1),(0,2),(0,3),(1,2),(1,4),(3,5),(4,6),(5,6)]
def f13:BFn 7:=fun x => (x 0&&x 1)||(x 0&&x 2)||(x 0&&x 3)||(x 1&&x 2)||(x 1&&x 4)||(x 3&&x 5)||(x 4&&x 6)||(x 5&&x 6)
def r13:=0x1121489928304052264a0c40148b12890808085061900883864a8302a65c9c6a08414181854805106061410108182834411085061850144a01894445a060a0e010458095040220e012a22018418185220a0d0064a08a981828318052280a2520242141868080c505180a028940312c1414120c24283c1414120c24283c1414120c24283c1414120c24283c1414120c24283c1414120c24283c1414120c24283e9c7864c58705cb1528d0d9ab464c58703c70b1528b96ac54a546832344a4bc72e162a52a0c899d1a2b54c94a8e0c1674686d99b24c8cf1a2c4c90e0c0e6cb93161b54a8ce992a345890a0e64c993264c993254a952a54a952a0c183060c18305a3468d1a3468d18b162c58b162c512244891224488e1c3870e1c3871a3160911214070c14224264a91121418070c0c142264a9112141808850282d18b048890a0220654282c5121222810199120b462c12213860a112030201992a44484d12223860a0c1420202
def x13:=[(0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa934d338e0234d33934c0293aa34ce000070707070707074420400428b364a447fffc0003fc03fc000110810010a2cd929110000,0),(0x33333333333333333333333333333333259404c04ce3a58ea94a00e4d50130131919191919191908048249c10c9bfffd242403fc000003fc00201209270432600004909,0),(0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c0e38e94039594e54038002500eaa502a0a0a0a0a0a0a0a91491490120fff4a9a5acbfc0003fc0003fe4524524048000d2a696b2,3),(0x3fc03fc03fc03fc03fc03fc03fc03fc000025013fc80000250004c001894028024242424242424018e1fe0bff81203138373fffc00000003fc06387f820020480c4e0dc,3),(0x3fffc0003fffc0003fffc0003fffc0000000000094000000061300094000032550505050505050e1f018ffdc212073e01380000003fffc03ff87c06000708481cf804e0,3),(0x3fffffffc00000003fffffffc00000003e38e025000a00a0ca0c9400003284c0a0a0a0a0a0a0a0fe0fff011fc1c07c001c00000003fffffc03f80000047f0701f000700,3),(0x3fffffffffffffffc0000000000000000000000e3a000000002532832800094cc0c0c0c0c0c0c0ffffe0fe200e038003e003fffffc00000000003f83f880380e000f800,3)]
def xt13:=[(tv6,0),(tv7,0),(tv8,3),(tv9,3),(tv10,3),(tv11,3),(tv12,3)]
def c13:Cfg:=⟨142,284,374,410,mk73,0x3ffffffffffffaba3ffb3ffa3bbb3aba071c71c71c71c71c71c71c71c71c71c7fffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000,mk74,mk75,mk76,mk77,mk78,mk17,mk79,mk18,mk19⟩
def N13:Nat->Nat
 | 6=>1
 | 7=>7
 | 8=>67
 | 9=>19
 | 10=>1
 | _=>0
def L13:Nat->Nat
 | 6=>0
 | 7=>3
 | 8=>7
 | 9=>5
 | 10=>0
 | _=>0
def H13:Nat->Nat
 | 6=>0xfc41e9
 | 7=>0xd3826cd24293c422208fd01167d39b2d95d5297c53
 | 8=>0xfff01af85b54f7291af5760cf44d7ff37491f274bbf137a8eda210e64aede084dfde827ed99244d73462d24293cd7bedcccbefc206bfc1bcd7bfaf1bb4670eb464fbb1a43cadf40cad6a66acd8369f17119c86009966ff97476c954d4d92c7fb91c53e8b9aaf88d1e584d25a7ce53474744b72da52721b1271003170988d6c79e06a29a164be0c63bf88605d215dd15a59201f5904db56ba4c5699414d308449ee09326c072c3e042c29ff213d4c1a758f190ed318a4a814d6ad1447ca13ed5b0d89c30d4d8506dddc
 | 9=>0xff214ef37491e084dfdeccc1de3065d36537d24293a668d69c4f27947e81814d0564466556ba4c4ad4c44a767727e90f2227c11a758f14d6ad
 | 10=>0xd24293
 | _=>0
def P13:Nat->Nat
 | 6=>0x49d
 | 7=>0x5851000000000000fccd000040510000a43d0000188200004099
 | 8=>0x48a20000246200002482000040aa00001c82000030b40000383e0000209a00001caa000018010000307400002c3e0000484a0000445600000000000038d200002cd200000052000048ca0000285600003c7200000cca0000287a0000189b000038ca00003c6200001c9a0000403e0000007a00004862000040d2000000010000183b000028da00001c3e000044da00003c3e000028a20000443e0000404a00003c4a000020d2000044cd0000483e0000283e0000009a000040010000487200002c56000040820000302800001c6200003c9a000028ca0000203e0000243e00000035000040620000300100001cd200004075000030240000185300000042000040ca0000183900004401
 | 9=>0x3c000000b4000000740000002c0000008c0000000700000000000000840000004c0000009c0000006c0000005400000028000000050000000b00000002000000c40000000100000024
 | 10=>0x0
 | _=>0
def tg13:Fin 7->Nat | 0=>0 | 1=>0 | 2=>3 | 3=>3 | 4=>3 | 5=>3 | 6=>3
def g13:=[sw23,sw24,sw28]
lemma CQ:(Bl 11).all (fun s=>span ((bar c13 (DG c13.shTT mk0 g13 (Rgen a1t7 10 xt13 P13) N13 L13 H13) (Rgen c13.all1v 10 x13 P13)) s) (N13 s) 0)=true:=by decide +kernel
lemma lb13:∀ t,Aa 7 f13 t->11<=t:=EM f13 r13 mk0 c13 tg13 x13 xt13 g13 [(5,6),(3,4),(0,1)] N13 L13 H13 P13 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (Fv CQ) (CY bsT2 hT2 f13 E13 tg13 [.emp,.emp,.base 1 [0,1,0,2,3,4,5],.f0 5 (.b2 6 (.f0 4 (.base 0 [0,1,2])) (.f0 4 (.base 0 [0,1,2]))),.f0 6 (.b2 5 (.f0 3 (.base 0 [0,1,2])) (.f0 3 (.base 0 [0,1,2]))),.f0 3 (.b2 6 (.f0 4 (.base 0 [0,1,2])) (.f0 4 (.base 0 [0,1,2]))),.f0 4 (.b2 5 (.f0 3 (.base 0 [0,1,2])) (.f0 3 (.base 0 [0,1,2])))] (by decide +kernel) (by decide))
def bsX:List Cg:=[⟨7,E13,11⟩]
lemma hX:Ch bsX:=(CS _ _ (CR f13 E13 (by decide +kernel) lb13) (fun _ h=>by cases h))
lemma cjA:∀ s:Nat,Aa 9 (fun x:Fin 9->Bool=>(x 0&&x 4)||(x 1&&x 5)||(x 0&&x 6)||(x 2&&x 6)||(x 2&&x 7)||(x 3&&x 7)||(x 0&&x 8)||(x 1&&x 8)||(x 3&&x 8)||(x 4&&x 8)) s->14<=s:=Dc bsX hX (n:=8) (req:=14) (fun x:Fin 9->Bool=>(x 0&&x 4)||(x 1&&x 5)||(x 0&&x 6)||(x 2&&x 6)||(x 2&&x 7)||(x 3&&x 7)||(x 0&&x 8)||(x 1&&x 8)||(x 3&&x 8)||(x 4&&x 8)) [(0,4),(1,5),(0,6),(2,6),(2,7),(3,7),(0,8),(1,8),(3,8),(4,8)] (GTree.b2 5 (GTree.f0 1 (GTree.base 0 [0,0,5,4,2,0,3,6,1])) (GTree.f0 1 (GTree.base 0 [0,0,5,4,2,0,3,6,1]))) (by decide +kernel) (by decide +kernel)
end Cert

open Maj.EdgeFn Maj.Helpers.Readers PEqualNP.MetaComplexity

private def base (x : Fin 10 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 5) || (x 2 && x 8) ||
  (x 5 && x 9) || (x 6 && x 8) || (x 6 && x 9) || (x 7 && x 9) || (x 8 && x 9)

private def target (x : Fin 10 → Bool) : Bool :=
  base x || (x 7 && (x 3 || x 4)) || (x 3 && x 4)

private def pair : Finset (Fin 10) := {3, 4}

private lemma base_update3 (x : Fin 10 → Bool) (b : Bool) : base (Function.update x 3 b) = base x := by
  simp [base]

private lemma base_update4 (x : Fin 10 → Bool) (b : Bool) : base (Function.update x 4 b) = base x := by
  simp [base]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma deep_target : DeepHyp target pair := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy b
    simp [pair] at hy
    rcases hy with rfl | rfl <;> cases b
    all_goals exact ⟨(fun _ => false), (fun i => decide (i = 0 ∨ i = 1)), by decide +kernel⟩
  · intro y hy z hz hne
    simp [pair] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact (hne rfl).elim
    · rintro ⟨a,b,h⟩
      have h0 := h (fun _ => false)
      have h1 := h (fun i => decide (i = 7))
      cases a <;> cases b <;> simp [target, base, set2, Function.update_apply] at h0 h1
    · rintro ⟨a,b,h⟩
      have h0 := h (fun _ => false)
      have h1 := h (fun i => decide (i = 7))
      cases a <;> cases b <;> simp [target, base, set2, Function.update_apply] at h0 h1
    · exact (hne rfl).elim
  · intro y hy x hx
    have hg : base x = false := by simpa [target, zeroOn, pair, base] using hx
    simp [pair] at hy
    rcases hy with rfl | rfl
    · let x' := Function.update (Function.update x 3 false) 4 (!x 7)
      refine ⟨x', ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp [pair] at hi
        simp [x', Function.update_of_ne hi.1, Function.update_of_ne hi.2]
      · simp [x']
      · cases h7 : x 7 <;> simp [target, base_update3, base_update4, x', hg, h7]
      · cases h7 : x 7 <;> simp [target, base_update3, base_update4, x', hg, h7]
    · let x' := Function.update (Function.update x 4 false) 3 (!x 7)
      refine ⟨x', ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp [pair] at hi
        simp [x', Function.update_of_ne hi.1, Function.update_of_ne hi.2]
      · simp [x']
      · cases h7 : x 7 <;> simp [target, base_update3, base_update4, x', hg, h7]
      · cases h7 : x 7 <;> simp [target, base_update3, base_update4, x', hg, h7]
  · intro x hx
    have hg : base x = true := by simpa [target, zeroOn, pair, base] using hx
    simp [target, hg]
  · decide +kernel

private def falseBase (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 4) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) ||
  (x 2 && x 7) || (x 3 && x 7) || (x 0 && x 8) || (x 1 && x 8) ||
  (x 3 && x 8) || (x 4 && x 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma lower_false {p : Fin 10} (hp : p ∈ pair) (s : ℕ)
    (h : HasCircuitSize 10 (fun x => target (Function.update x p false)) s) : 14 ≤ s := by
  simp [pair] at hp
  rcases hp with rfl | rfl
  · let π : Fin 10 → Fin 9 := ![2,7,6,0,5,3,4,1,0,8]
    have hr := Maj.Helpers.PermInputs.relabel_size π _ s h
    have eq : (fun x : Fin 9 → Bool => target (Function.update (x ∘ π) 3 false)) = falseBase := by
      funext x; revert x; decide +kernel
    rw [eq] at hr
    exact Cert.cjA s hr
  · let π : Fin 10 → Fin 9 := ![2,7,6,5,0,3,4,1,0,8]
    have hr := Maj.Helpers.PermInputs.relabel_size π _ s h
    have eq : (fun x : Fin 9 → Bool => target (Function.update (x ∘ π) 4 false)) = falseBase := by
      funext x; revert x; decide +kernel
    rw [eq] at hr
    exact Cert.cjA s hr

private def core (x : Fin 9 → Bool) : Bool := Cert.f13 (fun i => x i.castSucc.castSucc)
private def coreOne (x : Fin 9 → Bool) : Bool := core x || x 7
private def coreTwo (x : Fin 9 → Bool) : Bool := coreOne x || x 8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma lower_two (s : ℕ) (h : HasCircuitSize 9 coreTwo s) : 13 ≤ s := by
  let k := s - 2
  have hp : HasCircuitSize 9 coreTwo (k + 2) := by
    obtain ⟨c, hc, hs, he⟩ := h
    exact ⟨c, hc, by dsimp [k]; omega, he⟩
  have h1 := Maj.Helpers.Forest.one_gate_at 8 coreTwo 8 false (k+1)
    ⟨fun _ => false, by decide +kernel⟩
    ⟨(fun _ => false), (fun _ => true), by decide +kernel⟩ hp
  have eq1 : (fun x : Fin 9 → Bool => coreTwo (Function.update x 8 false)) = coreOne := by
    funext x; revert x; decide +kernel
  rw [eq1] at h1
  have h0 := Maj.Helpers.Forest.one_gate_at 8 coreOne 7 false k
    ⟨fun _ => false, by decide +kernel⟩
    ⟨(fun _ => false), (fun _ => true), by decide +kernel⟩ h1
  let π : Fin 9 → Fin 7 := ![0,1,2,3,4,5,6,0,0]
  have hr := Maj.Helpers.PermInputs.relabel_size π _ k h0
  have eq0 : (fun x : Fin 7 → Bool => coreOne (Function.update (x ∘ π) 7 false)) = Cert.f13 := by
    funext x; revert x; decide +kernel
  rw [eq0] at hr
  have hb := Cert.lb13 k hr
  dsimp [k] at hb
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma lower_true {p : Fin 10} (hp : p ∈ pair) (s : ℕ)
    (h : HasCircuitSize 10 (fun x => target (Function.update x p true)) s) : 13 ≤ s := by
  simp [pair] at hp
  rcases hp with rfl | rfl
  · let π : Fin 10 → Fin 9 := ![6,5,4,0,7,3,2,8,1,0]
    have hr := Maj.Helpers.PermInputs.relabel_size π _ s h
    have eq : (fun x : Fin 9 → Bool => target (Function.update (x ∘ π) 3 true)) = coreTwo := by
      funext x; revert x; decide +kernel
    rw [eq] at hr
    exact lower_two s hr
  · let π : Fin 10 → Fin 9 := ![6,5,4,7,0,3,2,8,1,0]
    have hr := Maj.Helpers.PermInputs.relabel_size π _ s h
    have eq : (fun x : Fin 9 → Bool => target (Function.update (x ∘ π) 4 true)) = coreTwo := by
      funext x; revert x; decide +kernel
    rw [eq] at hr
    exact lower_two s hr

private theorem lower (s : ℕ) (h : HasCircuitSize 10 target s) : 17 ≤ s := by
  obtain ⟨p, hp, (⟨k, hk, hf⟩ | ⟨k, hk, ht⟩)⟩ := Maj.stmtML_final 9 target pair s deep_target (by decide +kernel) h
  · have := lower_false hp k hf
    omega
  · have := lower_true hp k ht
    omega

end PEqualNP.Outside.L_meta_136270

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_136270 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 5) || (x 2 && x 8) || (x 3 && x 4) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 9) || (x 6 && x 8) || (x 6 && x 9) || (x 7 && x 9) || (x 8 && x 9)) t → 17 ≤ t := by
  have eq : (fun x : Fin 10 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 5) || (x 2 && x 8) || (x 3 && x 4) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 9) || (x 6 && x 8) || (x 6 && x 9) || (x 7 && x 9) || (x 8 && x 9)) = PEqualNP.Outside.L_meta_136270.target := by
    funext x; revert x; decide +kernel
  rw [eq]
  exact PEqualNP.Outside.L_meta_136270.lower

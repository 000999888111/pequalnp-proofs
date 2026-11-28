import PEqualNP.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
namespace PEqualNP.Outside.L_meta_55733
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
namespace ForestCore
def pn (a b : Nat) : Nat := a * 1000000000000000000 + b
open PEqualNP.CircuitLowerBounds
private def word80 (xs : List Nat) : Nat :=
  xs.foldl (fun a b => (a <<< 80) ||| b) 0
abbrev Sig := BitVec 512
def zero : Sig := 0
def one : Sig := BitVec.allOnes 512
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 512
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
def inputs : List Sig := [(BitVec.ofNat 512 (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)),(BitVec.ofNat 512 (0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc)),(BitVec.ofNat 512 (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0)),(BitVec.ofNat 512 (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00)),(BitVec.ofNat 512 (0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000)),(BitVec.ofNat 512 (0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000)),(BitVec.ofNat 512 (0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000)),(BitVec.ofNat 512 (0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000)),(BitVec.ofNat 512 (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000))]
def graph : Sig := (BitVec.ofNat 512 (0xfffffffffffffffffffffffffffefffefffffffefffffffcfefefafaeeccaa00fffffffffffffffffffffffffffefffefffffffefffffffcfefefafaeeccaa00))
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 3) || (x 1 && x 4) || (x 0 && x 5) || (x 2 && x 5) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 5 && x 7) || (x 6 && x 7)
theorem edge_table : ∀ r : Row, bit r graph = edge (sample r) := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = inputs.map (bit r) := by
  rw [←input_list]
  rw [List.map_ofFn]
  rfl
theorem table_eval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates inputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega
theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i,(asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws,(column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]
theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]
theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig),(∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))
theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h
theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he
theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he
def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))
theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h
abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2
def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))
theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by
  simpa [allowedB,allowed] using h
def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)
theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1)
    (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]
    exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)
def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none
theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction
def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih
def poolCut (u : Bool) (d : Sig) (L k p : Nat) (pool ws : List Sig) :=
  decide (k+p < L+ws.countP (isMaskedConstant d)) && ws.all (availableB u d pool)
theorem poolCut_sound {u raw T d L} (slice : Slice u raw T d L) (cs : List Choice)
    {pool ws cap} (built : makePool u d raw cs = some pool)
    (nd : ws.Nodup) (cut : poolCut u d L cap cs.length pool ws = true) :
    Impossible u T cap ws.toFinset := by
  intro k hk h
  obtain ⟨f,roots,dom,base,nc,lo⟩ := slice
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) base cs built
  simp only [poolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
  obtain ⟨ineq,all⟩ := cut
  have coveredS : supply u bank ((ws.map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact availableB_sound dom hs (List.all_eq_true.mp all a ha)
  have b := projected_bound f (list_run h ws nd rfl) nc hr coveredS lo
  have massLo := count_constants dom ws
  have hu := ineq
  simp only [Nat.zero_add] at b
  omega
abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)
theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]
theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp
theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _
theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl
def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm
def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) :
    Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)
def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))
theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩
theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL
theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) :
    Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL
def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩
def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)
theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  exact ok.1
theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run
  omega
def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)
theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩
def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 8).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def typeWord (t : Nat) : Sig := bin (t/81) (inputs.getD (t/9 % 9) zero) (inputs.getD (t % 9) zero)
def varsX (m : Nat) : List Sig := if m<512 then vars m else vars m ++ [typeWord (m/512-1)]
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else zero
def qG_ (m : Nat) : Sig :=
  let x := vertex m
  if m.testBit 8 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 0 &&& x 6) ||| (x 0 &&& x 7) ||| (x 2 &&& x 4) ||| (x 2 &&& x 5) ||| (x 2 &&& x 6) ||| (x 2 &&& x 7) ||| (x 3 &&& x 5) ||| (x 3 &&& x 6) ||| (x 3 &&& x 7) ||| (x 4 &&& x 5) ||| (x 4 &&& x 6) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7)
  else (x 0 &&& x 3) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
def cube0 : Nat → Nat
  | 0 => 0xff
  | 1 => 0x55
  | 2 => 0x33
  | 3 => 0x11
  | 4 => 0xf
  | 5 => 0x5
  | 6 => 0x3
  | _ => 0x1
def cube3 : Nat → Nat
  | 0 => 0x101010101010101
  | 1 => 0x1000100010001
  | 2 => 0x10100000101
  | 3 => 0x100000001
  | 4 => 0x1010101
  | 5 => 0x10001
  | 6 => 0x101
  | _ => 0x1
def cube6 : Nat → Nat
  | 0 => (0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001)
  | 1 => (0x1000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001)
  | 2 => (0x100000000000000010000000000000000000000000000000000000000000000010000000000000001)
  | 3 => (0x10000000000000000000000000000000000000000000000000000000000000001)
  | 4 => (0x1000000000000000100000000000000010000000000000001)
  | 5 => (0x100000000000000000000000000000001)
  | 6 => 0x10000000000000001
  | _ => 0x1
def subcube (z o : Nat) : Sig :=
  let fixed := z ||| o
  if z &&& o != 0 then zero else
    BitVec.ofNat 512 ((cube0 (fixed &&& 7)*cube3 ((fixed >>> 3) &&& 7)*cube6 ((fixed >>> 6) &&& 7)) <<< o)
def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)
def supportPairs (t : Nat) (mask : Nat) : List (Sig × Row × Row) :=
  (selected mask).map fun (i,a) =>
    let r := if t/81==2 && i==t/9 % 9 then 1 <<< (t % 9) else if t/81==2 && i==t % 9 then 1 <<< (t/9 % 9) else 0
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))
def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := 1 <<< ((hints >>> (4*i)) &&& 15)
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))
def properB (T : Sig) := T != zero && T != one
theorem qP_ (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
def colFree (m z o : Nat) := m ^^^ (m &&& (z ||| o))
def chartGoal (m : Nat) : Sig := qG_ m
def rawMask (m : Nat) (c : ColumnInfo) : Nat := m % 512+512*(c.1/512)
def columnPairs (m z s : Nat) (G : Sig) : List (Sig × Row × Row) :=
  if m.testBit 8 then
    (selected s).map fun (i,a) =>
      let v := 1 <<< i
      let candidates := (0 :: (List.range 8).map (fun j => 1 <<< j))
      let r := (candidates.find? fun r =>
        bit (Fin.ofNat 512 r) G != bit (Fin.ofNat 512 (r ||| v)) G).getD 0
      (a, Fin.ofNat 512 r, Fin.ofNat 512 (r ||| v))
  else supportPairs (z/512+80) s
def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let (z,o,q,s,L) := c
  let ms := fixRows z o
  let raw := rawMask m c
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := columnPairs m z s G
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G &&
    (movedWord ms (subcube z o)==one) &&
    (if q=0 then checkEssential G (varsX free) xs && decide (L ≤ count-1)
     else properB (qG_ q) &&
       checkLift (fixRows (colFree free q 0) 0) G (varsX free) (varsX q) (qG_ q) xs &&
       decide (L ≤ prior q+count))
theorem col_sound {u} {m : Nat} (c : ColumnInfo) (prior : Nat → Nat)
    (valid : ∀ q, Lower u (varsX q) (qG_ q) (prior q))
    (ok : colCheck m c prior = true) : Slice u (varsX (rawMask m c)) (chartGoal m) (subcube c.1 c.2.1) c.2.2.2.2 := by
  revert ok
  obtain ⟨z,o,q,s,L⟩ := c
  intro ok
  let ms := fixRows z o
  let raw := rawMask m (z,o,q,s,L)
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := columnPairs m z s G
  change (((properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G) &&
    (movedWord ms (subcube z o)==one)) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (qP_ _ ok.1.1.1)
  intro p bank hr ha
  have hh := ok.2
  by_cases hq : q=0
  · simp only [colCheck,hq,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lower_count (qP_ _ ok.1.1.1) xs hh.1 p bank hr ha)
  · simp only [colCheck,hq,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lift_ok hh.1.2 (qP_ _ ok.1.1.1) (qP_ _ hh.1.1) (valid q) p bank hr ha)
def carryOK (old rep : Nat) (swaps : List Nat) :=
  (properB (qG_ old) && plainWord (qG_ old) && (varsX old).all plainWord) && properB (qG_ rep) &&
    checkMap (swaps.map swapRows) (varsX old) (qG_ old) (varsX rep) (qG_ rep)
theorem carry_of {u old rep L swaps} (ok : carryOK old rep swaps = true)
    (h : Lower u (varsX rep) (qG_ rep) L) : Lower u (varsX old) (qG_ old) L := by
  simp only [carryOK,Bool.and_eq_true] at ok
  exact lower_map ok.2 (qP_ _ ok.1.1.1.1) ok.1.1.1.2 ok.1.1.2 (qP_ _ ok.1.2) h
def boundsBefore (entries : List (Nat × Nat)) (q : Nat) :=
  ((entries.find? (fun a => a.1 == q)).map Prod.snd).getD 0
theorem before_sound {u} (entries : List (Nat × Nat))
    (sound : ∀ e ∈ entries, Lower u (varsX e.1) (qG_ e.1) e.2) (q : Nat) :
    Lower u (varsX q) (qG_ q) (boundsBefore entries q) := by
  unfold boundsBefore
  cases h : entries.find? (fun a => a.1 == q) with
  | none => exact fun _ _ _ _ => Nat.zero_le _
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have hit : (fun a : Nat × Nat => a.1 == q) e = true := List.find?_some (p:=fun a : Nat × Nat => a.1 == q) (a:=e) h
    have eq : e.1=q := beq_iff_eq.mp hit
    simpa only [Option.map_some,Option.getD_some,eq] using sound e he
abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2
def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True
theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩
theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true
       else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) :=
        fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)
def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)
theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1
def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he
abbrev Bits := BitVec 152
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals
def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 152 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 152 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 152 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 152 → Row) (x : Decor) := x.2 = pairSig r s x.1
def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)
theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  rw [h]
  unfold bv
  split_ifs <;> simp [hj]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]
def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)
def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[dbin ((bits >>> 8) &&& 3) a b])
theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)
def asRow (cols : Nat → Bits) (i : Fin 152) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel
theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨by omega,rfl⟩
  next => contradiction
theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
def liftGoal (m : Nat) (v : Nat → Bits) : Bits :=
  let x := fun j => if m.testBit j then v j else 0
  if m.testBit 8 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 0 &&& x 6) ||| (x 0 &&& x 7) ||| (x 2 &&& x 4) ||| (x 2 &&& x 5) ||| (x 2 &&& x 6) ||| (x 2 &&& x 7) ||| (x 3 &&& x 5) ||| (x 3 &&& x 6) ||| (x 3 &&& x 7) ||| (x 4 &&& x 5) ||| (x 4 &&& x 6) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7)
  else (x 0 &&& x 3) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (qG_ m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  by_cases ht : m.testBit 8 = true
  · simp only [bit,qG_,liftGoal,if_pos ht,BitVec.getLsbD_and,BitVec.getLsbD_or,
      pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),
      pos 4 (by decide),pos 5 (by decide),pos 6 (by decide),pos 7 (by decide)]
  · simp only [bit,qG_,liftGoal,if_neg ht,BitVec.getLsbD_and,BitVec.getLsbD_or,
      pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),
      pos 4 (by decide),pos 5 (by decide),pos 6 (by decide),pos 7 (by decide)]
abbrev Cov := Bits × Bits × Bits
def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1,(z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))
def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)
def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))
private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl
private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl
private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl
private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2
theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]
def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb
theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha
theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))
theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl
def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩
def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0
def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)
theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact scalarPoolCut_sound (pValid _ hp) nd ok
abbrev CovPair := Cov × Bool
def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)
def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b
theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)
theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length =
      ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]
def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)
abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))
def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 152 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)
def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov u ws,pools,links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact closeChild_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc test k hk h
def testPair (ctx : NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem opsOf_mem {u d} (h : allowed u d) : d ∈ opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [opsOf]
  · cases u <;> simp [opsOf]
  · simp [opsOf]
  · simp [opsOf]
def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
    bs.all (fun b => (opsOf ctx.2.2.2.1.2).all (testPair ctx a b))
def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs
theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => h.1 b bm d (opsOf_mem hd)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => h.1 a haTail d (opsOf_mem hd)
      · exact ih h.2 haTail hbTail
theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2
theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]
theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail
theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,mem_delone wn,mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩
theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all
theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto
theorem node_sound {u raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov u ws,pools,links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : testPair (cap,ws.length,ws,preCov u ws,pools,links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (testPair_at test ka kb)
  rcases all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)
theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm
def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]
def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k hk run
abbrev Packing := Nat × Nat × Nat × Nat × Nat × Nat × Nat × (Nat → Nat)
def emptyPacking : Packing := (0,0,0,0,0,0,0,fun _ => 0)
def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)
def lookupWord (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 16 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none
def lookupShort (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 4 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none
abbrev Forest := Nat × Nat × (Nat → Bits × Bits) × List ColumnInfo × List (List Nat) ×
  (Nat → Packing) × (Nat → Nat → Option (Nat × Nat))
def Forest.mask (g : Forest) : Nat := g.1
def Forest.mode (g : Forest) : Bool := !(g.1.testBit 10)
def Forest.cap (g : Forest) : Nat := g.2.1
def Forest.samples (g : Forest) : Nat → Bits × Bits := g.2.2.1
def Forest.cols (g : Forest) : List ColumnInfo := g.2.2.2.1
def Forest.autos (g : Forest) : List (List Nat) := g.2.2.2.2.1
def Forest.levels (g : Forest) : Nat → Packing := g.2.2.2.2.2.1
def Forest.index (g : Forest) : Nat → Nat → Option (Nat × Nat) := g.2.2.2.2.2.2
def wiresOf (g : Forest) :=
  let ws := rawDecor g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)
  ws
theorem wires_faithful (g : Forest) : ∀ a ∈ wiresOf g,
    faithful (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2) a := by
  exact raw_faithful g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)
def targetOf (g : Forest) := chartGoal g.mask
def chartSamples (m : Nat) (v : Nat → Bits) :=
  liftGoal m v
theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := by
  exact bit_liftGoal m v i
theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 152) (hq : chartSamples m q = 0) :
    properPairs (chartGoal m) (asRow p) (asRow q) := by
  intro i
  simp only [chart_bit,hp,hq,BitVec.getLsbD_allOnes,i.isLt,decide_true,BitVec.getLsbD_zero]
  simp
def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w::ws => if bits &&& 1 == 1 then w::selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws
theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons a ws ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)
def prefixWidth (d : Nat) := 10*(d-1)
def denseRowWidth (d flags : Nat) := flags % 16 + (if d=0 then 0 else 10) + flags/16
def denseRowStart (d raw dict : Nat) :=
  (dict % 65536)*prefixWidth d + (dict/65536)*(raw+d)
def forestRecord (tab : Packing) (raw i : Nat) : Nat :=
  let (_,d,_,dict,flags,_,marker,word) := tab
  let width := 10*d+raw+d
  if marker<1024 then packedAt word (i*width) width else
    let off := denseRowStart d raw dict+i*denseRowWidth d flags
    let pre := packedAt word off (flags % 16)
    let lastBits := if d=0 then 0 else 10
    let last := packedAt word (off+flags % 16) lastBits
    let mask := packedAt word (off+flags % 16+lastBits) (flags/16)
    let base := (dict % 65536)*prefixWidth d
    packedAt word (pre*prefixWidth d) (prefixWidth d) |||
      (last <<< prefixWidth d) ||| (packedAt word (base+mask*(raw+d)) (raw+d) <<< (10*d))
def storedDepth (_g : Forest) (depth : Nat) := depth
def readNode (g : Forest) (k i : Nat) : Nat × List Decor × List Decor :=
  let raw := wiresOf g
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*storedDepth g depth
  let width := len+raw.length+depth
  let recp := forestRecord (g.levels k) raw.length i
  let stored := recp &&& ((1 <<< len)-1)
  let ops := stored
  let bank := decodeBank depth ops raw
  (ops,bank,selectLive (recp >>> len) bank)
def getFieldV (x pos width : Nat) := (x >>> pos) &&& ((1 <<< width)-1)
def chosenSteps (bank : List Decor) (ops paid : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let more := chosenSteps bank (ops >>> 10) (paid >>> 1) n
    if paid &&& 1 == 0 then more else
      (getFieldV ops 8 2,(bank.getD (ops &&& 15) defaultDecor).1,
        (bank.getD (getFieldV ops 4 4) defaultDecor).1) :: more
def buildRule (g : Forest) (ops d : Nat) (bank : List Decor) (idx paid : Nat) : Option BoundPool :=
  (g.cols[idx]?).bind fun ci =>
    materialize g.mode (varsX (rawMask g.mask ci)) (chosenSteps bank ops paid d) (subcube ci.1 ci.2.1) ci.2.2.2.2
theorem buildRule_sound (g : Forest)
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    {i ops depth bank paid c} (h : buildRule g ops depth bank i paid = some c) :
    ValidPool g.mode (vars g.mask) (targetOf g) c := by
  unfold buildRule at h
  cases e : g.cols[i]? with
  | none => simp [e] at h
  | some ci =>
    simp only [e,Option.bind_some] at h
    apply materialize_sound _ h
    exact cols ci (List.mem_of_getElem? e)
def getPairs (data : Nat → Nat) (w v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | n+1,pos =>
    let x := packedAt data pos (w+v)
    (x &&& ((1 <<< w)-1),x >>> w) :: getPairs data w v n (pos+w+v)
def forceDatum {α : Type} : Nat → (Nat → α) → α
  | 0, next => next 0
  | n+1, next => next (n+1)
def readSortedHints (data : Nat → Nat) (dict cw d gapBits : Nat) :
    Nat → Nat → Nat → List (Nat × Nat)
  | 0,_,_ => []
  | left+1,st,first =>
    forceDatum st fun pos => forceDatum first fun base =>
    forceDatum (packedAt data pos 32) fun head =>
    forceDatum (Nat.log2 (head ^^^ (head+1))) fun ones =>
    forceDatum (base+(ones <<< gapBits)+packedAt data (pos+ones+1) gapBits) fun key =>
    forceDatum (packedAt data (dict+key*(cw+d)) (cw+d)) fun pair =>
      (pair &&& ((1 <<< cw)-1),pair >>> cw) ::
        readSortedHints data dict cw d gapBits left (pos+ones+1+gapBits) (key+1)
def promoteHints {α : Type} (a b : Nat) (xs : List α) : List α :=
  let rec collect : List α → Nat → List α → List α → List α → List α
    | [],_,first,second,other => first ++ second ++ other.reverse
    | x::tail,i,first,second,other =>
      if i=a then collect tail (i+1) [x] second other
      else if i=b then collect tail (i+1) first [x] other
      else collect tail (i+1) first second (x::other)
  collect xs 0 [] [] []
def forestHints (tab : Packing) (raw i : Nat) : List (Nat × Nat) :=
  let (num,d,cw,dict,flags,ow,marker,data) := tab
  if marker<1024 then
    let start := num*(10*d+raw+d)
    let pos := start+num*ow+packedAt data (start+i*ow) ow
    getPairs data cw d (packedAt data pos 6) (pos+6+marker)
  else
    let off := denseRowStart d raw dict + num*denseRowWidth d flags
    let pairs := off+num*ow
    let priority := decide (4096≤marker)
    let pos := pairs+(marker-(if priority then 4096 else 1024))*(cw+d)+packedAt data (off+i*ow) ow
    let n := packedAt data pos 5
    let gap := packedAt data (pos+5) 3
    if !priority || decide (n≤1) then readSortedHints data pairs cw d gap n (pos+8) 0 else
      let width := (n-1).log2+1
      let a := packedAt data (pos+8) width
      let b := if n=2 then 1-a else packedAt data (pos+8+width) width
      let extra := if n=2 then width else 2*width
      let xs := readSortedHints data pairs cw d gap n (pos+8+extra) 0
      promoteHints a b xs
def stateSet (g : Forest) (k i : Nat) := (readNode g k i).2.2.map Prod.fst
def linkedSet (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Sig) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).map fun perm => (stateSet g k pair.1).map (movedWord (perm.map swapRows).reverse)
theorem linkedSet_sound (g : Forest) (k : Nat)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (earlier : ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset)
    {pair out} (h : linkedSet g k pair = some out) :
    Impossible g.mode (targetOf g) k out.toFinset := by
  unfold linkedSet at h
  split at h
  · contradiction
  next valid =>
    cases e : g.autos[pair.2]? with
    | none => simp [e] at h
    | some perm =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst out
      exact rotate_excluded (earlier _ (by omega)) _ (names _ (List.mem_of_getElem? e))
def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  decide values.Nodup && !(values.contains (targetOf g)) &&
    (if k=0 then true else testAll (k,ws.length,ws,preCov g.mode ws,rules,ls) ws)
theorem nodeVerified_sound (g : Forest) (k i : Nat)
    (samples : properPairs (targetOf g) (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2))
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (prior : k>0 → ∀ j < (g.levels (k-1)).1, Impossible g.mode (targetOf g) (k-1) (stateSet g (k-1) j).toFinset)
    (checked : nodeVerified g k i = true) : Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [nodeVerified,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem] at checked
  have hN := checked.1.1
  have hT : targetOf g ∉ stateSet g k i := by simpa [stateSet] using checked.1.2
  by_cases h0 : k=0
  · subst k
    intro t lo h
    have ht : t=0 := by omega
    subst t
    generalize he : (stateSet g 0 i).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact hT (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  apply node_sound (raw:=vars g.mask) samples _ hN hT _ _ (by simpa only [h0,if_false] using checked.2)
  · intro v hv
    apply decode_faithful _ _ _ _ _ (wires_faithful g) v
    exact (selectLive_sub _ _).subset hv
  · intro p hp
    obtain ⟨⟨a,b⟩,_,h⟩ := List.mem_filterMap.mp hp
    exact buildRule_sound g cols h
  · intro tag xs hx
    have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using hx
    obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
    exact linkedSet_sound g _ names (prior (by omega)) h
def block (g : Forest) (k start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => nodeVerified g k (start+n) && block g k start n
theorem block_at {g k start n} (h : block g k start n=true) (j : Nat) (lo : start≤j) (hi : j<start+n) :
    nodeVerified g k j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at h
    by_cases eq : j=start+n
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)
theorem block_merge {g k start a b} (h : block g k start a=true)
    (h' : block g k (start+a) b=true) : block g k start (a+b)=true := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    simp only [block,Bool.and_eq_true] at h'
    simp only [Nat.add_succ,block,Bool.and_eq_true]
    exact ⟨by simpa [Nat.add_assoc] using h'.1,ih h'.2⟩
def checkedTables (g : Forest) (top : Nat) :=
  ∀ k ≤ top, block g k 0 (g.levels k).1 = true
def graphValid (g : Forest) (prior : Nat → Nat) :=
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 152) &&
  (chartSamples g.mask (fun j => (g.samples j).2) == 0) &&
  g.cols.all (fun c => colCheck g.mask c prior) &&
  g.autos.all (fun p => autoOK (targetOf g) (p.map swapRows))
theorem forest_all (g : Forest) (top : Nat) (prior : Nat → Nat)
    (lower : ∀ q, Lower g.mode (varsX q) (qG_ q) (prior q))
    (geometry : graphValid g prior = true) (rows : checkedTables g top) :
    ∀ k ≤ top, ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [graphValid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at geometry
  intro k
  induction k with
  | zero =>
    intro hk i hi
    apply nodeVerified_sound g 0 i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2 (by omega)
    exact block_at (rows 0 hk) i (by omega) (by omega)
  | succ k ih =>
    intro hk i hi
    apply nodeVerified_sound g _ i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2
      (fun _ => by simpa using ih (by omega))
    exact block_at (rows _ hk) i (by omega) (by omega)
def indexedRoot (g : Forest) (k i : Nat) (ws : List Sig) :=
  decide (i < (g.levels k).1) && sameWords (stateSet g k i) ws
theorem root_index {g top prior k i ws} (low : ∀ q, Lower g.mode (varsX q) (qG_ q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g top) (le : k ≤ top)
    (idx : indexedRoot g k i ws = true) : Impossible g.mode (targetOf g) k ws.toFinset := by
  simp only [indexedRoot,Bool.and_eq_true,decide_eq_true_eq] at idx
  rw [←sameWords_sound idx.2]
  exact forest_all g top prior low geom blocks _ le i idx.1
theorem lower_forest {g prior i hints} (low : ∀ q, Lower g.mode (varsX q) (qG_ q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g g.cap)
    (idx : indexedRoot g g.cap i (vars g.mask) = true) (hp : properB (targetOf g) = true)
    (ess : checkEssential (targetOf g) (vars g.mask) (graphPairs g.mask hints) = true)
    (all : (graphPairs g.mask hints).map Prod.fst = vars g.mask) :
    Lower g.mode (vars g.mask) (targetOf g) (g.cap+1) := by
  apply lower_impossible (qP_ _ hp) (essential_plain ess).1 (essential_plain ess).2 _ (root_index low geom blocks (Nat.le_refl _) idx)
  intro a ha
  apply essential_ok ess a
  rw [all]
  exact List.mem_toFinset.mpr ha
def Known (u : Bool) (entries : List (Nat × Nat)) := ∀ e ∈ entries, Lower u (varsX e.1) (qG_ e.1) e.2
def extendKnown (old : List (Nat × Nat)) (L : Nat) (carries : List (Nat × List Nat)) :=
  carries.map (fun v => (v.1,L)) ++ old
theorem extend_ok {u old L m carries} (previous : Known u old)
    (main : Lower u (varsX m) (qG_ m) L)
    (ok : carries.all (fun v => carryOK v.1 m v.2) = true) :
    Known u (extendKnown old L carries) := by
  intro e he
  rcases List.mem_append.mp he with hx | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact carry_of (List.all_eq_true.mp ok _ hv) main
  · exact previous e h
theorem baseKnown : Known true [] := by simp [Known]
theorem known_down {u es} (h : Known true es) : Known u es := fun e he => lower_down (h e he)
def lanePlace (v : Nat) (upper : Nat) := 2^153*upper+v
def combineLanes {α : Type} (f : α → Bits) : List α → Nat
  | [] => 0
  | x::xs => lanePlace (f x).toNat (combineLanes f xs)
def units : Nat → Nat
  | 0 => 0
  | n+1 => lanePlace 1 (units n)
theorem laneSmall (x : Bits) : x.toNat < 2^153 :=
  lt_trans x.isLt (by decide +kernel)
theorem place_and (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u &&& lanePlace b.toNat v = lanePlace (a &&& b).toNat (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_and,Nat.testBit_and]
theorem place_or (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ||| lanePlace b.toNat v = lanePlace (a ||| b).toNat (u ||| v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_or,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_or,Nat.testBit_or]
theorem place_xor (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ^^^ lanePlace b.toNat v = lanePlace (a ^^^ b).toNat (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_xor,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_xor,Nat.testBit_xor]
theorem lanes_and {α} (f g : α → Bits) (xs) :
    combineLanes f xs &&& combineLanes g xs = combineLanes (fun x => f x &&& g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_and,ih]
theorem lanes_or {α} (f g : α → Bits) (xs) :
    combineLanes f xs ||| combineLanes g xs = combineLanes (fun x => f x ||| g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_or,ih]
theorem lanes_xor {α} (f g : α → Bits) (xs) :
    combineLanes f xs ^^^ combineLanes g xs = combineLanes (fun x => f x ^^^ g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_xor,ih]
def fullMarks (r packed : Nat) := ((packed+r) >>> 152) &&& r
theorem unit_bit (n i : Nat) (hi : i<n) : (units n).testBit (153*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [units,lanePlace,Nat.testBit_two_pow_mul_add _ (by decide +kernel : 1 < 2^153)]
    cases i with
    | zero => simp
    | succ i =>
      have di : 153*(i+1)-153=153*i := by omega
      have ge : ¬153*(i+1)<153 := by omega
      simp only [ge,ite_false,di]
      exact ih _ (by omega)
set_option maxRecDepth 8192 in
theorem guardBit (a : Bits) : (a.toNat+1).testBit 152 = (a==BitVec.allOnes 152) := by
  by_cases h : a=BitVec.allOnes 152
  · subst a
    decide +kernel
  · have lim := a.isLt
    have ne : a.toNat ≠ 2^152-1 := by
      intro eq
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_allOnes] using eq
    have lt : a.toNat+1<2^152 := by omega
    rw [Nat.testBit_eq_false_of_lt lt]
    exact (beq_eq_false_iff_ne.mpr h).symm
set_option maxRecDepth 8192 in
theorem mark_at {α} (f : α → Bits) (xs : List α) (i : Nat) (hi : i<xs.length) :
    (fullMarks (units xs.length) (combineLanes f xs)).testBit (153*i) =
      (f xs[i]==BitVec.allOnes 152) := by
  simp only [fullMarks,Nat.testBit_and,Nat.testBit_shiftRight,unit_bit _ _ hi,Bool.and_true]
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [combineLanes,List.length_cons,units,lanePlace]
    have sum (u v x : Nat) : 2^153*u+x+(2^153*v+1)=2^153*(u+v)+(x+1) := by omega
    rw [sum,Nat.testBit_two_pow_mul_add _ (show (f a).toNat+1<2^153 from by have := (f a).isLt; omega)]
    have hi' : i < xs.length+1 := hi
    cases i with
    | zero => simpa using guardBit (f a)
    | succ i =>
      have ge : ¬153*(i+1)+152<153 := by omega
      have di : 153*(i+1)+152-153=153*i+152 := by omega
      simp only [ge,ite_false,di,List.getElem_cons_succ]
      apply ih i (by omega)
abbrev PackedSig := Nat × Nat
abbrev PackedCov := Nat × Nat × Nat
def packedSig {α} (s : α → Signals) (xs : List α) : PackedSig :=
  (combineLanes (fun x => (s x).1) xs,combineLanes (fun x => (s x).2) xs)
def packedCov {α} (c : α → Cov) (xs : List α) : PackedCov :=
  (combineLanes (fun x => (c x).1) xs,combineLanes (fun x => (c x).2.1) xs,
   combineLanes (fun x => (c x).2.2) xs)
def packedColumn (d : Bool) (a : PackedSig) :=
  if d then a.1 ^^^ (a.1 &&& a.2) else a.1 ^^^ a.2
theorem xor_meet (a b : Bits) : a ^^^ (a &&& b) = a &&& ~~~b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
theorem packed_column {α} (s : α → Signals) (xs : List α) (d : Bool) :
    packedColumn d (packedSig s xs) = combineLanes (fun x => column d (s x)) xs := by
  cases d <;> simp only [packedColumn,packedSig,column,Bool.false_eq_true,ite_false,ite_true,lanes_and,lanes_xor,xor_meet]
def packedOp (op : Nat) (a b : PackedSig) : PackedSig :=
  if op=0 then (a.1 &&& b.1,a.2 &&& b.2) else if op=1 then (a.1 ||| b.1,a.2 ||| b.2)
  else if op=2 then (a.1 ^^^ (a.1 &&& b.1),a.2 ^^^ (a.2 &&& b.2))
  else (b.1 ^^^ (b.1 &&& a.1),b.2 ^^^ (b.2 &&& a.2))
theorem packed_op {α} (a b : α → Decor) (xs : List α) (op : Nat) :
    packedOp op (packedSig (fun x => (a x).2) xs) (packedSig (fun x => (b x).2) xs) =
    packedSig (fun x => (dbin op (a x) (b x)).2) xs := by
  by_cases h0 : op=0
  · simp only [packedOp,h0,ite_true,packedSig,lanes_and,dbin,bv]
  by_cases h1 : op=1
  · simp [packedOp,h1,packedSig,lanes_or,dbin,bv]
  by_cases h2 : op=2
  · simp [packedOp,h2,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv]
  · have e (x y : Bits) : ~~~x &&& y = y &&& ~~~x := BitVec.and_comm _ _
    simp only [packedOp,h0,h1,h2,ite_false,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv,e]
def takePacked (c : PackedCov) (a b : Nat) (ka kb : Bool) :=
  let without1 := fun w => c.1 ^^^ (c.1 &&& (c.2.1 &&& w))
  let without2 := c.1 ^^^ (c.1 &&& ((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b))))
  if ka then (if kb then c.1 else without1 b)
  else if kb then without1 a else without2
theorem takePacked_ok {α} (c : α → Cov) (a b : α → Bits) (xs : List α) (ka kb : Bool) :
    takePacked (packedCov c xs) (combineLanes a xs) (combineLanes b xs) ka kb =
    combineLanes (fun x => restCov (c x) (a x) (b x) ka kb) xs := by
  cases ka <;> cases kb <;>
    simp only [takePacked,packedCov,lanes_and,lanes_or,lanes_xor,xor_meet,restCov,takeOne,takeTwo,
      Bool.false_eq_true,ite_false,ite_true]
def contextWire (c : NodeContext) (i : Nat) := c.2.2.1.getD i defaultDecor
def checkAt (c : NodeContext) (i j op : Nat) (ka kb : Bool) :=
  let a := contextWire c i
  let b := contextWire c j
  evalMove c op a b (dbin op a b) ka kb
def combField (c : NodeContext) (d ka kb : Bool) (op i j : Nat) :=
  let a := contextWire c i
  let b := contextWire c j
  restCov c.2.2.2.1.1 (column d a.2) (column d b.2) ka kb |||
    column d (dbin op a b).2
def onMarks {α : Type} (f : α → Bool) (mask : Nat) : List α → Bool
  | [] => true
  | x::xs => if mask=0 then true else
    ((mask &&& 1 == 0) || f x) && onMarks f (mask >>> 153) xs
theorem marked_ok {α} (f : α → Bool) (mask : Nat) (xs : List α) (i : Nat) (hi : i<xs.length)
    (bitOn : mask.testBit (153*i)=true) (ok : onMarks f mask xs=true) : f xs[i]=true := by
  induction xs generalizing mask i with
  | nil => simp at hi
  | cons x xs ih =>
    have ne : mask≠0 := by intro e; simp [e] at bitOn
    simp only [onMarks,ne,ite_false,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    cases i with
    | zero =>
      have nonzero : mask &&& 1 ≠ 0 := by
        intro he
        have at0 := congrArg (fun n : Nat => n.testBit 0) he
        simp only [Nat.testBit_and] at at0
        change mask.testBit 0=true at bitOn
        simp [bitOn] at at0
      exact ok.1.resolve_left nonzero
    | succ i =>
      apply ih (mask:=mask >>> 153) (i:=i) (by simpa using hi) _ ok.2
      simpa only [Nat.testBit_shiftRight,Nat.mul_succ,Nat.add_comm] using bitOn
abbrev Batch := Nat × Nat × Nat × List PackedSig × PackedCov
def makeBatch (k n : Nat) (xs : List NodeContext) : Batch :=
  (k,n,units xs.length,(List.range n).map (fun i => packedSig (fun c => (contextWire c i).2) xs),
    packedCov (fun c => c.2.2.2.1.1) xs)
def laneWire (b : Batch) (i : Nat) := b.2.2.2.1.getD i (0,0)
theorem laneWire_at (k n) (xs) {i : Nat} (h : i<n) :
    laneWire (makeBatch k n xs) i = packedSig (fun c => (contextWire c i).2) xs := by
  simp [laneWire,makeBatch,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,h]
theorem masked_comp (d x : Sig) : masked d (neg x) = d ^^^ masked d x := by
  apply bit_ext
  intro r
  simp only [masked,neg,bit,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_xor,r.isLt,decide_true,Bool.true_and]
  cases d.getLsbD r.val <;> cases x.getLsbD r.val <;> rfl
def constantLoss (p : Decor → Bool) (a : Decor) (keep : Bool) :=
  if keep then 0 else (p a).toNat
theorem lossBound (p : Decor → Bool) (ws : List Decor) (a : Decor) (keep : Bool) :
    ws.countP p ≤ (delOne ws a keep).countP p + constantLoss p a keep := by
  cases keep
  · simp only [delOne,Bool.false_eq_true,ite_false,constantLoss,List.countP_erase]
    split
    next h => simp [h.2]; omega
    next => omega
  · simp [delOne,constantLoss]
theorem keptCount (p : Decor → Bool) (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    ws.countP p - constantLoss p a ka - constantLoss p b kb ≤
    (delTwo ws a b ka kb).countP p := by
  have h1 := lossBound p ws a ka
  have h2 := lossBound p (delOne ws a ka) b kb
  simp only [delTwo]
  omega
noncomputable def force {β : Type} (n : Nat) (f : Nat → β) : β := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
theorem force_eq {β : Type} (n : Nat) (f : Nat → β) : force n f = f n := by cases n <;> rfl
noncomputable def forceMap {α β : Type} (f : α → Nat) (l : List α) : (List Nat → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => force (f a) fun x => ih fun xs => k (x::xs)) l
theorem forceMap_eq {α β : Type} (f : α → Nat) (l : List α) (k : List Nat → β) : forceMap f l k = k (l.map f) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change force (f a) (fun x => forceMap f l fun xs => k (x::xs)) = _
    rw [force_eq,ih]
    rfl
def nmask (d : Nat) (a : Sig) : Nat := Nat.land a.toNat d
noncomputable def anyEq (m : Nat) (l : List Nat) : Bool := List.rec false (fun v _ ih => or (Nat.beq m v) ih) l
def nconst (d m : Nat) : Bool := or (Nat.beq m 0) (Nat.beq m d)
noncomputable def navail (u : Bool) (d : Nat) (pm : List Nat) (m : Nat) : Bool :=
  or (or (nconst d m) (anyEq m pm)) (and u (anyEq (Nat.xor d m) pm))
theorem nmask_eq (d a : Sig) : nmask d.toNat a = (masked d a).toNat := (BitVec.toNat_and _ _).symm
theorem beq_toNat (a b : Sig) : Nat.beq a.toNat b.toNat = (a==b) := by
  rw [Bool.eq_iff_iff,Nat.beq_eq,beq_iff_eq]
  exact BitVec.toNat_inj
theorem nconst_eq (d a : Sig) : nconst d.toNat (nmask d.toNat a) = isMaskedConstant d a := by
  rw [nmask_eq]
  have e : Nat.beq (masked d a).toNat 0 = (masked d a == zero) := by
    have z0 : zero.toNat=0 := by simp [zero]
    rw [←beq_toNat,z0]
  rw [nconst,e,beq_toNat]
  rfl
theorem anyEq_eq (x d : Sig) (pool : List Sig) : anyEq x.toNat (pool.map (nmask d.toNat)) = (pool.map (masked d)).any (fun v => v==x) := by
  induction pool with
  | nil => rfl
  | cons a l ih =>
    change or (Nat.beq x.toNat (nmask d.toNat a)) (anyEq x.toNat (l.map (nmask d.toNat))) = _
    rw [ih,nmask_eq,beq_toNat,List.map_cons,List.any_cons,Bool.beq_comm]
theorem navail_eq (u : Bool) (d a : Sig) (pool : List Sig) :
    navail u d.toNat (pool.map (nmask d.toNat)) (nmask d.toNat a) = availableB u d pool a := by
  have x : Nat.xor d.toNat (masked d a).toNat = (masked d (neg a)).toNat := by
    rw [masked_comp]
    exact (BitVec.toNat_xor _ _).symm
  rw [navail,nconst_eq,nmask_eq,x,anyEq_eq,anyEq_eq]
  simp only [availableB,isMaskedConstant]
def unav (u : Bool) (p : BoundPool) (w : Decor) : Nat := cond (availableB u p.domain p.wires w.1) 0 1
def slowCost (u : Bool) (p : BoundPool) (ws : List Decor) (k : Nat) (a b : Decor) (op : Nat) (ka kb : Bool) : Bool :=
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let cm := ws.countP const - constantLoss const a ka - constantLoss const b kb + (isMaskedConstant p.domain z).toNat
  (((ws.map (unav u p)).sum == cond ka 0 (unav u p a) + cond kb 0 (unav u p b)) &&
    decide (k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+cm)) &&
    (availableB u p.domain p.wires z || (availableB u p.domain p.wires a.1 && availableB u p.domain p.wires b.1))
def zN (op x y : Nat) : Nat := cond (Nat.beq op 0) (Nat.land x y) (cond (Nat.beq op 1) (Nat.lor x y)
  (cond (Nat.beq op 2) (Nat.xor x (Nat.land x y)) (Nat.xor y (Nat.land x y))))
theorem zN_eq (op : Nat) (d a b : Sig) : zN op (nmask d.toNat a) (nmask d.toNat b) = nmask d.toNat (bin op a b) := by
  have tn (x y : Sig) : Nat.land x.toNat y.toNat = (x &&& y).toNat := (BitVec.toNat_and x y).symm
  have tx (x y : Sig) : Nat.xor x.toNat y.toNat = (x ^^^ y).toNat := (BitVec.toNat_xor x y).symm
  have tor (x y : Sig) : Nat.lor x.toNat y.toNat = (x ||| y).toNat := (BitVec.toNat_or x y).symm
  simp only [nmask_eq]
  unfold zN
  by_cases h0 : op=0
  · subst h0
    change Nat.land _ _ = _
    rw [tn]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,ite_true,BitVec.getLsbD_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  by_cases h1 : op=1
  · subst h1
    change Nat.lor _ _ = _
    rw [tor]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,Nat.one_ne_zero,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_or]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e0 : Nat.beq op 0=false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
  have e1 : Nat.beq op 1=false := Bool.eq_false_iff.mpr (fun h => h1 (Nat.eq_of_beq_eq_true h))
  by_cases h2 : op=2
  · subst h2
    change Nat.xor _ (Nat.land _ _) = _
    rw [tn,tx]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e2 : Nat.beq op 2=false := Bool.eq_false_iff.mpr (fun h => h2 (Nat.eq_of_beq_eq_true h))
  rw [e0,e1,e2]
  change Nat.xor _ (Nat.land _ _) = _
  rw [tn,tx]
  congr 1
  apply bit_ext
  intro r
  simp only [masked,bin,bit,h0,h1,h2,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
  cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
def nloss (d x : Nat) (keep : Bool) : Nat := cond keep 0 (cond (nconst d x) 1 0)
theorem nloss_eq (d : Sig) (a : Decor) (keep : Bool) :
    nloss d.toNat (nmask d.toNat a.1) keep = constantLoss (fun w : Decor => isMaskedConstant d w.1) a keep := by
  rw [nloss,nconst_eq,constantLoss]
  cases keep
  · cases isMaskedConstant d a.1 <;> rfl
  · rfl
abbrev QS := Nat × Nat × Nat × Nat × Nat × List Nat × List Nat × Bool
noncomputable def quickSpec (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) : QS :=
  let d := p.domain.toNat
  let ms := ws.map (fun w : Decor => nmask d w.1)
  (d,ms.countP (nconst d),p.bound,Nat.add k p.paid,(ms.map fun m => cond (navail u d (p.wires.map (nmask d)) m) 0 1).sum,ms,p.wires.map (nmask d),u)
noncomputable def forceBool {β : Type} (b : Bool) (f : Bool → β) : β := Bool.rec (f false) (f true) b
noncomputable def forcePool {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) (f : QS → β) : β :=
  force p.domain.toNat fun d => forceMap (nmask d) p.wires fun pm => forceMap (fun w : Decor => nmask d w.1) ws fun ms =>
  force (ms.countP (nconst d)) fun c => force p.bound fun l => force (Nat.add k p.paid) fun t =>
  force (ms.map fun m => cond (navail u d pm m) 0 1).sum fun v => forceBool u fun u => f (d,c,l,t,v,ms,pm,u)
theorem forcePool_eq {β : Type} (u k ws p) (f : QS → β) : forcePool u k ws p f = f (quickSpec u k ws p) := by
  have e (b : Bool) (f : Bool → β) : forceBool b f = f b := by cases b <;> rfl
  simp only [forcePool,force_eq,forceMap_eq,e]
  rfl
noncomputable def forcePools {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (ps : List BoundPool) : (List QS → β) → β :=
  List.rec (fun f => f []) (fun p _ ih f => forcePool u k ws p fun q => ih fun qs => f (q::qs)) ps
theorem forcePools_eq {β : Type} (u k ws ps) (f : List QS → β) : forcePools u k ws ps f = f (ps.map (quickSpec u k ws)) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    change forcePool u k ws p (fun q => forcePools u k ws ps fun qs => f (q::qs)) = _
    rw [forcePool_eq,ih]
    rfl
def kwN (v : Nat) : Nat :=
  let n := v % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
abbrev Lane := NodeContext × Nat × Nat × List QS × List Nat × Nat
noncomputable def laneOf (c : NodeContext) : Lane :=
  let ws := c.2.2.1.map (fun w : Decor => w.1.toNat)
  (c,c.2.2.1.length,cond c.2.2.2.1.2 4 2,c.2.2.2.2.1.map (quickSpec c.2.2.2.1.2 (c.1-1) c.2.2.1),ws,(ws.map kwN).sum)
noncomputable def forceLanes {β : Type} (cs : List NodeContext) : (List Lane → β) → β :=
  List.rec (fun f => f []) (fun c _ ih f => force c.2.2.1.length fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
    forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
    forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => ih fun ys => f ((c,n,l,qs,ws,t)::ys)) cs
theorem forceLanes_eq {β : Type} (cs) (f : List Lane → β) : forceLanes cs f = f (cs.map laneOf) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    change force c.2.2.1.length (fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
      forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
      forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => forceLanes cs fun ys => f ((c,n,l,qs,ws,t)::ys)) = _
    rw [force_eq,force_eq,forceMap_eq,force_eq,forcePools_eq,ih]
    rfl
noncomputable def fastCost (s : QS) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (s.2.2.2.2.2.1.getD i 0) fun x => force (s.2.2.2.2.2.1.getD j 0) fun y =>
  let av := navail s.2.2.2.2.2.2.2 s.1 s.2.2.2.2.2.2.1
  let hi := Nat.add s.2.2.1 (Nat.sub (Nat.sub s.2.1 (nloss s.1 x ka)) (nloss s.1 y kb))
  let lo := s.2.2.2.1
  and (Nat.beq s.2.2.2.2.1 (Nat.add (cond ka 0 (cond (av x) 0 1)) (cond kb 0 (cond (av y) 0 1))))
  (cond (Nat.ble (Nat.succ lo) hi)
    (force (zN op x y) fun z => or (av z) (and (Nat.ble (Nat.add lo 2) hi) (and (av x) (av y))))
    (cond (Nat.ble lo hi) (nconst s.1 (zN op x y)) false))
theorem spec_get {d : Nat} (ws : List Decor) (i : Nat) (hd : nmask d zero=0) :
    (ws.map (fun w : Decor => nmask d w.1)).getD i 0 = nmask d (ws.getD i defaultDecor).1 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none => exact hd.symm
  | some v => rfl
theorem fast_slow {u k p ws i j op ka kb} (h : fastCost (quickSpec u k ws p) i j op ka kb=true) :
    slowCost u p ws k (ws.getD i defaultDecor) (ws.getD j defaultDecor) op ka kb=true := by
  have z0 : nmask p.domain.toNat zero=0 := by
    have : zero.toNat=0 := by simp [zero]
    simp [nmask,this]
  have su : (((ws.map (fun w : Decor => nmask p.domain.toNat w.1)).map fun m => cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) m) 0 1).sum) =
      (ws.map (unav u p)).sum := by
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro w _
    change cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) (nmask p.domain.toNat w.1)) 0 1 = _
    rw [navail_eq]
    rfl
  simp only [fastCost,quickSpec,force_eq,spec_get _ _ z0,su,List.countP_map,Function.comp_def,nconst_eq] at h
  generalize ws.getD i defaultDecor=a at h ⊢
  generalize ws.getD j defaultDecor=b at h ⊢
  replace h : and (Nat.beq (ws.map (unav u p)).sum (Nat.add (cond ka 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) 0 1)) (cond kb 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)) 0 1))))
   (cond (Nat.ble (Nat.succ (Nat.add k p.paid)) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb))))
    (or ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) (and (Nat.ble (Nat.add (Nat.add k p.paid) 2) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (and ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)))))
    (cond (Nat.ble (Nat.add k p.paid) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (nconst p.domain.toNat (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) false)) = true := h
  rw [zN_eq,nconst_eq,navail_eq,navail_eq,navail_eq,nloss_eq,nloss_eq] at h
  have ca : isMaskedConstant p.domain (bin op a.1 b.1)=true → availableB u p.domain p.wires (bin op a.1 b.1)=true := by
    intro zc
    simp only [availableB,isMaskedConstant,Bool.or_eq_true] at zc ⊢
    exact Or.inl (Or.inl zc)
  simp only [Nat.add_eq,Nat.sub_eq,Nat.succ_eq_add_one,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨hu,h⟩ := h
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨hu,?_⟩,?_⟩
  all_goals
    generalize ws.countP (fun w => isMaskedConstant p.domain w.1) - constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) a ka -
      constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) b kb = c at h ⊢
    generalize isMaskedConstant p.domain (bin op a.1 b.1)=r at h ca ⊢
    generalize availableB u p.domain p.wires (bin op a.1 b.1)=q at h ca ⊢
    cases h1 : Nat.ble (k+p.paid+1) (p.bound+c)
    · rw [h1] at h
      cases h2 : Nat.ble (k+p.paid) (p.bound+c)
      · simp [h2] at h
      · have := Nat.ble_eq.mp h2
        simp only [h2,cond_true,cond_false] at h
        subst h
        rw [ca rfl]
        simp <;> omega
    · rw [h1] at h
      have l1 := Nat.ble_eq.mp h1
      simp only [cond_true,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at h
      rcases h with rfl | ⟨l2,ha,hb⟩
      · simp <;> omega
      · first
        | (have : (!q).toNat ≤ 1 := Bool.toNat_le _
           omega)
        | simp [ha,hb]
theorem anyEq_iff (m : Nat) (l : List Nat) : anyEq m l=true ↔ m ∈ l := by
  induction l with
  | nil => simp [anyEq]
  | cons a l ih =>
    change or (Nat.beq m a) (anyEq m l)=true ↔ _
    rw [Bool.or_eq_true,ih,Nat.beq_eq,List.mem_cons]
noncomputable def linkAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (l.2.2.2.2.1.getD i 0) fun x => force (l.2.2.2.2.1.getD j 0) fun y => force (zN op x y) fun z =>
  Option.rec false (fun ys => forceMap (fun v => v) ys fun ys =>
    and (anyEq z ys) (and (l.2.2.2.2.1.all fun v => or (and (not ka) (Nat.beq v x)) (or (and (not kb) (Nat.beq v y)) (anyEq v ys)))
      (ys.all fun v => or (Nat.beq v z) (and (and (or ka (not (Nat.beq v x))) (or kb (not (Nat.beq v y)))) (anyEq v l.2.2.2.2.1)))))
    (fl (Nat.add (kwN z) (Nat.sub (Nat.sub l.2.2.2.2.2 (cond ka 0 (kwN x))) (cond kb 0 (kwN y)))))
theorem keySet_sum (xs : List Sig) : keySet xs = (xs.map keyWord).sum := by
  have go (a : Nat) : xs.foldl (fun v x => v+keyWord x) a = a+(xs.map keyWord).sum := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]
  exact (go 0).trans (Nat.zero_add _)
theorem delTwo_sum (f : Decor → Nat) {ws : List Decor} {a b : Decor} (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) (ka kb : Bool) :
    ((delTwo ws a b ka kb).map f).sum = (ws.map f).sum - (cond ka 0 (f a)) - (cond kb 0 (f b)) := by
  have er {l : List Decor} {x : Decor} (hx : x ∈ l) : (l.map f).sum = f x + ((l.erase x).map f).sum := by
    have := ((List.perm_cons_erase hx).map f).sum_eq
    rwa [List.map_cons,List.sum_cons] at this
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  have e1 := er ha
  have e2 := er hb
  have e3 := er hm
  cases ka <;> cases kb <;> simp only [delTwo,delOne,Bool.false_eq_true,ite_true,ite_false,cond_true,cond_false] <;> omega
theorem fastCost_good {u p k ws a b op ka kb} (ha : a∈ws) (hb : b∈ws) (ne : a≠b) (al : allowedB u op=true)
    (h : slowCost u p ws k a b op ka kb=true) :
    scalarPoolCut u p k ((delTwo ws a b ka kb).map Prod.fst) (movedChoice op a b)=true := by
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let rest := delTwo ws a b ka kb
  have ck := keptCount const ws a b ka kb
  change ws.countP const - constantLoss const a ka - constantLoss const b kb ≤ rest.countP const at ck
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨hu,hc⟩,hz⟩ := h
  have sum := delTwo_sum (unav u p) ha hb ne ka kb
  rw [hu] at sum
  have zs : ((delTwo ws a b ka kb).map (unav u p)).sum=0 := by omega
  have hs : (rest.map Prod.fst).all (availableB u p.domain p.wires)=true := by
    apply List.all_eq_true.mpr
    intro _ hm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    have v := List.sum_eq_zero_iff.mp zs _ (List.mem_map_of_mem hw)
    cases e : availableB u p.domain p.wires w.1
    · simp [unav,e] at v
    · rfl
  have opOK : (!(!availableB u p.domain p.wires z) || choiceOK u p.domain p.wires (movedChoice op a b))=true := by
    simp only [Bool.or_eq_true,Bool.and_eq_true] at hz
    rcases hz with hz | ⟨x,y⟩
    · simp [z,hz]
    · simp [choiceOK,movedChoice,x,y,al]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+(ws.countP const - constantLoss const a ka -
        constantLoss const b kb+(isMaskedConstant p.domain z).toNat) at hc
  dsimp only [rest] at hs
  have ez : choiceVal (movedChoice op a b)=z := rfl
  simp only [scalarPoolCut,ez,hs,opOK,Bool.and_true,decide_eq_true_eq,List.countP_cons,
      List.countP_map,Function.comp_def]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat <
      p.bound+(rest.countP const + if isMaskedConstant p.domain z then 1 else 0)
  cases hc' : isMaskedConstant p.domain z <;> simp [hc'] at hc ⊢ <;> omega
theorem zN_full (op : Nat) (a b : Sig) : zN op a.toNat b.toNat = (bin op a b).toNat := by
  have e (v : Sig) : nmask one.toNat v = v.toNat := by
    rw [nmask_eq]
    congr 1
    exact BitVec.and_allOnes
  have := zN_eq op one a b
  rwa [e,e,e] at this
theorem getW (ws : List Decor) (i : Nat) :
    (ws.map (fun w : Decor => w.1.toNat)).getD i 0 = (ws.getD i defaultDecor).1.toNat := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none =>
    have z0 : zero.toNat=0 := by simp [zero]
    exact z0.symm
  | some v => rfl
theorem wire_ne {c : NodeContext} {i j} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) : (contextWire c i).1 ≠ (contextWire c j).1 := by
  have gi : contextWire c i = c.2.2.1[i] := by simp [contextWire,List.getD_eq_getElem?_getD,hi]
  have gj : contextWire c j = c.2.2.1[j] := by simp [contextWire,List.getD_eq_getElem?_getD,hj]
  rw [gi,gj]
  intro e
  apply hij
  apply (List.Nodup.getElem_inj_iff nd (hi:=by simpa using hi) (hj:=by simpa using hj)).mp
  simpa using e
theorem link_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) (h : linkAt fl (laneOf c) i j op ka kb=true) :
    (c.2.2.2.2.2 (keySet (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))).any (sameWords
      (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))=true := by
  have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
    simp [contextWire,List.getD_eq_getElem?_getD,ht]
  have hne := wire_ne nd hi hj hij
  have ha := mem i hi
  have hb := mem j hj
  have hab : contextWire c i ≠ contextWire c j := fun e => hne (congrArg Prod.fst e)
  have kv (v : Sig) := kept_value nd ha hb ka kb v
  have sum := delTwo_sum (fun w : Decor => keyWord w.1) ha hb hab ka kb
  have wi : contextWire c i = c.2.2.1.getD i defaultDecor := rfl
  have wj : contextWire c j = c.2.2.1.getD j defaultDecor := rfl
  simp only [linkAt,laneOf,force_eq,getW,←wi,←wj,zN_full] at h
  generalize contextWire c i=a at *
  generalize contextWire c j=b at *
  change Option.rec false _ (fl (keyWord (bin op a.1 b.1)+(((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum -
    (cond ka 0 (keyWord a.1)) - (cond kb 0 (keyWord b.1)))))=true at h
  have tot : ((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum = (c.2.2.1.map (fun w : Decor => keyWord w.1)).sum := by
    rw [List.map_map]
    rfl
  rw [tot,←sum] at h
  have tag : keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst) =
      keyWord (bin op a.1 b.1)+((delTwo c.2.2.1 a b ka kb).map (fun w : Decor => keyWord w.1)).sum := by
    rw [keySet_sum,List.map_cons,List.sum_cons,List.map_map]
    rfl
  rw [←tag] at h
  generalize keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst)=t at h ⊢
  cases hf : fl t with
  | none => simp [hf] at h
  | some ys =>
    obtain ⟨xs,hx,rfl⟩ := hfl t ys hf
    rw [hf] at h
    simp only [forceMap_eq,List.map_id',Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,anyEq_iff,Nat.beq_eq,Bool.not_eq_true'] at h
    obtain ⟨h1,h2,h3⟩ := h
    have back {v : Sig} (hv : v.toNat ∈ xs.map BitVec.toNat) : v ∈ xs := by
      obtain ⟨w,hw,e⟩ := List.mem_map.mp hv
      exact BitVec.toNat_inj.mp e ▸ hw
    apply List.any_eq_true.mpr
    refine ⟨xs,hx,?_⟩
    simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq]
    constructor
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact back h1
      · obtain ⟨hw,va,vb⟩ := (kv v).mp hv
        obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hw
        rcases h2 _ (List.mem_map_of_mem hm) with ⟨x,y⟩ | ⟨x,y⟩ | x
        · rcases va with va | va
          · exact absurd (BitVec.toNat_inj.mp y) va
          · simp [va] at x
        · rcases vb with vb | vb
          · exact absurd (BitVec.toNat_inj.mp y) vb
          · simp [vb] at x
        · exact back x
    · intro v hv
      rcases h3 _ (List.mem_map_of_mem hv) with x | ⟨⟨x,y⟩,m⟩
      · exact List.mem_cons.mpr (Or.inl (BitVec.toNat_inj.mp x))
      · refine List.mem_cons_of_mem _ ((kv v).mpr ⟨?_,?_,?_⟩)
        · obtain ⟨w,hw,e⟩ := List.mem_map.mp m
          exact BitVec.toNat_inj.mp e ▸ List.mem_map_of_mem hw
        · rcases x with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
        · rcases y with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
noncomputable def fallbackAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  or (and (and (Nat.ble (Nat.succ i) l.2.1) (and (Nat.ble (Nat.succ j) l.2.1) (and (Nat.ble (Nat.succ op) l.2.2.1) (not (Nat.beq i j)))))
    (or (l.2.2.2.1.any fun s => fastCost s i j op ka kb) (linkAt fl l i j op ka kb))) (checkAt l.1 i j op ka kb)
theorem fallback_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (h : fallbackAt fl (laneOf c) i j op ka kb=true) :
    checkAt c i j op ka kb=true := by
  simp only [fallbackAt,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨⟨hi,hj,ho,hn⟩,h | h⟩ | h
  · have hi := Nat.ble_eq.mp hi
    have hj := Nat.ble_eq.mp hj
    have ho := Nat.ble_eq.mp ho
    change Nat.succ i ≤ c.2.2.1.length at hi
    change Nat.succ j ≤ c.2.2.1.length at hj
    change Nat.succ op ≤ cond c.2.2.2.1.2 4 2 at ho
    have al : allowedB c.2.2.2.1.2 op=true := by
      cases hu : c.2.2.2.1.2 <;> simp [hu] at ho <;> simp [allowedB] <;> omega
    have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
      simp [contextWire,List.getD_eq_getElem?_getD,ht]
    obtain ⟨_,hm,ok⟩ := List.any_eq_true.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    have hne := wire_ne nd hi hj (fun e => by simp [e] at hn)
    have closed := fastCost_good (mem i hi) (mem j hj) (fun e => hne (congrArg Prod.fst e)) al (fast_slow ok)
    have cut : c.2.2.2.2.1.any (fun p => scalarPoolCut c.2.2.2.1.2 p (c.1-1)
        ((delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst)
        (movedChoice op (contextWire c i) (contextWire c j)))=true :=
      List.any_eq_true.mpr ⟨p,hp,closed⟩
    simp only [checkAt,evalMove,closeChild,cut,Bool.or_true]
    repeat' split
    all_goals rfl
  · have cut := link_sound nd hfl (Nat.ble_eq.mp hi) (Nat.ble_eq.mp hj) (fun e => by simp [e] at hn) h
    simp only [checkAt,evalMove,closeChild,cut,Bool.true_or]
    repeat' split
    all_goals rfl
  · exact h
def swapIdx (v t : Nat) : Nat := cond (Nat.beq t (v &&& 15)) (v >>> 4) (cond (Nat.beq t (v >>> 4)) (v &&& 15) t)
def validSwap (v : Nat) : Bool := and (Nat.ble ((v &&& 15)+1) (v >>> 4)) (Nat.ble ((v >>> 4)+1) 9)
set_option maxRecDepth 8192 in
theorem swap_table : ∀ v : Fin 144, validSwap v.val=true → ∀ t : Fin 9, swapIdx v.val t.val<9 ∧
    wordMove (swapRows v.val) (inputs.getD t.val zero) = inputs.getD (swapIdx v.val t.val) zero := by decide +kernel
theorem swap_input {v t : Nat} (hv : validSwap v=true) (ht : t<9) : swapIdx v t<9 ∧
    wordMove (swapRows v) (inputs.getD t zero) = inputs.getD (swapIdx v t) zero := by
  have lt : v<144 := by
    simp only [validSwap,Bool.and_eq_true,Nat.ble_eq,Nat.shiftRight_eq_div_pow] at hv
    omega
  exact swap_table ⟨v,lt⟩ hv ⟨t,ht⟩
def idxOf (perm : List Nat) (t : Nat) : Nat := perm.foldl (fun t v => swapIdx v t) t
theorem idx_move {perm : List Nat} (ok : perm.all validSwap=true) {t : Nat} (ht : t<9) :
    movedWord (perm.map swapRows).reverse (inputs.getD t zero) = inputs.getD (idxOf perm t) zero := by
  rw [movedWord,List.foldr_reverse,List.foldl_map]
  induction perm generalizing t with
  | nil => rfl
  | cons v perm ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨lt,e⟩ := swap_input ok.1 ht
    rw [List.foldl_cons,e,ih ok.2 lt]
    rfl
noncomputable def decodeN : Nat → Nat → List Nat → List Nat
  | 0,_,ws => ws
  | n+1,bits,ws => force (zN ((bits >>> 8) &&& 3) (ws.getD (bits &&& 15) 0) (ws.getD ((bits >>> 4) &&& 15) 0))
      fun z => decodeN n (bits >>> 10) (ws++[z])
theorem decodeN_eq (F : Sig → Nat) (F0 : F zero=0) (Fb : ∀ op a b, F (bin op a b)=zN op (F a) (F b))
    (n bits : Nat) (ds : List Decor) :
    (decodeBank n bits ds).map (fun w => F w.1) = decodeN n bits (ds.map fun w => F w.1) := by
  have gd (ds : List Decor) (i : Nat) : (ds.map fun w => F w.1).getD i 0 = F (ds.getD i defaultDecor).1 := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases ds[i]? with
    | none => exact F0.symm
    | some v => rfl
  induction n generalizing bits ds with
  | zero => rfl
  | succ n ih =>
    rw [decodeN,force_eq,decodeBank,ih,gd,gd,←Fb,List.map_append]
    rfl
theorem selectLive_map {α β : Type} (f : α → β) (bits : Nat) (ws : List α) :
    (selectLive bits ws).map f = selectLive bits (ws.map f) := by
  induction ws generalizing bits with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,selectLive,selectLive]
    split
    · rw [List.map_cons,ih]
    · exact ih _
noncomputable def fastState (g : Forest) (k i : Nat) (perm : List Nat) : List Nat :=
  let raw := (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*depth
  force (forestRecord (g.levels k) (selected g.mask).length i) fun rec =>
  selectLive (rec >>> len) (decodeN depth (rec &&& ((1 <<< len)-1)) raw)
theorem fastState_eq (g : Forest) (k i : Nat) {perm : List Nat} (ok : perm.all validSwap=true) :
    fastState g k i perm = ((stateSet g k i).map (movedWord (perm.map swapRows).reverse)).map BitVec.toNat := by
  let ms := (perm.map swapRows).reverse
  let F (a : Sig) : Nat := (movedWord ms a).toNat
  have F0 : F zero=0 := by
    change (movedWord ms zero).toNat=0
    rw [moved_eq_rename,(rename_constants _).1]
    simp [zero]
  have Fb (op a b) : F (bin op a b)=zN op (F a) (F b) := by
    change (movedWord ms (bin op a b)).toNat = zN op (movedWord ms a).toNat (movedWord ms b).toNat
    rw [zN_full,moved_eq_rename,rename_bin,moved_eq_rename,moved_eq_rename]
  have raw : (wiresOf g).map (fun w => F w.1) = (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat := by
    simp only [wiresOf,rawDecor,List.map_map]
    apply List.map_congr_left
    rintro ⟨j,a⟩ hm
    obtain ⟨hj,rfl⟩ := selected_entry hm
    exact congrArg BitVec.toNat (idx_move ok hj)
  have len : (wiresOf g).length = (selected g.mask).length := by simp [wiresOf,rawDecor]
  unfold fastState stateSet readNode
  rcases g.levels k with ⟨a,depth,b,c,d,e,f,data⟩
  simp only [force_eq,storedDepth,len]
  rw [List.map_map,List.map_map,selectLive_map,←raw,←decodeN_eq F F0 Fb]
  rfl
noncomputable def linkedFast (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Nat) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).bind fun perm => cond (perm.all validSwap) (some (fastState g k pair.1 perm)) none
noncomputable def flOf (g : Forest) (k : Nat) : Nat → Option (List Nat) := fun tag => (g.index k tag).bind (linkedFast g (k-1))
noncomputable def batchMove (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) (ka kb : Bool) :=
  let (k,n,r,_,cov) := b
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  if len>k then true else
    let a := laneWire b i
    let b' := laneWire b j
    let z := packedOp op a b'
    let mask := fullMarks r (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b') ka kb ||| packedColumn (!u) z)
    onMarks (fun c => fallbackAt fl c i j op ka kb) mask xs
theorem batchMove_at {fl u} (k n) (xs : List NodeContext) {i j op : Nat} {ka kb}
    (hi : i<n) (hj : j<n) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (pass : batchMove fl u (makeBatch k n xs) (xs.map laneOf) i j op ka kb=true) :
    checkAt xs[q] i j op ka kb=true := by
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  have eval : checkAt xs[q] i j op ka kb =
      if len>k then true else if combField xs[q] (!u) ka kb op i j != BitVec.allOnes 152 then true
      else if !properB (dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1 ||
        xs[q].2.2.1.any (fun v => v.1==(dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1)
      then true else closeChild u xs[q].2.2.2.2.1 xs[q].2.2.2.2.2 (k-1)
        ((delTwo xs[q].2.2.1 (contextWire xs[q] i) (contextWire xs[q] j) ka kb).map Prod.fst)
        (movedChoice op (contextWire xs[q] i) (contextWire xs[q] j)) := by
    simp only [checkAt,evalMove,budget,arity,mode,len,combField] <;> rfl
  by_cases small : len>k
  · simp [eval,small]
  · let r := units xs.length
    let a := laneWire (makeBatch k n xs) i
    let b := laneWire (makeBatch k n xs) j
    let cov := packedCov (fun c : NodeContext => c.2.2.2.1.1) xs
    change (if len>k then true else onMarks _ (fullMarks r
       (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b) ka kb |||
        packedColumn (!u) (packedOp op a b))) (xs.map laneOf)) = true at pass
    rw [if_neg small] at pass
    have ca : a = _ := laneWire_at k n xs hi
    have cb : b = _ := laneWire_at k n xs hj
    dsimp only [r,cov] at pass
    rw [ca,cb,packed_op,packed_column,packed_column,packed_column,takePacked_ok,lanes_or] at pass
    by_cases hit : combField xs[q] (!u) ka kb op i j = BitVec.allOnes 152
    · apply fallback_sound nd hfl
      have m := marked_ok _ _ _ q (by simpa using hq) (by
        rw [mark_at _ _ _ hq]
        exact beq_iff_eq.mpr hit) pass
      simpa only [List.getElem_map] using m
    · rw [eval,if_neg small,if_pos (bne_iff_ne.mpr hit)]
noncomputable def batchPair (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) :=
  let f := batchMove fl u b xs i j op
  f false false && f true false && f false true && f true true
noncomputable def batchRow (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i : Nat) (js : List Nat) :=
    js.all (fun j => (opsOf u).all (batchPair fl u b xs i j))
noncomputable def batchRows (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) : List Nat → Bool
  | [] => true
  | i::js => batchRow fl u b xs i js && batchRows fl u b xs js
theorem batchRows_at {fl u} (k n) (xs : List NodeContext) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (js : List Nat)
    (bounds : ∀ j ∈ js, j<n) (allRows : batchRows fl u (makeBatch k n xs) (xs.map laneOf) js=true) :
    testAll xs[q] (js.map (contextWire xs[q])) = true := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [batchRows,Bool.and_eq_true,batchRow,List.all_eq_true] at allRows
    simp only [List.map_cons,testAll,testRow,Bool.and_eq_true,List.all_eq_true,List.mem_map]
    have hi := bounds i List.mem_cons_self
    refine ⟨?_,ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj)) allRows.2⟩
    rintro _ ⟨j,hj,rfl⟩ op hop
    have hj' := bounds j (List.mem_cons_of_mem _ hj)
    rw [mode] at hop
    have pass := allRows.1 j hj op hop
    have check := @batchMove_at fl u k n xs i j op
    simp only [batchPair,Bool.and_eq_true] at pass
    simp only [testPair,Bool.and_eq_true]
    exact ⟨⟨⟨check hi hj' hq budget arity mode nd hfl pass.1.1.1,check hi hj' hq budget arity mode nd hfl pass.1.1.2⟩,
      check hi hj' hq budget arity mode nd hfl pass.1.2⟩,check hi hj' hq budget arity mode nd hfl pass.2⟩
noncomputable def runBatch (fl : Nat → Option (List Nat)) (u : Bool) (k n : Nat) (xs : List NodeContext) :=
    batchRows fl u (makeBatch k n xs) (xs.map laneOf) (List.range n)
theorem runBatch_at {fl u k n} {xs : List NodeContext} {q} (hq : q<xs.length)
    (hb : xs[q].1=k) (ha : xs[q].2.1=n) (hm : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (hn : xs[q].2.2.1.length=n)
    (pass : runBatch fl u k n xs=true) : testAll xs[q] xs[q].2.2.1=true := by
  have all := batchRows_at k n xs hq hb ha hm nd hfl (List.range n) (fun _ => List.mem_range.mp) pass
  have eq : (List.range n).map (contextWire xs[q]) = xs[q].2.2.1 := by
    apply List.ext_getElem
    · simp [hn]
    · intro i h1 h2
      simp [contextWire,List.getD_eq_getElem?_getD,h2]
  rwa [eq] at all
def contextOf (g : Forest) (k i : Nat) : NodeContext :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  (k,ws.length,ws,preCov g.mode ws,rules,ls)
theorem flOf_ok (g : Forest) (k i tag : Nat) (ys) (h : flOf g k tag=some ys) :
    ∃ xs ∈ (contextOf g k i).2.2.2.2.2 tag, ys=xs.map BitVec.toNat := by
  change ∃ xs ∈ ((g.index k tag).bind (linkedSet g (k-1))).toList, _
  unfold flOf at h
  cases hp : g.index k tag with
  | none => simp [hp] at h
  | some pair =>
    simp only [hp,Option.bind_some,linkedFast] at h
    simp only [Option.bind_some,linkedSet]
    split at h
    · contradiction
    next v =>
      cases ha : g.autos[pair.2]? with
      | none => simp [ha] at h
      | some perm =>
        simp only [ha,Option.bind_some] at h
        cases hv : perm.all validSwap with
        | false => simp [hv] at h
        | true =>
          simp only [hv,cond_true,Option.some.injEq] at h
          refine ⟨(stateSet g (k-1) pair.1).map (movedWord (perm.map swapRows).reverse),?_,?_⟩
          · simp [v]
          · exact h.symm.trans (fastState_eq g _ _ hv)
def prelim (T : Sig) (c : NodeContext) :=
  let ws := c.2.2.1.map Prod.fst
  decide ws.Nodup && !(ws.contains T)
theorem from_context (g : Forest) (k i : Nat) :
    nodeVerified g k i = (prelim (targetOf g) (contextOf g k i) &&
      (if k=0 then true else testAll (contextOf g k i) (contextOf g k i).2.2.1)) := rfl
theorem makeBlock {g k start n} (h : ∀ (i : Nat), start ≤ i → i < start + n → nodeVerified g k i = true) :
    block g k start n=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [block,Bool.and_eq_true]
    exact ⟨h _ (by omega) (by omega),ih (fun i le lt => h i le (by omega))⟩
def contexts (g : Forest) (k start n : Nat) :=
  ((List.range n).map (start+·)).map (contextOf g k)
def header (g : Forest) (k start n ar : Nat) :=
  (contexts g k start n).all (fun c => c.2.1==ar && prelim (targetOf g) c)
noncomputable def rowCut (g : Forest) (k start n ar lo len : Nat) :=
  let xs := contexts g k start n
  let b := makeBatch k ar xs
  forceLanes xs fun ys => (List.range len).all (fun d =>
    let i := lo+d
    batchRow (flOf g k) g.mode b ys i (List.range' (i+1) (ar-(i+1))))
theorem rowCut_at {g k start n ar lo len} (h : rowCut g k start n ar lo len=true)
    (i : Nat) (l : lo ≤ i) (r : i < lo+len) :
    batchRow (flOf g k) g.mode (makeBatch k ar (contexts g k start n)) ((contexts g k start n).map laneOf)
      i (List.range' (i+1) (ar-(i+1)))=true := by
  simp only [rowCut,forceLanes_eq] at h
  have ha := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le l] using ha
theorem rowCut_merge {g k start n ar lo a b}
    (h : rowCut g k start n ar lo a=true) (t : rowCut g k start n ar (lo+a) b=true) :
    rowCut g k start n ar lo (a+b)=true := by
  simp only [rowCut,forceLanes_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have jlt := List.mem_range.mp hj
  by_cases first : j<a
  · exact rowCut_at h (lo+j) (by omega) (by omega)
  · exact rowCut_at t (lo+j) (by omega) (by omega)
theorem cutsRun {g k start n ar} (h : rowCut g k start n ar 0 ar=true) :
    runBatch (flOf g k) g.mode k ar (contexts g k start n)=true := by
  let xs := contexts g k start n
  have go (lo num : Nat) (eq : lo+num=ar) :
      batchRows (flOf g k) g.mode (makeBatch k ar xs) (xs.map laneOf) (List.range' lo num)=true := by
    induction num generalizing lo with
    | zero => rfl
    | succ num ih =>
      simp only [List.range'_succ,batchRows,Bool.and_eq_true]
      refine ⟨?_,ih (lo+1) (by omega)⟩
      have ok := rowCut_at h lo (by omega) (by omega)
      simpa only [show ar-(lo+1)=num by omega] using ok
  unfold runBatch
  rw [List.range_eq_range']
  exact go 0 ar (by omega)
theorem cutsBlock {g k start n ar} (hd : header g k start n ar=true)
    (h : rowCut g k start n ar 0 ar=true) : block g k start n=true := by
  apply makeBlock
  intro i lo hi
  let xs := contexts g k start n
  have hm : contextOf g k i ∈ xs := by
    apply List.mem_map.mpr
    exact ⟨i,List.mem_map.mpr ⟨i-start,List.mem_range.mpr (by omega),by omega⟩,rfl⟩
  obtain ⟨q,hq,e⟩ := List.getElem_of_mem hm
  have one := List.all_eq_true.mp hd _ hm
  simp only [Bool.and_eq_true,beq_iff_eq] at one
  have hb : xs[q].1=k := by rw [e]; rfl
  have ha : xs[q].2.1=ar := e ▸ one.1
  have nd : (xs[q].2.2.1.map Prod.fst).Nodup := by
    have p := one.2
    simp only [prelim,Bool.and_eq_true,decide_eq_true_eq] at p
    rw [e]
    exact p.1
  have hfl : ∀ tag ys, flOf g k tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat := by
    rw [e]
    exact fun tag ys h => flOf_ok g k i tag ys h
  have hm : xs[q].2.2.2.1.2=g.mode := by rw [e]; rfl
  have hn : xs[q].2.2.1.length=ar := by rw [e]; exact one.1
  rw [from_context,Bool.and_eq_true]
  refine ⟨one.2,?_⟩
  split
  · rfl
  · exact e ▸ runBatch_at hq hb ha hm nd hfl hn (cutsRun h)
def boxes (g : Forest) (k start n ar lo num : Nat) : Nat → Prop
  | 0 => rowCut g k start n ar lo num=true
  | d+1 => boxes g k start n ar lo (num/2) d ∧ boxes g k start n ar (lo+num/2) (num-num/2) d
theorem boxesCut {g k start n ar lo num d} (h : boxes g k start n ar lo num d) :
    rowCut g k start n ar lo num=true := by
  induction d generalizing lo num with
  | zero => exact h
  | succ d ih =>
    have v := rowCut_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self num 2)] using v
def cells (g : Forest) (k start n ar rows : Nat) : Nat → Prop
  | 0 => header g k start n ar=true ∧ boxes g k start n ar 0 ar rows
  | d+1 => cells g k start (n/2) ar rows d ∧ cells g k (start+n/2) (n-n/2) ar rows d
theorem cellsBlock {g k start n ar rows d} (h : cells g k start n ar rows d) :
    block g k start n=true := by
  induction d generalizing start n with
  | zero => exact cutsBlock h.1 (boxesCut h.2)
  | succ d ih =>
    have v := block_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self n 2)] using v
end ForestCore
end PEqualNP.Outside.L_meta_55733
namespace PEqualNP.Outside.L_meta_55733.ForestCore
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
private def proofWord80 (xs : List Nat) : Nat :=
  xs.foldl (fun a b => (a <<< 80) ||| b) 0
def g82Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (0x3ff63ff63ff63ff63ff63ff63ff63ff63ff63f)),(BitVec.ofNat 152 (0x49204920492049204920492049204920492049))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0xc7fbc7fbc7fbc7fbc7fbc7fbc7fbc7fbc7fbc7)),(BitVec.ofNat 152 (0x92409240924092409240924092409240924092))),(0x0,0x0),((BitVec.ofNat 152 (0xf8fdf8fdf8fdf8fdf8fdf8fdf8fdf8fdf8fdf8)),(BitVec.ofNat 152 (0x24812481248124812481248124812481248124))),(0x0,0x0),(0x0,0x0)]
def g82C : List ColumnInfo := []
def g82A : List (List Nat) := [[],[100],[65],[65,97],[97,65],[97]]
def g82D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7
def g82L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g82D3)
  | _ => emptyPacking
def g82I (_ _ : Nat) : Option (Nat × Nat) := none
def g82 : Forest := ⟨82,3,fun i => g82Y[i]?.getD (0,0),g82C,g82A,g82L,g82I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g82P3_0 : block g82 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g82B3 : block g82 3 0 1=true := g82P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g82T : checkedTables g82 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g82 0 0 0 = true)
  · exact (rfl : block g82 1 0 0 = true)
  · exact (rfl : block g82 2 0 0 = true)
  · exact g82B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g82G : graphValid g82 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low82 : Lower true (varsX 82) (qG_ 82) 4 := lower_forest (g:=g82) (i:=0) (hints:=16842816) (before_sound [] baseKnown) g82G g82T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior508 : Lower true (varsX 508) (qG_ 508) 7 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 200 0)
    (raw := varsX 508) (T := qG_ 508) (xs := [(inputs.getD 3 zero,32,40),(inputs.getD 6 zero,4,68),(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,32,40),(inputs.getD 6 zero,4,68),(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior505 : Lower true (varsX 505) (qG_ 505) 7 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 208 0)
    (raw := varsX 505) (T := qG_ 505) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior504 : Lower true (varsX 504) (qG_ 504) 6 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,118]).map swapRows ++ fixRows 80 0)
    (raw := varsX 504) (T := qG_ 504) (xs := [(inputs.getD 4 zero,32,48),(inputs.getD 6 zero,8,72)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,32,48),(inputs.getD 6 zero,8,72)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior501 : Lower true (varsX 501) (qG_ 501) 7 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,100,101]).map swapRows ++ fixRows 224 0)
    (raw := varsX 501) (T := qG_ 501) (xs := [(inputs.getD 5 zero,1,33),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior500 : Lower true (varsX 500) (qG_ 500) 6 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 192 0)
    (raw := varsX 500) (T := qG_ 500) (xs := [(inputs.getD 6 zero,4,68),(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,4,68),(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior497 : Lower true (varsX 497) (qG_ 497) 6 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 192 0)
    (raw := varsX 497) (T := qG_ 497) (xs := [(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior496 : Lower true (varsX 496) (qG_ 496) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84,118]).map swapRows ++ fixRows 64 0)
    (raw := varsX 496) (T := qG_ 496) (xs := [(inputs.getD 6 zero,16,80)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,16,80)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior493 : Lower true (varsX 493) (qG_ 493) 7 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,101]).map swapRows ++ fixRows 200 0)
    (raw := varsX 493) (T := qG_ 493) (xs := [(inputs.getD 3 zero,1,9),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior492 : Lower true (varsX 492) (qG_ 492) 6 := by
  have h := lift_ok (u := true) (ms := ([33,84,118]).map swapRows ++ fixRows 72 0)
    (raw := varsX 492) (T := qG_ 492) (xs := [(inputs.getD 3 zero,32,40),(inputs.getD 6 zero,4,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,32,40),(inputs.getD 6 zero,4,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior489 : Lower true (varsX 489) (qG_ 489) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 192 0)
    (raw := varsX 489) (T := qG_ 489) (xs := [(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior488 : Lower true (varsX 488) (qG_ 488) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,118]).map swapRows ++ fixRows 64 0)
    (raw := varsX 488) (T := qG_ 488) (xs := [(inputs.getD 6 zero,8,72)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,8,72)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior485 : Lower true (varsX 485) (qG_ 485) 6 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,101]).map swapRows ++ fixRows 192 0)
    (raw := varsX 485) (T := qG_ 485) (xs := [(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior484 : Lower true (varsX 484) (qG_ 484) 5 := by
  have h := lift_ok (u := true) (ms := ([33,84,118]).map swapRows ++ fixRows 64 0)
    (raw := varsX 484) (T := qG_ 484) (xs := [(inputs.getD 6 zero,4,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,4,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior481 : Lower true (varsX 481) (qG_ 481) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84,118]).map swapRows ++ fixRows 64 0)
    (raw := varsX 481) (T := qG_ 481) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior477 : Lower true (varsX 477) (qG_ 477) 7 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,100,101]).map swapRows ++ fixRows 200 0)
    (raw := varsX 477) (T := qG_ 477) (xs := [(inputs.getD 3 zero,1,9),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior476 : Lower true (varsX 476) (qG_ 476) 6 := by
  have h := lift_ok (u := true) (ms := ([33]).map swapRows ++ fixRows 136 0)
    (raw := varsX 476) (T := qG_ 476) (xs := [(inputs.getD 3 zero,64,72),(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,64,72),(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior473 : Lower true (varsX 473) (qG_ 473) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 144 0)
    (raw := varsX 473) (T := qG_ 473) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior469 : Lower true (varsX 469) (qG_ 469) 6 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,100,101]).map swapRows ++ fixRows 192 0)
    (raw := varsX 469) (T := qG_ 469) (xs := [(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior468 : Lower true (varsX 468) (qG_ 468) 5 := by
  have h := lift_ok (u := true) (ms := ([33]).map swapRows ++ fixRows 128 0)
    (raw := varsX 468) (T := qG_ 468) (xs := [(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior465 : Lower true (varsX 465) (qG_ 465) 5 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 128 0)
    (raw := varsX 465) (T := qG_ 465) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior461 : Lower true (varsX 461) (qG_ 461) 6 := by
  have h := lift_ok (u := true) (ms := ([16,66,67]).map swapRows ++ fixRows 136 0)
    (raw := varsX 461) (T := qG_ 461) (xs := [(inputs.getD 3 zero,1,9),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior457 : Lower true (varsX 457) (qG_ 457) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 128 0)
    (raw := varsX 457) (T := qG_ 457) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior453 : Lower true (varsX 453) (qG_ 453) 5 := by
  have h := lift_ok (u := true) (ms := ([16,66,67]).map swapRows ++ fixRows 128 0)
    (raw := varsX 453) (T := qG_ 453) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior445 : Lower true (varsX 445) (qG_ 445) 7 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,100,101]).map swapRows ++ fixRows 168 0)
    (raw := varsX 445) (T := qG_ 445) (xs := [(inputs.getD 3 zero,1,9),(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9),(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior444 : Lower true (varsX 444) (qG_ 444) 6 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 136 0)
    (raw := varsX 444) (T := qG_ 444) (xs := [(inputs.getD 3 zero,32,40),(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,32,40),(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior441 : Lower true (varsX 441) (qG_ 441) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 144 0)
    (raw := varsX 441) (T := qG_ 441) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior440 : Lower true (varsX 440) (qG_ 440) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,118]).map swapRows ++ fixRows 16 0)
    (raw := varsX 440) (T := qG_ 440) (xs := [(inputs.getD 4 zero,32,48)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,32,48)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior437 : Lower true (varsX 437) (qG_ 437) 6 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,100,101]).map swapRows ++ fixRows 160 0)
    (raw := varsX 437) (T := qG_ 437) (xs := [(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior436 : Lower true (varsX 436) (qG_ 436) 5 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 128 0)
    (raw := varsX 436) (T := qG_ 436) (xs := [(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior433 : Lower true (varsX 433) (qG_ 433) 5 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 128 0)
    (raw := varsX 433) (T := qG_ 433) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior432 : Lower true (varsX 432) (qG_ 432) 4 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 432) (T := qG_ 432) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior429 : Lower true (varsX 429) (qG_ 429) 6 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,101]).map swapRows ++ fixRows 136 0)
    (raw := varsX 429) (T := qG_ 429) (xs := [(inputs.getD 3 zero,1,9),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior428 : Lower true (varsX 428) (qG_ 428) 5 := by
  have h := lift_ok (u := true) (ms := ([33,84,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 428) (T := qG_ 428) (xs := [(inputs.getD 3 zero,32,40)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,32,40)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior425 : Lower true (varsX 425) (qG_ 425) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 128 0)
    (raw := varsX 425) (T := qG_ 425) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior424 : Lower true (varsX 424) (qG_ 424) 4 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 424) (T := qG_ 424) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior421 : Lower true (varsX 421) (qG_ 421) 5 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,101]).map swapRows ++ fixRows 128 0)
    (raw := varsX 421) (T := qG_ 421) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior420 : Lower true (varsX 420) (qG_ 420) 4 := by
  have h := lift_ok (u := true) (ms := ([33,84,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 420) (T := qG_ 420) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior417 : Lower true (varsX 417) (qG_ 417) 4 := by
  have h := lift_ok (u := true) (ms := ([16,84,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 417) (T := qG_ 417) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior413 : Lower true (varsX 413) (qG_ 413) 6 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,100,101]).map swapRows ++ fixRows 136 0)
    (raw := varsX 413) (T := qG_ 413) (xs := [(inputs.getD 3 zero,1,9),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior412 : Lower true (varsX 412) (qG_ 412) 5 := by
  have h := lift_ok (u := true) (ms := ([33,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 412) (T := qG_ 412) (xs := [(inputs.getD 3 zero,128,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior409 : Lower true (varsX 409) (qG_ 409) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 16 0)
    (raw := varsX 409) (T := qG_ 409) (xs := [(inputs.getD 4 zero,1,17)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior405 : Lower true (varsX 405) (qG_ 405) 5 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,100,101]).map swapRows ++ fixRows 128 0)
    (raw := varsX 405) (T := qG_ 405) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior404 : Lower true (varsX 404) (qG_ 404) 4 := by
  have h := lift_ok (u := true) (ms := ([33,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 404) (T := qG_ 404) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior401 : Lower true (varsX 401) (qG_ 401) 4 := by
  have h := lift_ok (u := true) (ms := ([16,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 401) (T := qG_ 401) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior397 : Lower true (varsX 397) (qG_ 397) 5 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 397) (T := qG_ 397) (xs := [(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior393 : Lower true (varsX 393) (qG_ 393) 4 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 393) (T := qG_ 393) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior389 : Lower true (varsX 389) (qG_ 389) 4 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 389) (T := qG_ 389) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior381 : Lower true (varsX 381) (qG_ 381) 7 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,100,101]).map swapRows ++ fixRows 104 0)
    (raw := varsX 381) (T := qG_ 381) (xs := [(inputs.getD 3 zero,1,9),(inputs.getD 5 zero,1,33),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9),(inputs.getD 5 zero,1,33),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior380 : Lower true (varsX 380) (qG_ 380) 6 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 72 0)
    (raw := varsX 380) (T := qG_ 380) (xs := [(inputs.getD 3 zero,32,40),(inputs.getD 6 zero,4,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,32,40),(inputs.getD 6 zero,4,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior377 : Lower true (varsX 377) (qG_ 377) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 80 0)
    (raw := varsX 377) (T := qG_ 377) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior373 : Lower true (varsX 373) (qG_ 373) 6 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,100,101]).map swapRows ++ fixRows 96 0)
    (raw := varsX 373) (T := qG_ 373) (xs := [(inputs.getD 5 zero,1,33),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior372 : Lower true (varsX 372) (qG_ 372) 5 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 64 0)
    (raw := varsX 372) (T := qG_ 372) (xs := [(inputs.getD 6 zero,4,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,4,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior369 : Lower true (varsX 369) (qG_ 369) 5 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 64 0)
    (raw := varsX 369) (T := qG_ 369) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior365 : Lower true (varsX 365) (qG_ 365) 6 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,101]).map swapRows ++ fixRows 72 0)
    (raw := varsX 365) (T := qG_ 365) (xs := [(inputs.getD 3 zero,1,9),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior361 : Lower true (varsX 361) (qG_ 361) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 64 0)
    (raw := varsX 361) (T := qG_ 361) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior357 : Lower true (varsX 357) (qG_ 357) 5 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,101]).map swapRows ++ fixRows 64 0)
    (raw := varsX 357) (T := qG_ 357) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior349 : Lower true (varsX 349) (qG_ 349) 6 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,100,101]).map swapRows ++ fixRows 72 0)
    (raw := varsX 349) (T := qG_ 349) (xs := [(inputs.getD 3 zero,1,9),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior348 : Lower true (varsX 348) (qG_ 348) 5 := by
  have h := lift_ok (u := true) (ms := ([33]).map swapRows ++ fixRows 8 0)
    (raw := varsX 348) (T := qG_ 348) (xs := [(inputs.getD 3 zero,64,72)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,64,72)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior345 : Lower true (varsX 345) (qG_ 345) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 16 0)
    (raw := varsX 345) (T := qG_ 345) (xs := [(inputs.getD 4 zero,1,17)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior341 : Lower true (varsX 341) (qG_ 341) 5 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,100,101]).map swapRows ++ fixRows 64 0)
    (raw := varsX 341) (T := qG_ 341) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior340 : Lower true (varsX 340) (qG_ 340) 4 := by
  have h := lift_ok (u := true) (ms := ([33]).map swapRows ++ fixRows 0 0)
    (raw := varsX 340) (T := qG_ 340) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior337 : Lower true (varsX 337) (qG_ 337) 4 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 0 0)
    (raw := varsX 337) (T := qG_ 337) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior333 : Lower true (varsX 333) (qG_ 333) 5 := by
  have h := lift_ok (u := true) (ms := ([16,66,67]).map swapRows ++ fixRows 8 0)
    (raw := varsX 333) (T := qG_ 333) (xs := [(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior329 : Lower true (varsX 329) (qG_ 329) 4 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 0 0)
    (raw := varsX 329) (T := qG_ 329) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior325 : Lower true (varsX 325) (qG_ 325) 4 := by
  have h := lift_ok (u := true) (ms := ([16,66,67]).map swapRows ++ fixRows 0 0)
    (raw := varsX 325) (T := qG_ 325) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior317 : Lower true (varsX 317) (qG_ 317) 6 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,100,101]).map swapRows ++ fixRows 40 0)
    (raw := varsX 317) (T := qG_ 317) (xs := [(inputs.getD 3 zero,1,9),(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9),(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior316 : Lower true (varsX 316) (qG_ 316) 5 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 8 0)
    (raw := varsX 316) (T := qG_ 316) (xs := [(inputs.getD 3 zero,32,40)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,32,40)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior313 : Lower true (varsX 313) (qG_ 313) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 16 0)
    (raw := varsX 313) (T := qG_ 313) (xs := [(inputs.getD 4 zero,1,17)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior309 : Lower true (varsX 309) (qG_ 309) 5 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,100,101]).map swapRows ++ fixRows 32 0)
    (raw := varsX 309) (T := qG_ 309) (xs := [(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior308 : Lower true (varsX 308) (qG_ 308) 4 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 0 0)
    (raw := varsX 308) (T := qG_ 308) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior305 : Lower true (varsX 305) (qG_ 305) 4 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 0 0)
    (raw := varsX 305) (T := qG_ 305) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior301 : Lower true (varsX 301) (qG_ 301) 5 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,101]).map swapRows ++ fixRows 8 0)
    (raw := varsX 301) (T := qG_ 301) (xs := [(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior297 : Lower true (varsX 297) (qG_ 297) 4 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 0 0)
    (raw := varsX 297) (T := qG_ 297) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior293 : Lower true (varsX 293) (qG_ 293) 4 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,101]).map swapRows ++ fixRows 0 0)
    (raw := varsX 293) (T := qG_ 293) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior285 : Lower true (varsX 285) (qG_ 285) 5 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,100,101]).map swapRows ++ fixRows 8 0)
    (raw := varsX 285) (T := qG_ 285) (xs := [(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior277 : Lower true (varsX 277) (qG_ 277) 4 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,100,101]).map swapRows ++ fixRows 0 0)
    (raw := varsX 277) (T := qG_ 277) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
def generatedKnown : List (Nat × Nat) := [(508,7),(505,7),(504,6),(501,7),(500,6),(497,6),(496,5),(493,7),(492,6),(489,6),(488,5),(485,6),(484,5),(481,5),(477,7),(476,6),(473,6),(469,6),(468,5),(465,5),(461,6),(457,5),(453,5),(445,7),(444,6),(441,6),(440,5),(437,6),(436,5),(433,5),(432,4),(429,6),(428,5),(425,5),(424,4),(421,5),(420,4),(417,4),(413,6),(412,5),(409,5),(405,5),(404,4),(401,4),(397,5),(393,4),(389,4),(381,7),(380,6),(377,6),(373,6),(372,5),(369,5),(365,6),(361,5),(357,5),(349,6),(348,5),(345,5),(341,5),(340,4),(337,4),(333,5),(329,4),(325,4),(317,6),(316,5),(313,5),(309,5),(308,4),(305,4),(301,5),(297,4),(293,4),(285,5),(277,4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem generatedPrior : Known true generatedKnown := by
  intro e h
  simp only [generatedKnown, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prior508
  · exact prior505
  · exact prior504
  · exact prior501
  · exact prior500
  · exact prior497
  · exact prior496
  · exact prior493
  · exact prior492
  · exact prior489
  · exact prior488
  · exact prior485
  · exact prior484
  · exact prior481
  · exact prior477
  · exact prior476
  · exact prior473
  · exact prior469
  · exact prior468
  · exact prior465
  · exact prior461
  · exact prior457
  · exact prior453
  · exact prior445
  · exact prior444
  · exact prior441
  · exact prior440
  · exact prior437
  · exact prior436
  · exact prior433
  · exact prior432
  · exact prior429
  · exact prior428
  · exact prior425
  · exact prior424
  · exact prior421
  · exact prior420
  · exact prior417
  · exact prior413
  · exact prior412
  · exact prior409
  · exact prior405
  · exact prior404
  · exact prior401
  · exact prior397
  · exact prior393
  · exact prior389
  · exact prior381
  · exact prior380
  · exact prior377
  · exact prior373
  · exact prior372
  · exact prior369
  · exact prior365
  · exact prior361
  · exact prior357
  · exact prior349
  · exact prior348
  · exact prior345
  · exact prior341
  · exact prior340
  · exact prior337
  · exact prior333
  · exact prior329
  · exact prior325
  · exact prior317
  · exact prior316
  · exact prior313
  · exact prior309
  · exact prior308
  · exact prior305
  · exact prior301
  · exact prior297
  · exact prior293
  · exact prior285
  · exact prior277
def generatedSamples : Array (Bits × Bits) := #[(BitVec.ofNat 152 (0xffffe039839fe00001003013c1003100c0327f), BitVec.ofNat 152 (0xffffe00000001ffc0000000000001000401025)),(BitVec.ofNat 152 0, BitVec.ofNat 152 0),(BitVec.ofNat 152 (0xffffe0c20c60e24c0601c06c4204c21304cd93), BitVec.ofNat 152 (0xa0ca08400000a0240a4c0044011044492)),(BitVec.ofNat 152 (0x10010030490381e03818427049c270e1c), BitVec.ofNat 152 (0x1a5fa58420005a2645afc0250094250e18)),(BitVec.ofNat 152 (0x604607c0924c0e00c0e083808e0380fe0), BitVec.ofNat 152 (0x1053050020005024050b002800a0280b40)),(BitVec.ofNat 152 (0x18007f80103b00000ff030c00f003ff000), BitVec.ofNat 152 (0x5a00029400100489a5010400f0012a000)),(BitVec.ofNat 152 (0x7800001c000fff0003f000fffc00000), BitVec.ofNat 152 (0x5a05a7bc003a5d9ba503f000f4a800000)),(BitVec.ofNat 152 (0x1ff800001e03ff0000003ffff000000000), BitVec.ofNat 152 (0x5a528002a59120002f92a000000000)),(BitVec.ofNat 152 0, BitVec.ofNat 152 0)]
def generatedColumns : List ColumnInfo := [(1,0,508,0,7),(4,0,505,0,7),(5,0,504,0,6),(8,0,501,0,7),(9,0,500,0,6),(12,0,497,0,6),(13,0,496,0,5),(16,0,493,0,7),(17,0,492,0,6),(20,0,489,0,6),(21,0,488,0,5),(24,0,485,0,6),(25,0,484,0,5),(28,0,481,0,5),(32,0,477,0,7),(33,0,476,0,6),(36,0,473,0,6),(40,0,469,0,6),(41,0,468,0,5),(44,0,465,0,5),(48,0,461,0,6),(52,0,457,0,5),(56,0,453,0,5),(64,0,445,0,7),(65,0,444,0,6),(68,0,441,0,6),(69,0,440,0,5),(72,0,437,0,6),(73,0,436,0,5),(76,0,433,0,5),(77,0,432,0,4),(80,0,429,0,6),(81,0,428,0,5),(84,0,425,0,5),(85,0,424,0,4),(88,0,421,0,5),(89,0,420,0,4),(92,0,417,0,4),(96,0,413,0,6),(97,0,412,0,5),(100,0,409,0,5),(104,0,405,0,5),(105,0,404,0,4),(108,0,401,0,4),(112,0,397,0,5),(116,0,393,0,4),(120,0,389,0,4),(128,0,381,0,7),(129,0,380,0,6),(132,0,377,0,6),(136,0,373,0,6),(137,0,372,0,5),(140,0,369,0,5),(144,0,365,0,6),(148,0,361,0,5),(152,0,357,0,5),(160,0,349,0,6),(161,0,348,0,5),(164,0,345,0,5),(168,0,341,0,5),(169,0,340,0,4),(172,0,337,0,4),(176,0,333,0,5),(180,0,329,0,4),(184,0,325,0,4),(192,0,317,0,6),(193,0,316,0,5),(196,0,313,0,5),(200,0,309,0,5),(201,0,308,0,4),(204,0,305,0,4),(208,0,301,0,5),(212,0,297,0,4),(216,0,293,0,4),(224,0,285,0,5),(232,0,277,0,4)]
def genData3 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x48f30918301804798f19b4e95904dc134863087ace276ad4a6ec002690c601f59c9ed5a04dd8404d218c03eb389dab409bb0809a431107d971bb56813761013486208face2772d026ec282690c211f59c4ed5a0e613704d21)
def genData4 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (0x37edab64d0b2eca322c72fab9ad2b32aaa5a829ba5a952408b2268820c7e1f2741ca6a1946017a5d16e5a162571565414a5113e4e1324b1264811a4510e3e8f43b8da350ce320c22f0b62c09c25890228841f8781c86c1986016854138481083c0d8300a824078180480c01800f101c04dd956418404d21e601c05a5a31195444910e422c75a5a01195444910e421c75a5a01195444910e421c05a5a71195444910e421a469d4065b5444910e4214a51da065b5444910e406c75a5a31195444910e405c75a5a31195444910e221c05a5a81195444910e105a4661a04dd5404d21e026c75a5a81195444910e025c75a5a81195444910d901b46e5375518004d21d805b46c1376195404d21d221b16c1686484655110d211b16c16864c4655110d107b9521a04dd5404d21d031b16c16865c4655110c905b46c3a84dd5404d21c905a4ee1a04dd5404d21c905a46c3a84dd5404d21c623ba6c1691195444910c621c0ee9691195444910c427baadd691195444910c427ba6dd691195444910c426c7ee9691195444910c425c7ee9691195444910c233b9685a05a04655110c231b16c3a95a04655110c147b9ea1a04dd5404d21c147986d3a56413704d21c02fa9ec9a75a04655110c01fa9ecda75a04655110b903c96d1375518004d21b903c06d1375518004d21b807c06d1376195404d21b301c9505905518384910b107c96d1375518004d21b107c0691984dd5404d21b047c96c1376195404d21b02bc26dd686404655110b027c26dd686444655110b01bc36dd686404655110b017c36dd686444655110b00fc36dd686484655110b00fc26dd6864c4655110a943ca6e5375518004d21a907ca6c1376558404d21a907c8691a04dd5404d21a907c06d3a84dd5404d21a907c0693a84dd5404d21a905c4ea1a04dd5404d21a623ca6c1691195444910a621c0ee9691195444910a427ca6dd691195444910a425caadd691195444910a425c7ee9691195444910a233c9685a05a04655110a231c1ea5a05a04655110a231c0ea5a15a04655110a147c96c3a84dd5404d21a02fca6dd686484655110a02fc26dfa95a04655110a01fca6dd6864c4655110a01fc36dfa95a046551109941c4ed5a94dd8004d219907c06d3a84dd5404d219905c9ed5a04dd8404d219905c6ed5a04dd8404d219905c4ee1a04dd5404d219905c4ed5a04dd8404d219905c0ee1a44dd5404d219147c96c3a84dd5404d219146cb661a04dd5404d219145c4ee5a04dd8504d219145c4ed5a0e613704d21902fc26dfa95a04655110901fc36dfa95a046551108c47c66d3a56413704d218947c86d3a56413704d218947c56d3a86413704d218947c56c3a86513704d218945c4ed5a0e613704d2188c7c66d3a86413704d2188c7c66c3a86513704d21884fc66d3a565d8384910) else (0xc0a01c04c103015c0482c04c100003015c0482c04c130a0103015c048260a0160a01a03c1a03c10280f0542804001813068130406055812080a0568120940f0640f04000000000000000000000000000030a0100030a0100000000000c0f0400000000000000000000000000000000000))
def genIndex4 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xf0f1c5f092f0e346caf0f0e420)
def genData5 (j : Nat) : Nat := if 3 ≤ j then 0 else (if j<1 then (0x4910ca1f52a1b0eaa2648864a7a6e919759112443232d234ecb6a8892218f0669914118384910c78334c8228c1c2488623ba9681681195444311cd8752b408caa22188dea5a15a04655110c46b63d4ad0232a88861c7a8651904dc134870e3cc748c826e09a43871e63a06513704d21c38b48d07309b82690e03fa9a9d681195444301fd4b4eb408caa22180fadfa95a04655110c07b6fd4ad0232a8885f01b46053055132442e83dab409ba82a1a43741ec1a44dd5404d21b84f6ccbc8caa224885c25b6a5e4655112442dc0da32282307092216c8ec1a4605544c910b62368c0a60aa264885b05b46455460e12442ce1dcb489bb0009a43670ed1a94dd8004d21b38760d226ec002690d987b96813761013486cc3db3409bb0809a43661ed1a04dd8404d21b30f60d4a6ec202690d987b06993761013486ca3dc3409baa809a43651ed5a04dd8404d21b28f68d026ec282690d947b06913761413486ca2d87509baa809a4360bec9a75a04655110b03f66d3ad0232a8885723b06614550d12442b30dd280cb6a889221551ee5a04dd5404d21aa4f68d3b2caa224885525b4a9d9655112442a92da52ecb2a889221543ee5a04dd4550d21a8cf74a3b2daa224885467b469d96d5112442a32dd28ecb6a88922149c6e54164186d5110a4cb72a0b20c36a890d23bb9681681195444291cd8752b408caa22148dee5a15a04655110a46b63d4ad0232a88851c7b969137600134868e3dcb409bb0809a43471ee1946413704d21a38f68d07309b82690d1c7b0693984dc134868e2da730c826e09a434716c3986513704d21a07f72d3ad0232a888503db9a9d681195444281edbf52b408caa2213516d3a56413704d219a4f74cbc8caa224884d25baa5e4655112442692da54ecb2a889221343ecda461d544c9109a1b67d428eaa264884a67b06a54161b544864e3da341cc26e09a43271ec1a4e613704d21938b69d43209b82690c9c5b0ea1944dc134864a7dd32eaa30709221253ed5a95d18384910929b69d2b2ec1c248848cfb66a57460e12442237db349cab0e9922111bed9a4e55805cd2180ff6cd272ac3a64887901b44dd5460013487c80a4a6eaa30009a43e4051d814c1544c910f00b689bb0caa02690f105a466137550134878829bb2ac830809a43a416d3a84dd5404d21d20b49d426eaa02690e621696804655112443302b4b46232a8892219095a5a71195444910c44ad2d408caa22488614798e95904dc13486ca1dab529bb0009a43641ee1a44dd5404d21b20f6ad026ec202690d905b4ea137550134868a3dcb409bb0a09a43451ed5a0e613704d21928f6ad07309b82690c627ba5a44655112443802a426ecb6a809a43a104dda6d518004d21d00a6ed352ac202690e045a94dd86d50134870229bb4dca30a09a43411ee13765b5404d21) else (if j<2 then (0x70d3851c02dfb6fab789b84dbc6ce3625b06d636a834f5a6ed2468f342d9d6ccb65c322d8f0c7262930c9858c0c5fcaf997c0bc05dd2e69728b8e5bdada16aab42597ac71612b035782b75594aaa53ea9a94c8a5151f28e1464a2c50ca8193e69d34e026b53349874c0a5b92d09484a12489238909481a3f51ee8e4468a32d18a8bf4562299126880436a19d0c284e42420d505e81c40b20410147f73f89facfca7df3ec9f4cf9a7ad3cd1e50f0276e3b41d88eb87563a19cc0e547173821bc4dbc6cb3629afcd726b33569a9cd4269b34a9a08cde6693319974cae6513259914be259d2b1943c9764672098efc6f03241750a5852028a128092842020a10207f835416308e035411c0470007d01476053055132443e80a3a42982a899221ec06d1814c1544c910f60346c0a80aa264887b01846053055132443d80a4242982a899221ec0509814c1544c910f60282c82a8c1c24887981b44dd9460013487cc0d826ec830809a43e60505974118384910f2876ad4a6ec002690f941b94dd5460013487c88a3b02982a899221e41ee1a44dd5404d21f20f6ad026ec202690f907b351d8155132443c82da26eaa30009a43e416c1376558404d21f20a90d026eaa02690f9054165d5460e12443c22d826ec32a809a43d886c1691195444910ec4294a032daa224887461a750196d5112443a30a3b40cb6a889221d09add691195444910e84b6eb488caa224887425695d17655112443a12a528ecb6a889221ce0651914118384910e70328c8228c1c24887341916415460e12443984ca320aa30709221cc1651915518384910e46362b4320232a8887231b05a19111954443918a4a82c830daa221c8a6c1686484655110e44b62b4324232a8887225495059061b5448790cd82d0c988caa221c856c56864c4655110e38322c82e8c1c248871899465d0460e124438c4ca320ba30709221c61651974518384910e30b28c8ae8c1c24887147b968137614134878a3dab41cc26e09a43c51e63a56413704d21e28b30d026eaa02690f10d9465d5460e1244381d5bad0c808caa221c0e6dd686404655110e07360b432e232a8887036b75a1911195444381adbad0c888caa221c0d6c56865c4655110e06b28cba82c36a888702eb75a19211954443816dbad0c908caa221c07add6864c4655110e03b6eb4326232a8886f03b16913055132443780d2302982a899221b41ee9478c5544c910da0b48d026eaa02690eb81a95050460e12443518d0b40b408caa221a706a5a44dd8004d21d30b52d026ec202690e985a668137610134874a3dc74ac826e09a43a51ed7a86413704d21d28f6ad07309b82690e947a8e95904dc134874a3d43409baa809a43a516c3a84dd5404d21d28b48d026ec282690e661a468196d5112443313dd2d2232a8892219895a5a7119544) else (0x4140825882620d0c41408258418100206040c010240d04060cd0082c14604180418041010684c19a01051100481a0e0a3020c020d850602094500e0a3020a020f02608000006057024104e4100000c040800603c106560402001958100b01e0800cac080580f0481808120204090102c19a0104a199010461905850c1030106a28040c0ae0482065604020302b8120b01e0a83c10302b812080c0ae048200008802c28064040d03c16010340206804081202064040a808161430402a145040c041d00810121e0c0401000024040c8081608020caa0804c0f0681e0a808150d020480810182ac12080a0ad0482020140800012020602608000141a040a0d0341a0683408001808102834080602040000a0982000000000050568241483c1001940832810000005010321a040901026020581e0b03c1a078200000000000004808130102000000000020eb862828c0ca04081a320eb862828c0ca041804300fc05a5101050883ad18a0a30328101068c43ab1890a28324101068d03ae18c0a2833010c010c43ab1890a28324101068c43ab1890a28324101068d0158ca404e12310f1602b194809c24602110f1a02b013808443c480ac652027091808443c600021d10a082020d10021d10a082020d10000040aa651026891408243c6012a06982060d7010a02580d604181bc021404b01ac08303780428095035810906e8085012c06b020c0de010a02540d3040c1ae021611107582440d602b00f7fe3fd9fc6fd07e53ea9efaf777abbcdde48f117723b11d62e84738b9adccae5f72cb8e5c4ce2)))
def genIndex5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xa0c3c00c137c00f0034001037c004267416894602b286f63b88fe4b8f00242800d301df045c48401cc4ab07bc003903c00e953454f001c8d2071e398231631e0fc00bf000c41209941bf003e55f003c2d5913c00d06bc00f003c00c0f3c2f1155e3ac048021b883c00f000e47e009049f003c08f003c00f003439d08fc00229e04ef003c00f00021df000c38f003c003062c37f003c00f003c00f001c5680d740a42bb02a1870a4af0bac5290c980e7247c00e14f4c8d0f903bf003c00f003c00a02423dd0c72c67011424f003c00c93bc00f003c00000c843f0da850b019447d088c2c52df027f001833f065014f003c00f003c009868c4b00a7c00804e48a2109c3a7083845892e252705580ff003801f003083f003c00f002a21422fc00407e653e146046f003c00f003c00f01784c6043c005937c00f00302552cbe50e0f7c00e253c00f000844205dc4f7102c0c1a4600a802f80631804004765684024808b08c4c)
def genData6 (j : Nat) : Nat := if 7 ≤ j then 0 else (if j<3 then (if j<1 then (0x21ca959198191124432719164186d5110c996519161b544872659164186d5121c8e5a19011954443235686444655110c8b5a1921195444321d6864c4655110c71e61944dc134871c7986413704d21c71693984dc134871c5a0e613704d21c0f5a19711954442f83a3505044c910be06923141132442f21a5d210444910bc86974141112442f21a4c195444910bc86929055112442f21a49015444910bc86834855112442f21a0d1d5444910bc86824655112442f21a01195444910bc26913055132442f07a3505544c910bc16923155132442f05a31195444910bc16833151543486e31a0d911655110b51e95904dc13486d25a79195444910b4969d4055112442d25a71195444910b496937655112442d25a4a5d5444910b43e8d4755132442d0da48dd544c910b436913755132842b25a81195444910ac96838151543486a65a950586d5121a71ea1944dc134869c7a86413704d21a71693984dc134869c5a0e613704d21a53e959760e12442726a991954449109a9ea5641911244223fa95a04655110e604de8460013487981376128004d21e604dd8460013487981105d18384810e504df546001348794137a158004d21e504dd85a0013487941376158004d21e504dd5460013487941105d58384810e4152137d5013487905484dd5404d21e414de956101348790537a158404d21e414dd9561013487905376168404d21e414dd856101348788537a198404d21e214dd86610134878453761b5404d21e114dd865501348748964640645cf21d215919119173c874463765b5484d21d114dd96d50134874153165a855d031c8952196d50134871c1984417384810c7061d93a0b108431c180644805cf21c704dd90206534871c1376408190d21c704dd90205534871c1376408150d21c7025d814c13244318980650805cf21c614dd9420653487185376508154d21c61261375054348714980654805cf21c5166137d5013487145984dd5404d21c514df9461413487145376548190d21c514dd9520543487144984dd5154d21c314dd96206434870c5376588150d21c235919819173c870553165b845d431c134dd96a1743c86a61a6d518004d21a91a8f7161b54486a25a6a558404d21a70ea137a00134869c3a74418384810a61ea137a1013486987a84dd8404d21a616903760532c42985a40dd814c910a51ea137d5013486947a84de8504d21a51ea13761413486947a84dd5404d21a516943760532c42945a50dd814c910a1369b5460e72c4284da39c986d502196168b974c5740c6545a2e5d315d431923ea56419173c8644da6a56845cf2191369a959d173c8644da6a56245cf2191369a9585173c86265a961b5404d2189969b94614134861cba9600805cf218716a7878c532c421c5a9ce23704d218716a687cc6534861c5a9a1f3190d21) else (if j<2 then (0xc910bc66913055132442dc7a46413704d21b71e81944dc13486dc6a98c5744c910b69e91965d112442da5a4dd56444910b63e91904dd43486d8fa461d344c910b59e999755112442d66a76595444910b596a77655112442d65a6a5d5444910b5969a5755112442d4fa56413750d21b53e95874d132442d2fa851d544c910b4be894755132442d2fa0521545cd21b4b6918755132442d2da449d544c910b47e8d4755132442c3fa661e4655110b0f69a8791954442be3a0651814c910af26a50460e12442bc5a94518384910aec6918141132442b35a4605544c910acbe818751543486b2da4609544c520a9d6a54161b544429cfa95d18384910a73e919760e124429cda95d18384910a736a11460173c8696fa265d8655110a57e8d976195444293fa851d544c910a4fe91976195444293fa361d4550910a4f692976195444293da4a1d8655110a4f691875513244287fa465d86d51109f8e819850d124425e7a66537544910979e9597591124425e5a9dd5644491097969b955d1124425e5a5e597444910973e8d985d1324425cfa0661145cf2197368f985d13244256fa961d544c91095be95985d13244256ea9551805cd2195b6939561d3244256da4e55805cd2194fea5879195444253da9a1e465511094f69297619544424efa6661744c9108f9e81984595448617fa961d544c91085fe95985d13244217da4e55874c91083fe99985d132443f0231501544c910fc05053055132443d8237505044c910f4851d54c0d12443d2140dd95444910f428dd4055132443d09474c1544c910f418dd4155132443d05a44dd5404d21f4151e3155132443ca1675016444910ee050d8141132443b81414118384910ed06053055132443b2181501548c910ec86054055132443b21495518004d21ec850154e0d12443b212160145d0910ec84854061742443b11814c14550d10ec150d8155132443b05415518384910ea85919160064487a254950586d5121e706a537600134879c1a44dd8004d21e704dd9460013487985a94dd8404d21e616993761013487985a04dd8404d21e616054845173c8798543605744c910e614dd9061013487947a84dd5404d21e516913761413487945a04dd8504d21e514dd54600134879258748545d0910e4961d125154188392547605548c910e4951d8155132443925475538344910e454c585601740c790d49551839cb10de064d4141132443721905174344910dc852554c0d12443721406574344910dc850195991124436a1646406444910da15919319112443661a065b5444910d9850196d5112443626699195444910d895a44655112443525975174344910d4951d95d0d12443525476566444910d295919719112443465a765b5444910d1951d96d51124433c193605044c910cf06459060e12443325956418404d) else (0x44c910f4350d2755132443d0d37515435c121f29e994759112443ca57651d6444910ef0691814c132443bc193605044c910ef06450460e12443bc1904518384910ef06053061132443bc1814c1244c910ee86918141132443ba184605044c910ee85212141132443ba1484118344910ee85098141132443b9143605044c910ee25250460e12443b85494518384910ee150d8245131483b51814c1544c910ed26415460e12443b45915518384910ecc6058091954443b3181501544c910ecc51d8160154443b31416018655110ec96918155132443b2584605544c910ec95215460d12443b2548485544c910ec951d5460213487b2542605544c910ec95058255131483b19484c1544c910ec550d8155132443b0d495518384910e9c6816845954443a71866011655110e9c5a15045954443a714164186d5110e995059061b54487a39a05a04655110e8d6856811954443a356851d1655110e8d5254161b544439c9974118384910e726417460e124439c7a86513704d21e71ea1904dc134879c793605744c910e7169137600134879c5a04dd8404d21e7165d1460e124439c5915d18384910e714611460173c879b187505044c910e6a61187411324439a94849d044c910e6a50987411324439954361d144c910e6550d815d13244398d495d18384910e635211460173c8794fa565d8384910e5365d5460e1244393987501544c910e4d61d415513244393547605544c910e4be89875154244392d8461d544c910e4b521546017348792d4849d544c910e4b50987551324438759750586d5110e0fa9d681195444383da75a04655110e0f5a1745d9544437c3a164d044c910df066130451324437c193605044c910df064d21411324437c1924c1144c910de86614050d1244379193505044c910dd86819655112443761906595444910dd85419655112443733946011655110dcc6458091954443731816424655110dc9e454550d70487725985154344910dc95255484d7048772547e595444910dc951d95991124436a56465c6444910d9969196d5112443665695d95444910d71651904dc134875a7a951e6444910d69e919759112443566a76595444910d59a5d9655112443566576595444910d5969d9655112443565a56537544910d5965d9655112443565576595444910d4b65d4550d704873d1984c1144c910cf464d81411324433c9906518384910cf16459460e12443371985411655110cdc6459061954443371896011655110c9e6519061b544432759464586d5110c9b6519061b5448723fa95a04655110c8f5a197119544431d793e458750d10c7365d9460e1244307d9465d86d5110be8e917641112442fa1a4605044c910be86912141132442f27a45d95444910bc969e4655112442f25a71195444910bc96918155132442f25a4485544))) else (if j<5 then (if j<4 then (0xce21934314861d0bc216942b485450a4213f426c84b508f2115420c840d08020f741e883c507720e541c4836506820cd4194831d05c20a9414c828d04d2091411081fd03b206d40d4818502f205540a4812501d2031405c80ad014201f4038804d0051ffb3ff07fd4ff91fef3fd87fa4ff31fe33fc07f5cfea1fd13f9c7f2cfe41fbf3f6c7eccfd81fad3f547e9cfd21fa13f187d94fa21f1d3e047bb4f661eb13d1479bcf271e213be876d4ec41d673a687464e7c1cdd396c720ce2b1c2337f86f54dd41b7b369c6c84d7d1acd3528699cd1a1a0733c066b4cc6196b327c6474c7e18c93120618cc27182d30305fdcbe517972ee05d24b8b16ef2da85ae4b49166b2c70582cae915ab2af05514a8c14f1297c522ca2c142b27fc4f449d5137d26ac4cd498a12f325b04adc94e128124c048fc90f120923b846ec8cd1179228c447c87c10e9219c429c8401065209440d481010051fa43edc7c80f6f1ea83ccc78c0f151db83aa473e0e5b1c7438646f60dbf1b3c35f46ae0d2f1a04333c6510c7518a8309c6030be517882e8c5bb0b4916382bbc55b0a891494282c4ef09b11308255c49508fd11a0228c43b084910381fbc3e1078f0ec41cd438406db0d5c1a0432a06270bd016a42b5052509cc131424c047708ac10d420703e107800e7c1b9035106540bdc16202a30504095411101dd0330059409300e70174026403300330000fe064d4141132443f81488c5044c910fe050d8141132443f8143485044c910fe04e14050d12443f41814c1544c910fd04853055132443f21a75015444910fc865d4055112443f21909195444910fc86054055132443f21476415444910fc85017655112443f21405518344910fc84854055132443f11414c1544c910fc44c54540d42443f09a3501544c910fc25213055132443f09424c1544c910fc1cc54550d70487f05488c5544c910fc150d8155132443f0543485544c910fc14e14550d12443ea1675016444910f8cd918045954443e27645d95444910f70605305d132443da3a45d90444910f6861d4141132443da127505044c910f625223741132443d894361d044c910f6250d2741132443d87a351d4344910f616813750543487d854361d144c910f6150d815d132443d854349d144c910f6150d215d132443d853851d4344910f614dd4150d70487d47a56413704d21f516813755013487d2987501544c910f4a49d4055132443d27a551d5444910f49e8d4755112443d26979195444910f496a14755112443d25a351d5444910f4965e4655112443d2587505544c910f495d17655112443d2547605544c910f4951d5484d70487d25475518344910f4951d2155132443d2541551735c121f4949d4155132443d19474c1544c910f43e8d4755132443d0da04dd4550d21f435223755132443d0d4361d5) else (0xa41541341060d60a6096066056022806925104d041835a21a1d819815808a83181991881090f00c8021d0c506586104183c031008703311a19801218f00c1021c2d606425244003422240870b509f91981000d0889021c0da06405644003402a408703602191981000d00a9021c0d8468c64054c40034408703311a19801218f00c1021c2d6064252440034222408703681901591000d00a9021c0d8085465040034029408703311a19801218f00c1021d0e8095069065040835809804843a63142841941020d6021e0e809606a06604103700870b509f91981000d0889021c0d808646604003402a408703641901551000d00a5021c2d427e466040034222408703602191981000d00a9021c4e84a069805804844063c701a41541341060d60a6096066056022905904b04323f23983583182d829824a01a894813810c0dc88c87c06c05c022885484c848846840c34c28c24c18c14c10b01a894813810c0dc88c87c06c05c02290c5065040035008523121931821030f00c2021d0c5065040035008543141941000d402144c4464440034408503611a01529400d102190e8095069065040835808743141941000d402150c5065040035008543a63142841941020d6021c4c4464440034408503611a01529400d1021809204a842c3f03703380b8048216212a1030d30c30bb02b01220c6066040036008583181981000d802144e84a069805804844063c781681291098f98ec0dc0cc0b2205a04a44263e63b03703302f01b017010b81681291098f98ec0dc0cc0bc06c05c042e05a04a44263e63b03740b404801a894813810a0da88a87a06a05a022806a25204e04303722321f01b017008a03311a19801218f00c1021c4c4464440034408503401da19013a1000d006a02202d407706425044c03422041880b509f11d013c1000d088106229135220a41d47f28fb51cca35d46728c55178a2cd45528955118a1f543a286b50b8a13542228415064a08d40a27ff4fe09fb53f227d54f989f0d3dd27b74f5c9ead3d127814ef09da53b327574e9c9d1539b27214e249c2538326f74dd09b7d36b26cd4d7c9ad5356269d4d289a1533e26734cd4996d32326374c5c98ad314261f4c2c97ed2f625e34bb4972d2e125b34b6096b52cf259b4b3096552c925894af495c52b425594aac95352a2252f4a40942d28124f349d4939d27224e149a4930d26024bd497492ad24e24934908920523c246f48b490fd215241547f48fc51f423df47b88f651eb23d347a08f1d1df23bb47648e8d1cd2391471c8dfd1bb236d46d48d851ac2355468c8cf519a232b46388c35185230145fc8ba517022d745a88b4516722cb45788ae515822a7453c8a3d140227744dc8995131225944a0890511922294440887510a220b440487e50f821e743bc87550e921c94368867d)) else (if j<6 then (0x6b066041036008743a63142841941020d602601210eb0c40970650400370087c3141ac19c1000d4021a0eb0c60a206604103700b0048439427015010206150e509c828818808503ca3302a11a11020a2061c0fc0b4440828818503d02b21040a406140e98c40a0864041029019008823ae31228327a1909630f40d40c240fc088054250029022408713912740a0c4e449d029019008513912740a0c4e449c05404c43c513912701519401309110f1c4e449c05465004c24404043c814202201e01a6066021806905504d43d819808633002d02b1278158138128102205665204e24604243c613912701040a104e449c041028413912701501301010f184e449c05404c04043c604314202201e01a60a6066022105504d04143d829819808703f02201549420d00a4088069022486803403022c809804603ac31028419010888806802204e449c05465004c24404043c80430420c102201e01a3021c32810c30485484c84060430c20c102201e01a3063022032a05625204a24604203e23880ca81589481289181080f88e2032a05625204a24604203c70ca81589481289181080f1c8e98c4095864840035808763121a61961000d202188ea8c40968648400368087a3121aa19a1000d2021832a05604a04203c513a02211000a902144e8468440408c045139127015806104e449e02a01a008513912720a206104e449c828818413912720a206202144e449c05443c818513912720a206202148d88d0cc0333012701519401309110f1c0fc0b4250828820513a12811020a209144e84a0440c08c04533012701519401309101010f202f82b0252040a20a1c61361331311301af8101a0368082236234231330104e449c040828818808633012701501301010f184e4828818808412720a206202100fc0b4828303f02d3020c4e449c828820433012701519401309101010f202f82b02508284043215a94213a11210188e8094840035804521a00d202601108e8094840036804521a00d202a0110033012742241e41a815813812810244e449c05465004c24404043c80ca41549441249141040f1e0c6066040036008583181981000d802160c6066040036008523121931821030f00c2021e0e809606a066041037008783181981000d802160c6066040036008583181981000d802160eb0c60a2066041037008723121931821030f00c2021d0e8095069065040835809804843a63142841020d6026011e0e809606a066041037008783181981000d802160eb0c60a2066041037008783181981000d802160c6066040036008583181981000d802160c6066040036008583a02581a81981020da021e0ea8c60a2066040836808713a1281a601601211018f1c4e84a069805804844063c701e494413c1060d6886876066052610c09606b04183780b804701) else (0x28100834100a04001520c20a0c8288182202050641127048181202044e68c4808340604828818201505018110f20a08258830220604009620c08830828220c20a09035031028313920208023104830028280204018100604020d0408100408a054830028418520c0483002820002a0182206048181619a020b0a3041808382d20608818102040828212741a0804c10150449c182d206084e412060404d018240604828818240604818120a06440828282d20c20a0c258830242d0400204011390425884c036028400a40809034140c0425803020060404e0282000013006080000020181015206098081602040a009c20040810270425804c834309620c0804d03501830960484d018220604000009640c0810a0e8200001840a3c20cac100b03c103981008040d05030121000d6010c86803480980449106089020d040037008341ac1000d40211030140c050301000000020181a02040619068a2840282a060a810004c048242d048b41010a81a0f040c15c12080e4180806028120d00a0802a01820081810050a0f449c31270449c100000009640d0804100404010100606943c21392310a8081010040e810049c1127060fe0f0202801a0849c112704080606018160205808181a060e4122706068100a3c10ca41040f0e04203e238301808160f04001380a0804c0182139a31088c410100404c1013048281a1aa0209808111010208002030100000068100508180a040000816813090fe08820008270609c1813068081a020601810205810283c1028681a3aa1a0a40810000183c10183c1439050f2078200000000000001028100000000868121a04000000000013a1283020c0fc0b4055440828c08603f11a015910102144e449c055029019008613920a206202100fc0b4c08303f02d51010f20a140fc0b6440c08443ae31428c1941020d184e84a0440c08403f03d139431202140fc08805525083402a408723a21a01221030f2026011c0fc8d80b446805483082a820818c08a03c02a92790f20a2062041c0fc0b4828818c08503ac31028819010488406402200f40ad029018483982701580f206160e609c054818403f02d01509441020a180fc0b4055250834830828824823a22832721030f6026011c2e429c05525004d04404023c80ca04321521321028e1b0c506b067040035008643ac31025c1941000dc021e0eb0c606b066041036008743ac31025c1941000dc021d0e90c40970670400370087c3141ac19c1000d402184e809405844003482d404703f02201511020d20c00a608902260eb0c60))))
def genIndex6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x3c00285b807de0036356cac1109c4964171c3bf00045500339d85f001e0004b1ba82f000225302998b7b16aa20b80e804400b4d0fc811c9a212d832c8412814c0070e26e0475076f00004cfc39286d28cf71b1202f800c00c6073c00787e1168619b64fb4aa535be001846f921f001525c85c3d61b0d181f18124d8bf001e00295accbbc08d101a2464471f0013116e46ad9900de00ad85878009072a12fc007800717a65cfc0024a13916a102c1af8001030622f061602170eb401082cf8008059e003e4ee879eb31e003843b822f0010274c19f800e821e003c007800e01bd0e7c007811f001e003c00492a1003e002822f800e13112fe432e83cf000e2c52410218d14c2af6c40c032f00182b943c6813f001050c028f85d1087e002003b43ab040418e827f06b08d3e003c0032bef000807c21c7800426be0d0c208837414900a4e505c80306db15a0a778001166627e01ef800681f32690097800f001e00302b3404f00160ea449d07b328472e0a16c25e8093e003c00780050bfe003c00288f5174d227c004c8af0006183cd9a258f000402bc00002ff00001dec5ff800f00136320bd7496f001e003c003003015256728047800f00100144555412f001e0008597800b02de003c006042f000f21c0269870f00104c3c007800c017e0038507802f00122d868c7800f001e00284f15b5f001e002885b84ae09d61ba83a245ff001e0018bab1170139e001ab55880f001e0010357800f034c25fc002014b0a9e0038560166f001e002c137caba8fc31f644ae94bf0010227c00497c494a065ee516c9ef001e003c007800b183e002855f800f001c217c007827e805e003c000281f001e003c001061f001e4c7c007800492bc057c52e0a7f001126dc4cd85c3833803ccc7b873714642444b2f800f001e003c0058a2f00044b1ec1f800b0c822f0e42f058a582c0b645f7800084e4243850f8000a5a4066c4428adb0ff8043c007ac2f000e525e9cf09af001e003234780040af81f7c007800f000490222cf4a4e23f65adc57b8286822a20fc003ca7307722a3c00288a90a1648d0239c9378c3e001c2ad892784d50f0806486cf001e53442624a988dd21a6c437800fa75e003c007800703de0abc004800836de18bc007800f000e1ebc007800f001e25bc007800f001e0028463951f001c06fc00285ef001e0034071488186f35a64ba5817a939e00342928b9f00070f4aaf8031807fe003c004caee0e26507c0050c0f00042efc007800f000c0240245830f00072390a27800f001e003c007800f001e00150404c30800c324004938214430005634708410800324006958900104a0830401002400442b00800871112010811cb00079204114b000080000006044085)
def genData7 (j : Nat) : Nat := if 21 ≤ j then 0 else (if j<10 then (if j<5 then (if j<2 then (if j<1 then (0x43744d10aaac9c62ba86354f96d5173c86a9d2b422e790d53a56745cf21aa74acc8b9e4354e9589173c86a9d2b0a2e790d53a54845cf21aa74a900b9e4354e951d173c86a9d2a322e790d53a54245cf21aa74a828b9e4354d96d5173c86a9b2b422e790d53656745cf21aa6cacc8b9e4354d9589173c86a9b2b0a2e790d53654845cf21aa6ca900b9e4354d951d173c86a9b2a322e790d53654374cb10aa6ca86e9922154d9509173c86a9b2a0a2e790d5364e7255021a674b6a8b9e434ce9621173c8699d2c3a2e790d33a58245cf21a674b028b9e434cd96d5173c8699b2c422e790d33658745cf21a66cb048b9e434cd9605173c868eb2daa4e21051d65b545c420a36cb6a9b9a4346d96d5272c428db2daa4e40851b65b545cd21a36cb6a8b962146d96d51720428bb2daa4e60851765b545cc10a1ecb50b3a06343d96a167408287b2d42ce80850f65a855d051a1ecb50aba06343d96a157408287b2d42ae8084f864083455219f0c81068a2433e190206534867c32040c8690cf86408154d219f0c8102a1a433d193201124427a32041a2a98cf464083451319e3cc26e09a433c79844c13c8678f308982690cf1a4e87c55219e349d0f8a2433c693a1d1548678d2743a2890cf1a4e82c55219e349d058a2433c593e1d12c4278b25c3a6218cec65080449109d2ca1068aa433a5942065348674b2840aa690ce92614150d219caca1068aa6337195201124426cf28c282690cd96635404d219b2cc2a809a433659520d144866cb2a40c8690cd96548150d219b24c2a2a9a433559520d144c65cb2c41a2890cb96588190d21972cb102a1a432d59620d144c655f30b20c990cabe616419121936cb50ba1e4326d96a17434864db2d42ce990c9b65a859d121936cb50b1264326d96a16244864db2d42c2990c9b65a85851218f3cc26e09a431e598c57734863cb318a6e690c79645878c8108ebcc26e09a431d7984c7750c63af3098ee818c75a603744f108eacc66f188631cf985cc73c8639f30b98e690c73a60645cf218e6cc4e7908411cd989ce1204239b30b9c2408473660645cf218e6cbd06326431cd97a0c25c8639b2f4184990c7364e87c55218e6c9d0f8a2431cd93a1c64c8639b27416eb8847364e82dd4218e6c9d05ba0431cd93a0a710420ff2ec36a81041fe5d86d501083ecc4edaa04107d989db540420fb30bb6a81041f66176d501083ecb70faa04107d96e1f540420fb2dc22ea18c1f65b845d42083ecb708ba82107d96a1674c860fb2d42ce99041f65a859d31083ecb50b3a46307d96a16748860fb2d42ce91041f65a859d21083ecb50b3a26307d96a16744860fb2d42ce88841f65a859d03183ecb50b3a04307d96a16740820fb2d42ce8086704dd8004d21cc29bb0809a43945376141348689b2daa2e790c71e613704d21) else (0x690e714dc8190d21ce29b902a9a439c5372054348738a2ec1e42106710dd814cb10ce21bb02992219a6876101348734c6ec202690e69606748c810cd2c0ae9190219a5376101348732a6ec202710e654dd8404d21cca98b09ba86398f84a1173c8731d08b98e190e639d183c8420cc73a3070902198d845cc70c8731ae8c1e42106635d18384810cc69bd0829e4398d37a1013c8731a6ec20a790e634dd8404f21cb343b0a09a4396637614134872cb033ac6408659605758c810cb29bb0a09a4395537614138872aa6ec282690e554c7845d431caa98b0bba06394f85a1573c8729ea8c1ce588653a15731c321ca73ab079084194e7560e1204329b0ab98e190e535d583c8420ca6bab070902194d5460e72c4329a6f42e8790e534de8510f21ca69bd0a09e4394d3761743c8729a6ec288790e534dd8504f21c6a98b0dba0638cd37a1843c8719a6ec308790e2b5918719321c56b230e3224386e7261b5408707e8ec36a81060fd1d86d5010c1ea3b0daa04183d4761b54042f832741621085f064c8044910bd0ca100892217a19011d14486f0b2623a2890dd86548044910bb0c80ae8aa4374693dc754486e8d27b8aa890dd164c5745521b93ca302aa2437279050554486e4b2a23a2890dc96537155121b92ca502aa2437259490554486e4b282ba2a90da96584745121b32cb6a909a4366596d5112c42ccb2daa2248859965b5404d21af1cba21090215e1928c5700c6ba72e98ce018d74e49315c031ae54810ab9e435ca9021173c86b95203aae790d72a40745cf21ae5480c8b9e435ca9009573c86b9520122e790d72a40155cf21ae548028b9e435c99021573c86b9320422e790d72640755cf21ae4c80e8b9e435c99019173c86b932012ae790d72640245cf21ae4c802ab9e435c99005173c86b912e9826488571e613704d21ae3cbb04988635c7974c6720c6b8f2e98ae418d71a4f8744b10ae349f0e892215c693c9d12c42b8d278aee690d71a4f14dcd21ae348c6e918435c69119173c86b8d2212ae790d71a44245cf21ae2cc46f09a435c597cc6728c6b8b2f98ae518d7165e824c431ae2c9d0f8aa435c593a1f14486b8b27412e22957164e825c420ae2c9c6e09a435c591e0d73c86b8b23b9ce790d71644855cf21ae2c8908b9e435c59120173c86b8b223aae790d71644745cf21ae2c88c8b9e435a5941cd12442b4b2518ae818d65e5d319d031acbcba62ba063597924c5740c6b2b281ba27885656503744d10acac9c62ba06358e9421573c86b1d28402e790d63a50755cf21ac74a04ab9e4358e9405573c86b1b2842ae790d63650805cf21ac6ca0eab9e4358d940dd32c42b1b281ba6488563650255cf21ac6ca02ab9e43565951cd12442acb2518aea18d55e5d319d431aabcba62ba863557924c5750c6aab2a1ba278855565)) else (if j<3 then (0x4220ba424087644c6745c031ec898ae938063d91315d1700c7b0e290a2e790f61a49315d031ec2c9262ba063d8537a1013487b0a6ec202690f614dd4150d21ec298ae939063d85315d1720c7ac220bac24087544c6755c031ea898aeb38063d51315d5700c7a8e2b0aae790f51a49315d431ea31bea909a43d463755213487a8b2498aea18f514df5404d21ea29bd0a09a43d453761413487a8a6eaa02690f514dd5154d21ea298aeb39063d45315d5720c7a4a8eaa2258874951d5444910e92a0aa9b9a43d254155172c43a2a6342ae818f454c6755d031e8a98b0aba063d15315d6740c7a2a62baae818f434dd4550d21e4a98cecba063c95315d9740c791ec9322e790f23590645cf21e274b6a8b9e43c4d96d5173c877866ec002690ef0cc98004d21de18830709421bc283600134877830298264886f04dd8004d21de09930009a43bc11360013c8778226c002690ef04418384810dd14230009a43ba184a001348774308c002690ee1d05839ca41dc39bb0809a43b87326101348770d06c202690ee14dd8404d21dc29930809a43b851361013c8770a26c202690ed8d518004d21db142b0009a43b6185a00134876c30ac002690ed85518004d21da3a8b07394a3b47376141348768e64c282690ed1a0d8504d21da29bb0a09a43b45326141348768a26c282790ed144d8504d21d93c0a8aa1a43b26956101348764d0ac202690ec96558404d21d92c2d0809a43b25856101348764b02a2e8690ec95235404d21d92a42a909a43b25485501348764a82c2e8690ec95058599121d54b230032643aa9646006448754d0cc202690ea96198404d21d52b230232643aa5646046448751ac8c18c990ea35918319121d398830daa421a6b2061b548834cee2c36a890e99c8586d5221d3348b0daa243a668161b544874cca2c36a890e9990586d5121d32c8b0daa243a6586d50134874cb0caa02690e9960586d5121d32b462daa243a656845b544874caa2c36a890e9950586d5121cf143b0009a439e237600134873c30f416210867861d1084810cf09bb0009a439d137600138873a26ec002690e744c580dd431ce898b01ba0639d0874c50344339701402e790e72600805cf21ce49bd0029e439c937a0043c873926f4002790e724dd8014f21ce49bb0021e439c93760013c8738f309b82690e71e1e824c431ce3c3c62996219c787609310c738f07c0ae690e71de33704d21ce39c46e09a439c7376063204338e2ec1e4210671a4b874c431ce343e6329a439c687cc64348738d074382690e71a05839cb10ce340b07394a39c68160e7290738c7139a25886716623784d21ce2c970e988639c587a0f2188738a6f408a790e714de8110f21ce29bb0a09a439c5376101348738a6ec0c64086714dd8114f21ce29bb0221e439c5376001348738a6e40ca) else (if j<4 then (0x527048765a8ac068690ebc5a116c1110d72b422caa243ab9646006444356ac8c08c8886ab5918219110d56b230032243a9d6460c644434f320c36a88869d64586d5110d3ab422daa221a7568459544434ea82c36a88869b65186d5121d36c830daa243a3e689195444347ad0232a88867961d21d0910cf2c3a24a0c419e5815d2324433cb02ba264886795d38344910cf2ba30589a219cd9760e1244339b28c1ce588673641839ca41ce6c2300b9e439cd8161173c8739b02c02e790e735d18384910c9ec3a8ba1a2193d875174244327b0ea2a870864f61d4550910c9ec3a8aa0c4193d85602740c727b0ac02e818e4f52154dcd10c9ea42a9b922193d476174344317ac8c38c88861f65d86d5110bf1cb208892217e39541112442fc72682224885f8a426444910bf1482c8892217e29019112442fc32d82224885f86530544910bf0ca606892217e19290504442fc321a1a24885f86428444910bf0c84e8892217e19099112442fc3212a224885f86420444910bf0c82c8892217e19055112442fc32032224885f264d044c910be3c9a28992217c69319112442f8b2918a64885f164c6444910be2c8662a1a437b39350504442f6724a0a08885ec6530545110bd8ca482822217679655112442ecd2b32224885d9a556444910bb34a8c88922176596d5112442ecb2caa224885d96574344910bb2cad0889221765959d112442ecb2b32224885d96565444910bb2cac28892217659581112442ecb2a8b2a890dd96546444910bb2c962caa22176592a0554442ecb2528aa8885d964a4155110bb2c8502aa2437659094554486ecb2120aa890dce6530655110b9cca500aa22173990d0554442e7321232a8885ce6404655110b9bca22caa2217379350554442e6f24a0aa8885cd6531655110b9aca502aa2217359490554442e6b23a02a8885cd6464655110b9ac888caa22172d9211954442e3b26232a888579e597444910af3caae8892215e69799112442bcd2eb222488579a5c6444910af2cbe86892215e59799112442bcb2f2a2248857965d6444910af2cba08892215e59719112442bcb2dba224885796537544910ae7c9ae8992215cd9845173c86b9b291ba648857364d744ca10ab7cab0e9922156f9560173486a7b2f232a88854f65c4655110a9eca6ecaa22153d94a1d544427cd3032224884f966116551219f2cc0c8892213e592a06644427cb2540ac8884f964a81191109f2c8d04322213e591a02644867cb23402c890cf964680191219f2c870c8a2433e590e15144867cb21c0a8690cf964281991219f2c8502b22433e590a046448667d31232a8884afe6164191108bfcab0e99221f214055112443e0e62a2a8690f70a49315c031ee0c9262b8063dc137a0013487b826ec002690f704c6725c031ee098ae4b8063dc1105ce12043b) else (0x21f314160154443e6282aa606887cc5055055110f94a02a919221f294055132443e4e90aa224887c9d1d5444910f93a0aa889221f274055112443e4d20a0aa890fc99195444910f92c8282aa243f254855112443e4a8eaa42690fc951d5444910f92a2e8689221f254550d12443e4a82aa4e090fc9505548c910f92a0aa909221f254155173487e4a82aa2e090fc9505544c910f92a0aa889421f254155112443e4a80aa224887c948545d0910f9290a8aa1221f251251541883e4a24a2a82907c91195444910f8c9828aa1a21f153151543443e1a86aa265087c350d544c910f869ba8aa1a43ea76499112443d4ac832224887995951655121f1bb222caa221de37641112443bc2ed82224887785d90444910ef0ba60689221dd131611700c7b946e82264887724c1744c910ee31ba2899221dc6315d132443b8b289b82690f716413704d21ee28c228b9e43db14141373443b6282826e48876c505045c910ed493a80a1221da547d0d12443b4a8f322248876951e5444910ed2a3ac889221da54755112443b4a8ea1a248876951d1250620ed2a0ae889421d99474c143443b326ea02868876551d3150d10eca9ba82a1a43d953750543443b2a62c02e818f63521145cf21ec6a1ae899421d8d435d132443aceecaa22488759a5d5444910eb32baa889221d664755112443acb2eaa2248875955d5444910eb2a3ea889221d654755112443aca2eaa243107538dd544c910ea69baa899421d3541dd954443a6a82aa6e68874d50554dc910e9aa0aa8b9221d351751541883a5a90aa2e690f4b51d548c910e96a3aa8b9a43d2d4755170487a5a8eaa2650874b51d544c910e96a3aa890c41d2d4755112843a5a4ea2a84887474dd4550e10e8e9ba8aa1a21be194600134877c323400c890ef86458019121df0c0a0919221be181411324437c242c0684886f84138344910df08230589a21bd1814c1434437a30298264886f44c58050d10de4c830709221bc90460e1244378b22c1c24886f1605344c910de28a30709221bb1815034344376302a0684886ec6054050d10dd8c0a80a1221bb148453034437629082626886ec52104c4910dd8a0f0682221bb1416034344376282c04c8886ec5058095110dd2c830809a43ba5484527048774a82c068690ee95058099121dd2a0b012a243b7181601544436e302a82a8886d9605548c910db2c0aa899221b6554e0d124436caa8c1626886d95518084d21db2aa30009a43b6551619544876ca42c2e84886d35518384910d9cc028ba1a21b39805174244367290aa606886ce50185d0d10d9ca030ba1221b35815174344366b02a2e84886cd6054550d10d9ac0a8aa1221b35485531344366a90aa624886cd5078655110d9aa0b0ba1a21b35416166444366a82c2c08886cb61d4550d21d96c128aa0a41b2d485)))) else (if j<7 then (if j<6 then (0xc3a6899221dcd3750d70487b9a4e9a26488773451805cf21edca02e6a1221db94050d72443b6a8ea1a248876d505435c910ecfc9a8ea1a21d9d435d132443adf2ac3a648875be55805cd21eb6c3aa899221d6d5460173487adaa8b9ae090f5b49d544c910e9f43c8caa221d3d8791954443a7ae8bb2a88874f51d544c910e9ea2ae6a1221d3d4550d7244397aeca3ac8886fce458050d10df8c0a0ab2221bf181411324437cb28c0a64886f96118344910df2c122898a41be581611324437cb0292264886f95d18084d21df290b0899221bd930611324437ab029a264886f36518384910ddca420899221b7990619544436f300c32a8886de5418655110dbac8b0caa221b7581619544436eb02aa264886dd5458655110db6c12a898a41b3d485513244367a90aa262906cf51f8655110d9ea3b0b32221af5684595444357ac8c38c88869f65186d5110d3eb42ecaa2219f987411324433ef30ba6268867de458750d10cfac3a28992219f5815d1324433df24c3a848867b61d844c910cf6c3a48992219ed84601734873da4ec22648865fe55874c910cbf4bb0caa22197e87619544432fcaec32a88865f65d8655110cbecab09baa2197d87619544432fb0eaa2648865f55d8655110bf9c8b06822217e7965d112442fcf22a1ae090df96614344910bf2cc228992217e59799112442fcb2eb2224885f965c6444910bf2cb2a8892217e59484d70486fcb248a264885f664d044c910bdbca2ec8a2217759845954442eeb2a8b2a8885cfe517655110b9ecbc8caa22173d9711954442bef22c1ae88857be61744c910af7ca30e992215ef9460173486bdf24ba2648857be41845cd21af6cc2e8992215ed9750d70486bdb24ba26488577e4d744c910adeca6eab222157f9661d54442afd2ec32a88855f6637655110abecb50eaa22157d9695d544427eb308b2a8884fd661144c9109f7c830ea1a433ed98491314823ff30ba2648847fe5984dd5108ffca30e992211ff9361d424423ff24c3a868847fe418750d218fecc6eab22211fd985d1324423fb27c12e88847f64b835d110fe118a0899221fc1814c132443f82608a264887f0485304c910fd1a420889221fa34141112443f429082224887e8505048c910fd0a0a0909221fa14141132443f428282224887e85034344910fd0a04c889221fa14095112443f4280b2224887e85015444910fd0a028689221fa12150342443f4242a0284887e45053050d10fc898a80a1a21f894341132443f0a868a264887e14dd4150d21fc299282a1a43f630655112443ec520aa224887d89415444910fb1202a889221f619055112443ec2a981a24887d85415444910fb0a06a889221f614055112443ea262aa206887d24c1544c910fa318aa899221f3141c1954443e6283402a8887cc5065055110f98a0c80aa2) else (0xc52c3293814848a368516c289214370a0e6502b27ec13e409e644ed4273b138609b8a4d72268a1330498dc4c1b25e412dd4962e4acf2543928fc93ac498e249d923cc90fe480023aa91bdc8c9845d822bd11470897c4460220110ebc861e429020f2905f081a240521fff8fe847e9c3ef01f4e8f9287bee3da41e8d0f29878a63c001dd68ed6875b63a881d1a8e788731e39051c3d8dff06efa36f31b3a0d77c6aaa34cb1a208ce846618327718fc0c5b861c8305a17f88be205e282ea017160b6e05a9e2ce6163e8afcc57562b6315778a9ec540e2993148f8a2ac50c6281b13d909d244daa266112eb895b84a0a247b11f308d4445d022741100085d8421a20a4101807ef03ea61eea0f30077843aae1cc20e1c06e8c36321a840ce706510318a18460be905d202e0016b80b38058a02bc015980a8c852ec288e13de09c004bac2530124508fe846d4222a10b708378409c1f7c0f340755038801b2c0d0c064102fe016dc0ae4052d02740127608b1041381e480dfa067302f4815d40a1804ae020700db805b2024400e80057001d0007400007f86610444910ff0c9a0889221fe18141132443fc2ec82224887f851d0444910ff090a0899221fe10559112443fc208c1a24887f464d0444d10fe898a06a1221fd13045132443f932682264887f24c1844c910fe49824899221fc73150d70487f8c62c2264887f1605344c910fe29c28689221fc5214d132443f630ea0a08887ec5058341110fd8a0a0ab2221fb14141132443f6280a1a24887ec5011350910fd4a420899221fa94241132443f4a8f32224887e951d6444910fd2a0a86b8243f994341132443f2a868a264887e550d144c520fc69a246a0a41f718045954443ee2a282ac8887dc5411655110fb2cbaa889221f659655112443ecb02aa264887d95d95444910fb2ab2a889221f655484d70487ecaa8c1a24887d951d5444910fb290aa899221f593055132443e7301232a8887ce51d8055110f9ca2a06a1221f394055132443e6b20a0aa8887cd61d4155110f9ac0c8caa221f354760554443e6a8e8b2a8887cd5154344910f9aa2a26a1221f354161954443e6a82bb2a8887cd505544c910f9aa0aa898a41f2d4855132443e5a8aa1ae090fcb5152350520f96a12a899221f2d4255131483e3a86aa264887ad59d4159110f3ab422caa221e756545954443c7ec8bb2a88877a61d044c910ef493a0899221de7965d112443bcf2aba22488779e4d7444910ef3c92e889221de77559112443bcb30ba224887796597444910ef2caae889221de5935d112443bcb0e8a26488779605744c910ef2bb2e889221de57559112443bcae909ae090f795d18344910ef293a2899221de5215d132443bca28b9ae090f764c1744c910eebc9ae889a21dcf935d132443b9c6ec2264887736413750d21ee6)) else (if j<8 then (0x4499a2427119f888ac422e20450fa3879d43aee1c630dd386afc340619470c5085f942e52166d0ad88542c289e13a9098c84974234210e5081483d5c1d360db3065a8303c15f609fd047f8205c0e32063102c58133c07ce031501378061c0111ff8aff677f7f3fa55fc16fd977e9cbf399f926fc097dcabecddf5c8fa9c7d1f3e781f304f9247c68be1cdeffef7a17ba73dbeded66f6607afbbd691eaa2f5097a60bd1e5e836f3c879babcc89e588f27c7914bc785e31cf13b78743c255e06eefce77bdbbccdddaaee98771d3b7c9db3eed417671bb1e9d80ceba8759fbab85d482e9c274b23a445d192e86073f639e0dce4ae6bc7329b977dcad6e4f77241b9011c70ae3067159b8955c3eee1af7098383cdc156e063700837ec9be92deeb6f51b7891bb60dd3c6e74b722db886dc066ddf36d81b5eeda8e6d2336749b2d2d92c6c77b6271b07cd8016bd1b5df1ae7ed6e16b41b58c1abd0d5956aa135391a90cd42869dfb4d85a606d2a56923b47a5a316d1386867b41999ffacf7e678533bb99cdecdf066c3b34219980cc78661832fa196e8cb00655c329c19450c9d564b6323b5914ac85d63e9b1e2d8e86c6cf6343b18fd8beec5af62a3312c58838c39d619fb0bdd855ec25160de305d18258c0765ff62fd897d58be225eed2f51579fabcb55e1b2efb9774cbb485d752e9d97404b9995c92ae2f170e8b7f55bbb2dc096d74b6725b04ad7056af2b5315a6f2d1d56802b3b9599d2cb1964fcb23658d62c5916238b0d4581fabfdd5f1caf1a57692b94d5bbead9756a7ab341588cabfe55b4aac8555b2aa4454d7aa4c15136a80653be29c4d4d12a64152fca961549f6a492520428df945e8a25450e528501416ca02c4fbb27bb13cc49dcd4ea72731137f09b794d8da6b4d34d499f64cc12640d3176983c4bfa25eb12e8696e54b43a58792b6a956d4a7ca5215287a93d449b5a4c612548925c48f9a4629221690a2481ca3f151ea28f09474aa38dd1bb28d6546892327918548bb645a122b3914b489e644b9223f91140883743e721d950df8869e432b218390b8c855d4274a11d507ec83ae4197a0b9d0528823640ec205bd022280b340251ff58ff1c7f1a3f691fa28fc427dad3e9c9f2e8f8e47bf33db49ec84f5b27a5a3cfe1e678f26a78d73c3c9e040ef0c76f13b3e9d8d4eb40752c3a721d270e85073b439a01cad8e458719738811c1e0dfdc6f8537889ba74dcaa6e0d36cc9b544d9626bfb35d99ad28d5966a8334ec1a4b4d0d8682433ee19da0cd90663e32da19500c9f064b0322398f78c6ea63173157188e8c3b86173308a982dcc0c860112fdf17dacbe1a5eba2f3397850bb825d582e8817218b87c5bf62dbb96c0cb5085a102cce16550b1aa58612bf695db8ae4c56de2b3515888abb455872a94952d4a8da541a29e394dd0a62) else (if j<9 then (0x2b04606c0980b001808a0a41392504247c8ec1b82b04950560941182123e4760dc0d814982b04a0840f91d82b03602200d41482704247c8ec1782704607c0d817016013a0ac1282304247c8ec1782b04e05c0980f016013a0b41382303e4760bc1582302e04c0780b001b0560941081f23b06609c1181702602c03800d8870ea18c2804b06a0cc1001b008a8870ea18c2804b06a0cc1001b008a8870ea18c2804b06a0cc1001b008a0961242294304a0908d416825440a4868e918a2804a8690ca1001a808ab64cdb19ed8816c19b5fedaf5ad7756b88b5b0dad16d6696b0db5735ab56d5896a9db535da8e6d42569ebb4dcda6ced3036965b4afda53ad2656916b477da34ed18568b1b44ada1e6d0d1684cb412d9fcecf99679ab3b9d9d06ce4b66ddb35b59a12ccbb664cb3185987ecc0765dcb2dad9666cafb6556b297d947ac9ef64c5b249d920ac8b76434b206d8f9ac79563aeb1c3d8daec689631db180d8bc2c59362adb13dd89d6c49d6227b10b587eac3a761b7b0c8585fec2c76147b08ad8412c1bb60b6b04d581cec083601aafe957e82bf1f5f7eafabd7d46be975f2faf94d7c36bde35ed5af51d79f2bc7f5e23af03d7782bb735d9daec0d7596ba935d2dae88d742eb9df5cbdae45d71eab8a75c42ae0dd6ffeb7dd5bddadd5d6e96b6e75b57ad9dd6c52b5f15adcad65d6abeb5275a82ad33568feb45d5a07ace55668eb3255976aca7d64fab24558f0ac6fd633ab17b58acac4dd6256b0f3585dac20d603eafe757d7abddd5eaaaf075772aba5d5cbeae3d570dab7e55b56ad8956a8ab46559eeacbf5643ab0e557d6ab9d55bdaadbd5642aabd554daa935542aa9f354e8aa6bd52eea95554a4aa49d520aa8cd5455aa22550a2a82f5411aa0054fbea7bd53d8a9e954f06a74b5394a9c754d46a5a5527fa910d473aa2e15112a85a5412e9fdb4f84a798d3ba69d434e64a6fdd36a29a954ceca647530c297a54b69a56fd29ae941b49afa4a8d23ce91574842a3f251e468e5146bfa32b517e28b61455da285512b2889d4406a1d450d5685ef428ea11dd06f282914100a0465000a7f073f1a9f5e4f8f67b513d3f9e70cf1e277dd3b7a9d834ea4a73fb39899c8ace286707137c49bb34dc7a6d9736629af74d5be6a2334b39a14ccf8667493351998a4cada6485321098d3cc5aa625b30da98494c12a5fd92f83978d4baf25ce92e2c96f24b6725a512cca96364b00e574b2b47956f4a92653d7297794924a34650d1282093f1c9e6e4e9126ea933b498364b33251a9263c914e481723b891b2c8c1e457f225690fc4863e426320bd902a47f823ed91f0e8f63479ce3bff1da18ea1c736a390f1c348df0c6e0e36351a908d13c67aa332f194f8c6846222303f17b68bac45b922d0d16338aeac560a2a3314bb8a2ec4fa6271713228962) else (0x405009510a1c8310520460360320548a00d21602804908241981a2300488780a21001001120e80d01912804c0840d91121e03405804603a0340644a0130208354428740c81501201341d2310500644a0130208354428740c815011a0d81099f0200340500931061c916a27c8c81001a2204390620a408a06c0848c81001a0280490620a408a06c0640a91001a02804a8850e41882902301b02123e0400690b01402484120d81099f0200340500931061c916a27c8c81001a2204390620a408a06c0848c81001a0280490620a408a06c0848f81001a42c05009210483a0502980a8940240440808f241d0b91700a0538a602a2500981102023cc82b04a08c1091f23b06e0cc1782b04961201141592904e08c1091f23b06e0ac1264158250460848f91d8370660bc0d81702603342301e82b25209c1182123e4760dc0d814c82b04a08c1091f23b06e0cc1781b02e04c06684603d0564a41382304247c8ec1b81b02990560941182123e4760dc1582703605c05804d08606a0ac948270460848f91d83705609c0d81701601405aa3113e8644a21001a22043805404804c0680748c8132200254380600a40880960d00e91902644004a8700c014811012c1981ca3004a87c0800a01080d00281a23103a86409a1001a02403005404804c0620640800900a00860620640800900a00860620640800900a00860620640800900a008606406c0880b00a01060680740980d00c01462624a111816024440c798e41a83105960ca0d51802343c05c02a0044318334620850f01822e01401a0054318334620850f01900a00d00249892834c0580911031e63888630a09081602504247c8e21a4308590a212683283325c0880b00a010706406e0848e016014020f0c60cc1001b00a008d0c60cc1001b00a008d0c61411b02c04a0848f91c4348610b20c414821d0c60ce1882003486402802443183304005c02802343183304005c0280234318338620860f01900a00e00250b21342283d85b0a610c1582303604c00c42a8490820f618c2584305608c0980b00320b41382303e85d0aa1141682503a05400c82b04a0840fa1942684505a0940a80d00320b41382303e85d0aa1141682503a05400c82b04a0840fa1942684505a0940a80d00320b41382303e85d0aa1141682503a05400c82b04a0840fa1942684505a0940a80d00300d41482704305e09c1181f03605c05804c82d04e08c0fc1782b04605c0980f01600320ac1282103f06609c1181702602c03800c82b04a08c1091f23b06e0cc1781b02e04c066c1682704607c8ec1b83305e06c0b81301990560941081f23b06e0ac1381b02e02c02601a82904e0848f91d83705609c0d81701601360ac1282304247c8ec1b82b04e06c0b80b009b05a09c1181f23b0660ac1181b02602c00641582504207c8ec198))))) else (if j<15 then (if j<12 then (if j<11 then (0x1222063cc740da05404a06e08d8c91031c0340600b201991a330048c780b204600806406d8c91031c02c0280420989286320580911031e638806406d8c91031c02c0280420989192206380690220238400784e8dc237466cc4128242344660b412a20713a2506980b01222063cc740d81902cb2744a0d3016024440c798e81b03205c0680b012019e4ea9892834c0580911031e63892744a0d3016024440c798e81b03205c0680b012019e4e8941a602c0488818f31d036815012c1b8232206380680c01638332346600918f016408c0100c80d91031c02c028041c9892834c0580911031e63882624648800c116408808e0d88d015128030459021c1901b220638058050083931232440c700d20440478754c61441902c04a0810d21842e81501309d1280464688c99832f05a09510281b8232206380680c0163832036440c700b00a010706406c8818e016014020e4c48c91031c034811011ca193a25008c8d11933065e0b412a205837046440c700d01802c706406c8818e016014020e0c80d91031c02c028041c98919220638069022023c1682704607e0bc1582302e04c0780b001905a09c1181f82f05608c0b81301e02c00604603d0564a413a2183705609c0d814b82b04a0850fc1982b04e05c0980b00970560941081f83304e08c0b81301601c00604804a08a0b41592904e8860dc15824b08606a0ac1382143f06e0ac1381b02e02c026c1582504207e0cc1382302e04c0580700190560941081f83304e08c0b81301601c00641582504207e0cc1382302e04c05807001806a0a41382123e4760bc1382303e06c0b80b009d05a09c1181f23b05e0ac1181702603c05800d82b04a0840f91d83304e08c0b81301601c00681882b04e0860dc1582703605c05804b03505209c10c1782704607c0d81701601320b41382303f05e0ac1181702603c05800c82b04a0840fc1982704605c0980b00e00301b01902a6500680a012620c3920d81099f0200340500931061c916a0644a11001a2204390620a408a16a27c8c81001a2204390620a408a06c0640a91001a0280490620a408a06c0848c81001a0280490620a408a0660688c01221e0288400400448360320548a00d21602804908241b02123e0400690b01402484120d11881d43204d0800d10e01802a02402603103204004805004303103204004805004303403706409c1001201802c02802503403b06408c1001201802c0280250340370640991101a82403005208503403a46c08c1001a82403005208503403706409c1001201802c02802503403b06408c1001201802c02802543183304006402802343183304006c0280230330344600910f01442002002241b01902a6500680a012620c3922d40c8942200344408720c41481140d80c8152200340500920c41481140d81091902003) else (0xa92904e0860dd11a1f03605c05804c0620648c01021e02484004004400a0620640840700a00860620640800900a00860680760c81382002403005804483723265c0b21201a03005b02241b823634440c700d01802d81120c88c99702202c028046044032036c688818e0160140230224989286340580911031e63906302281911932e04405805008c08806406d8d11031c02c02804604493123265c8800d41840880904c48c91031c03506102202403723265c0b00d01802c706e08c8818e01a030058e0c88c99702202c028041c1901b2206380580500839312506980b01222063cc7100c88c99702202c028041c1901b22063805805008393123265c8800d20440472624648818e01a408808e0d88d31902ac400608b204c0494628650800d404804606c8c410a1902a8400680a01201501201301881902002402802181881902002402802181981c83204a0800961001402402802583303906809091014c2002804804503303906409410012c2002804805004b0680748c8132200254380600a408a0680748c8132200254380600a408a2624648800b20440462624a18c816024440c798e41ac0980960c88c997022c4005805008c0980940c80db1922063805805008c0980942d41a09f03a2500980d11021c030052c1881902002402802181881902002402802181a01d43204d0800900c015012012a18c19820036014011a18c19820036014011819419c2e04405805008383283586008e0f01700b00100d00ee190278400680600b80b00940c80d811016014020c0c80d81101321c028041c1b91932e0580680c0163837046440c700d01802c7066468cc01231e02c81180201911932e044058050083832036440c700b00a01072624a0d3016024440c798e201b01a02a6508418700c00880620640840700a00860620640800900a00860620640800900a00860680760c8138200240300580448310320400480500430360340544a00900c00870620640800900a008606e464cb8166200340600b201991a330048c780b2046008064464cb81162002c02804201911932e0458800b00a0108262464cb91001a408808e0dc8c99702c0340600b1c1991a330048c780b2046008064464cb811016014020e4c48c91001822c811011c1b11a02a2500608b204383223265c0880b00a0107262464cb91001a408808e0d80d015328420c3806004403103204203805004303103204004805004303103204004805004303403b06409c1001201802c02241881902002402802181b01a02a25004806004383103204004805004313a25008c8d11933065e0b412a20513a046c640b01222063cc740d81902cb27406d8c816024440c798e81b03205c0680b012019e4e89431902c0488818f31c413a036c640b01222063cc740d81902e0340580900cf2744640b)) else (if j<13 then (0x6902181881902021c02802181a01d83204e0808700c01601120cc0e51802543e0400500840680140cc0e51802543e0400500840680142d61889f8322520800d11021c02c022c1881902002402802181a43103b06409c1001a024030058045831032040048050043037046440c700d01802c70648694c01151e02d01280201921a6300458780b404c0084628658c21061e031012016004832434a6008a8f01680940100c90d318022c3c05a026004231432c610830f01880900b00241b41992e0568800b014024440872a18c1982002e01401181b41992e0544a00b014024440872a18c1982002e01401181881902021c02802181a01d83204e0808700c01601120cc0e51802543e0400500840680140cc0e51802543e0400500840680142d61889f8322520800d11021c02c022c1881902002402802181a43103b06409c1001a02403005804583a0340640a8130208350520940c81501180c40c810012014010c464cb81601a030058c8e8122196300490830f81b033016012c1921a5300454780b404a0080648698c01161e02d013002118a196308418780c40480580120c90d298022a3c05a025004032434c6008b0f01680980108c50cb18420c3c06202402c0094758c5143274320490830f81b03301601321d021a320580941091f23906a0c416829049a0d810d198212380580a01222043950c60cc1001700a008d0ea144a602c04a0848f91c8350620b414824d06c0844fc1091c02c0500911021ca8630660800b80500460620640800900a008606c0844fc1091c02c0500911021ca06c0844fc1091c02c0500911021ca0740a0530151280480881011e238a0742e45c02814e2980a8940260440808f310aa1242284185b0a612c1582303604c04c42c84d08a0f51cc2d8530860ac1181b026006a1542484107a8e618c2584305608c0980b00350b21342283d85b0a610c1582303604c00c42a8490820f618c2584305608c0980b003218c19c310430780c80500700120d00d11802643c0510800a00880140d00d11802643c0510800a00880140d00e81001a018028c0d00e81001a018028c0d00d11802643c0510800a00880140d00c81301a018028c0ec0dc1902a04c090118204348510920c414821c0ec9902985006c0a8130240460810d21442483105208803403204c0680600a302814c0840e81a03205409810241d0b905029c0a81302023c85106204583403a0400680600a303b0520a00b0130240440810d21842c8310520840cf0744c4140a714c0540981021a4288490620a408809e0e85c93105029c530150260404710d2144248310520440510680640980d00c01460680740800d00c014618e0945001e92904e0860dd11a1ca08606a0ac1382504287e0dc1582703605c05804e2840880f01a82b04e09410a1f82b03602302181) else (if j<14 then (0x81010e014010c0e8140a602a2500901102023c47140e85c8b805029c5301512804c0808f11c603a0502980a8940240440808f241d0b91700a0538a602a2500981102023cc42a8490820f618c2584305608c0980b00310b21342283d85b0a610c1582303604c00c0888590aa134248450830d618c2d83305608c0ce42a84908a10616c2984b05608c0d81301302181a42a84d0830d614c2583305604c04c0860690aa13420c358530960cc1581301302181a42a84d0830d614c2583305604c04c0860690aa944268450828f51cc358530960cc15813014024046086308608250440780d215426840c0740680c89402604106a8850e81902a02301d2310500644a0130208354428740c815011a10c1402103a0680c89812e85509a102c2181a82b04e0850da1542683505a05404c0863086083f07a0e85c9362684c41282203c0680cc1582704120860a01081d0340644c09742a84d081610d0aa944268450828f51c403103204043805004303403b06409c1010e01802c022418819430041078094100100120028188192300408780921001001100285ac3113f0644a41001a2204380580458310320400480500430348620760c8138200340480600b008b0620640800900a00860620640800900a008606c0688c8152200240310500448332346600918f016408c0100cc8d19802463c06102300403683325c0a91201602804d02241b021a350424700b01402681130c60cc1001700a008c0da0cc9702a2500580a01222043940d81089f8212380580a01222043950c60cc1001700a008c8e9188254348650800d40480490680750c8134200240300540449312324400608b204404706c0850c8154200340500900a808a0680740980b00c01460680750c81342021c03005404483403a86409a1010e01802a02241981c63004987a0850e014021016005832434c6008b0f01680940b00241a01d83204e0800900c01601122d40ec1912844c0688810e41882942d44f91d0270400688810e41882940c40c81010e014010c8c50cb18420c3c0608b40480580148c50cb1742003445a0240242314328418700d11680900900d00ec190270408418700c01601140d00e81301a21c030051c1b0218320560800d01402402c02281901b4320450800900a01101201281b41992e0568800b01402681501281b021a330424700b014026815012a21c318500960d419820036014012a1d4318500960d41982003601401281981c63004987a0800a01080b00281b41992e0544a00b01402444087281b02113f0424700b014024440872a1d4318350660800d805004816b0644a51001a22043d02a0248b513f4660800d11021e81501241b41902b4400680a01340a80920d810d1982003405009a0540490648698c01161e02d01300209891922003481101181b11a02aa5) else (0x204004805004311932e44006902202303403b06409c1001201802c02241e81e03b06a0c89402704106a8850e819029a0f51a02b8500744a0138208354428740c814d06d0c410c1902b0400680a01201601170e812c1a83304106e02c02443183304006c02802343183304006c02802343ac630a20cc1041b80b0090120168250440845009f8350640a80d014024d0620640800900a00860620640800900a00860744e51882824e0540981021e8350520940c81501201401f83d2720b41592703404087a0a40c808c07a8d01592802a04c8820d41482503205301d1394620a09381502604087a0d4148250320540480500740680c81502604106a0a41281902a02301881902002402802181d2310500640a8130208350520940c815011a0c40c810012014010c0c40c810012014010c0fd1b02d8500580a894820835052092c1881902002402802181881902002402802189892834c0580911031e63882744a0d3016024440c798e209d1280464688c99832f05a09510289d1280464688c99832f05a09510281a01d83204e0808700c01601120d00ec190270404380600b00a00948c50cb18420c3c06202402c0090620640808700a008607e0d81111a02a0340600a81001881160d21881d83204e0800d10e01802c022c1a01d83204e0800b00c016014012818819020024028021818819020024028021918a196308418780c40480580120c40c81010e014010c0c40c81010e014010c0c40c81010e014010c8c50ca1061c035012011c1a01d83204e0808700c01601120d00ec190270404380600b00a00940c40c81010e014010c0d21881d83204e0800d10e01802c022c1a01d83204e0800b00c01601401281881902002402802181881902002402802181d01a0322500981081b22243c0680b008c0620640808700a00860620640808700a00860620640808700a00860750c41401912804c0840d91121e034058046a1962e84006a02402303403b06409c1010e01802c02241a01d83204e0808700c01601401281881902021c02802181a43103b06409c1001a21c03005804583403b06409c1001601802c0280250310320400480500430310320400480500430be07a8d85602b0502500820d414824b0740680c89402604206c8890f01a02c02301881902021c02802181d4310500644a0130210364448780d016011a0c40c81010e014010c0c40c81010e014010c0e85ca3605029c530150260404720d414824d0740680c89402604106a8850e81902a0240268be07aad45602b0502500820d510a1cb0748c41409402604106a8850e81902a02402683a1728d8140a714c0540981011c83505209341d0b94620a0538a602a2500981011e238c0740a0530151280480881011e483a1722e0140a714c0544a01302204047980c40c81010e014010c0c40c)))) else (if j<18 then (if j<16 then (0xc81021441882902202503a26309c0c81021441882902202503a26309e0c01021441882902202543926309c0cc0f21441882902202503a26229c0c81021442483105204404b0744c4538980204288490620a40880962e4988a703223c8510920c414811012c1c82701e42883102200383904e2980790a20c40880100e4138a601e2388510620441362664c4981af01e313035e09c530151280484881001e238b0724d89a131020283a05004c0810a212303a0500540810620a303905004085106204404707409c5301021441881101201c82714c0404710a20c40880920e4138a60202388510620441362664c4981af020313035e09c530151280484881001e238b2606bc138a602a2500909102003ca2606bc138a602a2500909102003ca07e0f49cc1081501a010e49c1101e03504205406804413943443d05206404313943482903202149821a21e82903202189c82202043c0550840c808827249c0a81302043d0520640449390340540981021e82903202241f83d0744e505206189c81a02043c0550800c81602002289812702a04c0810f41481901124e40d00a00c008524e06805006004283f0440550600a80d40872754c412d1902c44006d02201f91a02b030810a4e41010f01802804404a04440a80d408381902a44406a0429362664c4981af84e86a07904c0d782714c0540901001e4039a600690790a20c408747209c0d10a20c40862608780a90f41a819028e10c1d02d0560a20ac131c9812702a6500989102043c806246a0790a20c41481101201891a02042883105204404886046a0790a212418829022024c3023c0560790c20c41482102c08d08f2146208310420440b023423c8518820c41081102c08d08f2146208310420440b90500540981041481901100e80d0150260410520640440be0442500528820c40870624684790a2124188290220248312340408510920c41481101245811a11e4288490620a40880924c0d782714c8890f21a82b04a0840f2c1c8b804e2980a8940242440800f2a05406081f83d2720b41592703443d0520640458be07aad45602b0502500820d510a1cb0680760c8138200240300580448368620860c8158200340500900b008b8630660800d80500468630660800d80500460620640800900a00860620640800900a00860620648c01021e02484004004400a0620648c01021e02484004004400a0620640800900a00860620640800900a00860620640800900a00862624648818e01a408808e0d00ec190270400480600b008906d0c410c1902b0400680a01201601170c60cc1001b00a008d0c60cc1001b00a008c0fc1b02d04a088108151290400680a01260310320400480500430310320400480500430310324600810f01242002002200503103204004805004303103204004805004303103) else (if j<17 then (0x300240038ca1820e85c8b82620b41582882b04e08180e45c02714c0544a0121220400788e2c1c8b804e2980a8940242440800f11c583917009c530151280484881001e50b917029c5301512804c0881011e238b0722e0138a602a2500909102003ca0843041101e03483d810e10c210c10440780d21060440421820e4989300440780d410a0450ca0840fc1e03a0724c498410240d21542484107a8e60438ca0863050aa944268450828f51c50c21820885001e03484947b0a60cc08b2606bc1682a05009c53415825042079632a0ac948252460840f91c423903c0540820f21401a02102251c81a41e0298400680a41001120f11981e2340488800ac1001902a04204603f0440548820d41802b04006204503d03c04d0800aa1001901100e80d010015820030021f18a1ac338400680c4043a3ac620930c896420c3c0680c11780b00980f318a1ac320498788c11680b00940f01201602463c0600ba04413a04a0588800d016c0472340340600b204c0464758c50d619420c3e06202201ce3604f0800901001e82880738cc13c1c02a04007a06201cb3004e46007a0c41482080798cc1511a026049030e0e59802723003d0520640440b9c6229c5321911e23a04406804503ac620a10c81081101a01100ff1b02d034829032021c1e63305406905206404383904e0480800f414303917009c0a81202003c70861081101e03583d85306604483f07a4e49390f80d00872720880f01a21f01a010e4e41110f01501a010c4c10d10f414819010c4c10d10f414819010c4c10d10f414c210320440441392600680500600440072720688780a00c008800e4e40d10f014018011001e1c81a81e0280310500440482720888780a40c80862720780a90f00d015010e4e40d10f014018010c4e49381502643d032021c9c81a02a04c87a06404393903443c05006004400707e0f49c93021e819010e49c1101e03446087a06404413024e054ca01312243d03202241f82202a25005008a04393a04444005009a04313044443d06a0c41482584104e88d110204404526049c0a9940262440810f205f0a012904044087181d02202604005208804383a03c0540901000c81201100e41401a01e0280300220040390340400788e01401801101249cb3005a0ac93c1a82b04e09410289ca1a02a6500989102043c827249d1121e43505609c128204930434054ca01312204087905089c82203c0688c41582704a0850fc1581b011c5081f83d272cc093c1582704a0850f2c9c92721f0360640a813420827249c0a90f81b01a028e4e49390f81501a010c4e69812702a6500989102043c927249c0d11802a6500989102043ca27249c87c0a81301a02c02802493924e43e0550880d012011010c1d13105a0ac1401982b04c926049d0d01532804c4881021e4c39a600a00) else (0x481901124e49381a02a04c0810f41481901144e59812723043d0530840c815022022c1fa3605a4680aa0c604393966049c8c10f41882904204604503944e84085106204303f05a49c8820a40c80870780a893910414819010e0f01512702643d03205404403904e03d05206404303fc6c0b49442102c04c8820d241e6330544688810f414818807a8d01592803a04c8820d40a483d05629c0981211e81902904e59812723043d0620a41081181140ff1b02d23444087a0a40cc089272cc09391821e82984206408808a272cc09391821e82984206408808a0780aa1381281e81902a04201c82701e83105208181f82d84f03d05209410383a86206a0c81011121c0340500450b023423c8518820c41081102c05381592804e0881011e403c03c04a8780a00c81402102241f82202a834050062043c3903c0560780640a408707a0780980a00d015010e0e80d01001401a02802802403f0440544a21001402604102241b01e2340540688b0140260400640a408c07e0880a89481e029048082044a1a01822d01601151d21a02484187a02c023a1a01a03045a02402303f0440564a00d01802804c0840cc08b4748690830f40480460720880901001e23805408204483903c0540800f11c01a02102241f82202a2500800a4124088078078098121220420780640a408a0720680a80f01401801200201d01a02002803002402383a0340480800a00c00900900e41101501e02884a021c1c8220240400788e01482481120e4138150240400788e20440390340540901001e23881100ea1881a8320404448700d01401142e40d01311e0280340500440b904404c0808f11c02904906245c8a702a04c0808f11c41881720680a81302023c47106201682a05009c5301a204382804e2981101e0340660c210204503c4660aa9391a02543d0560840c81502180fd1b02d23405506a0c41482704206604603d8680ad0d01381542203405241d4310500640840ac1101a02c0280258be96a2b00d09491121e03402241d4310500640848890f01a02c0280258ca1820e89882d0560a05321942a84d08190e61381581e83103205408423ac628a193a19420c3e06602c02503904e2980900f11c82904100e4138a602a03c47206408403904e03d05206404800707209c5301201e23905208201c82714c0540788e40c810807209c5301202023905209201c82714c0540808e40c814807e0b40a894020829048e0f0154270262440820640a403a0500410520640480470740a10520640480460720b41502804e2990820f201c82714c0480808e414824807209c530150240400788e201c82714c0404720a40c808807acd015c2823a0584a01341a483c05509c0981112081902902e5580a713023d0528840c81101142e71b0a714c2800988f11d032054882c1c830034028))) else (if j<19 then (0x48820c604c04807209d0810a20c408607209c53210214418810e0e4138a6420428831021c1c82714c0404710a20c408805a0a81402714c06908102201c8272208290320218138a60440780d41842040880780a89390f414819020e0fc1692721e82904206604413946849c0e81521e83503205249c92703443d05206404393946249c0c90f41482503205404804b272cc09391821e82984206408808a17229c0810a20c408646c8d1981278340540981202043ca0742e4140a70340540981011e42883102301ea3405649e0d01302443d06a0640a583d4680ac1401d02604106a05249c92703404087a0a40c80882730d89392002643e06c0c81502684160fe1b02d24e8680a99421f0360640a813420d1728d05381322082903205404483c05449c8810f41481902900e81412702043d05206404804907a8d91a02b25004c8820d41482503205301ea3405629c0988f41481902a02281f82d24e0548810f41482503302289ca3124e0410520940c81501201281d23105049c0c81021e82904a0640a809009a4e59812723043d0530840c81101150e519c2703805607a0c40c81502140f11982a23404848a0c40c81502150e51a4270262410520640a80890788d0154270262410520640a808a66049c0a9940262440810f201f82d02a25105208181f82d02a25105209410393946c49c0a89441882904a08241fa3605a49c0a89441882904a08281ea360570a00b01512904106a0a412593024e054ca01312204087904e49381532804c4881021e40431820e89882d0560a00d01982b04e08184d8999312606bc080c4e40d00a00c00850744e49801a014018010e0fc1e93946200852720680a90f01542003002201d2310348640800a41201902802281f91a02a408407e0880ad1021e83005208204483f23405688102149d11a220830810a8eb18825c3284006e021f18a1ac3384006a02189d02522003505901181f81a02a4408780a00c00880780680981222043c05006004483c03c04c0910f00c81602002241e01e02503c0320500840882720880810f015420627249c0a81302043c62720680a81302043c607e0f49c81021e808627249c1101e03404087a0a40c808a07e0880a81021e02a84202211c81a02683c0500680a00882720680810f01401902802402483f0440550800f01502081100fc1101581e02904808204403f0440540820f01502604102241e83604a0840a89402704006a0b014024829a0fc1101581e02804a08204403a4620690c81001482403205004513a04a0588800d41740472720800a90f018028040e0fc1101522043d0600a4114089272cc00d20a40c808624e06905206404294224e46105206404313924e06887a0a40c808705a0ac141270348290320220a11270440780d01923082903202289c81a02a04c0810f41) else (if j<20 then (0xc0a0a40c101011c40830502990c060a0138404081040e4081020c0ac0c8141c06046503904e18392634c0810805409a0a40c220a044b0124181915819028302702a0306049062060c89206090620a081c8312041842072104207206832624c0d78683403040181273042010606a01050400530880420049d0d2020c09806408183a041401a080a80a6101a0c00c120c01401832720927434101300c140d818028030801814180280306034050060d0600a0a082088041d100148228108258063020c1141501a030051061811415018818440c0a06058840c204180000a40c101042078402a030446a030446a0640a80c242d82a818345a8560640a80c281380c101240c153004e8683a6009d0d060e69804829030484a030445605040e4810503e0404001541a1096026036050804c06c0a00c200a044b00c41418060509c8800c189640c12060503022590800cc042003282143a04e20ca04e102743410438720a0305009c202a818204e081340c10964181095050820f080800f11c1839040800f11c18ca0850690820f141c9312601a0d0408002080a80a2041a0c050600a080981200c81044140a0a06050281812340810e413850e413850fe1e040a01381a430243904e142a82410274341408049cc108041a06044b00d40c18138141010041d02040127249e0d07018102601820150182862084344e10430341039a634c032624c0d7860400788e0d0102042281501838450320540612050305a09a0a0e1fc22090303028180c0a3920414270400340c2704214270a0d03018182c418280c081068183c0c06040008d030f20f050181009d11a220409808a0d81111a02a0340608b015020031022c1f82202b44005208204381e01822c0540800c81481104e40f01521e01902c021c9c81a21e02803205004804807a0780981221e01902c02201e01e0260488780a00c40880740680901021e02803002402483f0440548810f01401881100e80d01021e0280320500480492720880990f014421010e4e49381502643d010c4e40d01502643d010c0fc1e93921e808527249c1101e03443d05206404483f044054ca10f01480878720780ac0f00c81402102201e01e0242460780640a408807e0880a89442002a04102201f82202a2520780a412408807e0880a89421e02804502201f82202a2508810f01402681120f41b0250420544a0138200340500920a603d04a0544a0138200350580920a513966049c8c10f41481901104e59812723043d05206404413966049c8c10f41481901104e59812723043d05206404402d05649c0d2064043139a6049c8c10f8154220340224a11270440780d11840c80882720680a81321e819010e4e49381a02a04c87a0a40c808907e8d81681a02a82904a08404483f46c0b48d01541882904302249d33125046) else (0x12201902866508780a210201541a01832728c401060090084048050060c93a1a080a81381a018421e02804064280304054121e02804062580620a0c0302818112c03181060340600a40c200d0180290308030052060c47101400189401e02a0408001502602803080540504001204090060808202089c810404180a40c100a04050202a030402a0304068104e46820861080d060a09381a404214227249c302a83105206109ca31404194227249c0d0804e030405409c0d81902a030c04087a020c0920c414818402a829030609c101e40828))))))
def genIndex7 (j : Nat) : Nat := if 3 ≤ j then 0 else (if j<1 then (0xd67873f000216a90d8f000003630e9a10b823ef000f000f0004981ab54f00070df32cebac4586ba1b7c5c8d385014a4173f000406fe907d88292aa597edbcd00f28050d14bf00012fa10873910f00003b2f000f000f00038811104b2403806c96e900d80dd622c15bb2228806700bfd1cdf000a497c27bb0d19501005e200fa25032176126858b254feb621261033d219ff000210df000486ef000b20df000f000f00052a2f544f000e5a811cb3073e85a40d0416b68d793c801a5f0005b10725ce19d415e50a0c10259bff0e518d9713bf00090b3f000f000a35536fa313a125166867167d188a089f8665bcba30bd986b0b162e7f000f000f000f000f000f007f000f0004219730c30659495c0e61921f000f000b87ef000bd65d2e6909df0005164f000f8c96169b327f000488fa0f1eb74b4317a7782eef000031b6a37346bf000f000f000f0002147f000f00011c4973af9c9904dfba0495e5c72f19af000e5469193a8f45968104170c75ab51376653ee1c5a2e1650959c1e8ec901d70a2f000c31e932992de758c91273241d08550d9f8ddf100a1c3f00098adf000f130d2d211c15004e96c411ac0c15378d17c589b886d23a19a7df000d88ac09018c0c015e94830d4f000f000f000f000f000f000f000f000f000d18eb1c8f000f000f000f000a0adf000f000f094f000640e38bbf0002112ba1e233cf000f000e894f00078bad023f000f000d064033ad111431c5377f0006139d17af000f000eab6f000f000e131f00070c949678138f000004cf00020e341b20af4e0fff000f000f189f000f000f000f000c123141c216ef000a828f000617480063014753dd1a8d0fb153b3357f0001b49f000f000330af000f00042dff000f000f000f000f000e0b2f000f000f0002003e0a7f00010913176f0000b140120b136f000f0005934213ed2649a75f000f00092c8a864a928710cf000f000f000f02af0000bacf000f000f000f000a024917ff000f000a1b0f000a95d7178d05f601fa85ff00041a1f000906dc26c349bf000e31df000f000526dc9894b0ec8ac38f39862f000f195a185922d8078f00008b9f000994af000d9370590f000f000f000f000f00030cfa53af000b18af000f000e10f6198008480fcc163c56af000d15571779272604040f864fa9150622e997cf000b962409cf000312de10950bcf00020150014e38a1563432413080480470995100910022003403d601a04810b0440007c90c26821433040011022840c91496072820d59c718808e00121b8404494c304328308a0c010004104f1494430414860c000700c2c000a10220006804948b0031801ca3882851804c90422821464c70051800826c13445c10890021400c00c00000030c11c20430c10010070030831420801884841400401ce1801850c00402011c0001) else (if j<2 then (0x3c9a7f41bcf0007974e8b5f000d25471a7f000f000689331c7e10652a77141b19cf0006218ca67b993484df09a20de82f9195fca5230f39020205602425598703731bdc0cda2cf323dc4c12952313ff000f000f00050619976c8c4e048e963a33bf0000077f000f000c16d59188951b8c1714cf000f0006075f000eb17f000f000f000f000f000a8871144f000b017f0007134f000f000f000946af000f000f000d159f000f000f000a9610383f000f000f000b0ce29354aecf0009072d571f0004b6c106059a4a0c5312b3932f000e58e107db0d2f132499bf000387790baf000f000f000f00059643160f0007080f0006171f0000196f000800af000f0007197f000f0002868a11df83d5119a02f314f817513b4f00010958152d0dcd29ff000f0004062f0004a06c0acf000b4a46b5380f4a05df000d89ff00062c6e12ef000f000f000d0024058488bf000638231a3f000d181816cf000f000a0a6508bf18490165125f000e4bb61b9cb6bf0001b91f000f000f00092e5f000f000f000d022f000d93941be92a9101cf000820e504600cba0d550102b15b083f000f107c2a6f000416869cad0b6e187d1b89170324d1358f000c043f000303981b1f000f0aff484f000703d70c84051973b35bef000f0006215d4f52059f000f17df000c029d117d9b3418ca03bc148503aa98bf000d140735e707c75a7d94201827019f0fef000b02e40faf000f000f000f000f00048b4f000b17bf000601b415ff00060b941cc018028aef000c192f000e2b7f000f000f000597ff00065b8f000f000f00049c521b3803ff0006161e14d9b9f3027f09fc88dd0d3ea7cb1ac0baff000c05529bca02d11834135f000999df000f0000156f00060eaf00051baf00099444103e88e9054f000f000b1b5f00010e140eb085cf943f000451d42cc68a4f94ff000f0003972f000f000f000f000a142f000f0005011b40588b210973025687f2216b068990ff000f00042ba4915f000f000f0008032f03cf000054969c4f000f000299f21c9f000d91a189a789ef000c04a583ef000f0009852a311e1a2415d1422f000e03400f7f0b5a18d3469008130c4e42c505261bbf000886fe063b05ab34bf000f000f0005028f000f000f00041a0e0a1f000f000b91700b0f000e97bf000f000218b712c90ccf01398e29190a977b0b47286f000f000d06af000755400b70093797df000f000f000a4301088f02b78ede0e438b1f000f000f000d06ef000f00050dbd128abab11adc166f000f000f000f000f000f19e7162122b4bc3f000f000c0f5f000f000f00000927b93a035f000688091ab5365a8e65af5f000f00094bef5a64076f000b1c0f038f000a06699564994b17951aab114f000f000d9b68079f000f000b1084279f000f000330ff000f000f00030e04115232a811680) else (0x4ec9a5f0003abee25703b17359f0005975f000fb96f000bbbc50a9cb90c306f0003042a94b20574923f000f000f000f000f000d12af000204bbb0da8b3109e0cba1966f8391ac18829f000a1a635b72940f0009846c1af114ef0002030f000f00029b4f0007070f000e0aa410e300ce3033086e13300e8e596a570a8eaf000f000c0a481993b40d026a19b70e7d0470538316f72fbb172505cf000f00089165137f0006abb107b8397f000f000f000f000f000f000f000d08e513d6074e0c600018356f03ef000f000b00548f75262b0f61008f0001149f000f000f000f0e2802155ba2985f9275266e84963b090ec201e1bcce24980fdf90338e9e5a50b529105c71d008d4044b0f9211b10bdf000a936d0c3f000d9c0a17e8387f000f0009954587df00012124837f0003191f5b150ef712fa02c81a4806bc1c2c4c30ba700ed10980122424e107eb0c0401af0008154b583399a515790bbd0ee615cf000b0a5509bf000494ec35d6244f000f000d113f000608a0031e360daed0145a08fd947200b80c2f000815ab86c34f0db7da0da21b6a1aec4250082f000f000f000e124f000111ef000f000f000f0005ab4f000f000611ca9b0e12988efe933c0f0ea6bf00050ae12272121f000f000f000f00050ab72eff000f0000a9b9b487b07f000f000f000f000f000981e50d7f000f0006367f000f000f000f000c384214313c7791991ca0871c9141194f000607ff000f000a98f5033b920c00e0049f9697101a009d486807a61b4ab81d099f15babaef000d18ff000f000f00052d03012c0b85165f000f847bb80f186110a31463053256b0096181d2158f000299ec268f000f000f000da5bc99991512b08f000f000f0002110f000a08cf000a0a30000e05b1a76f000f000d874f000f000a118f000f000f000f000f00051a99a9c38bff00082a1f000f000104f5c545045f000f000e0caf000f00039ab20bef000f0002071f000a06ca153f000f000e13cf8d6e11f30a8bbbff0004018f0002302324f21bfb8b881c6f000f06995)))
def genData8 (j : Nat) : Nat := if 36 ≤ j then 0 else (if j<18 then (if j<9 then (if j<4 then (if j<2 then (if j<1 then (0xd831d0109dd831ca109dd831c8109dd831c1519dd831c1419dd831c1219bf87504419be84dd4319be84dd4209be84dd4109be84dcc109be84dc8109be841d7219be841d7109be841d6319be841d6219be841d6109be841d5319be841d5219be841d5209be841d5109be841d4319be841d4219be841d4109be841d0319be841cf109be841ce219be841cd519be841cd109be841cc219be841cc109be841ca109be841c8109be841c1519be841c1319be841c1219bd879d0319bd879d0109bd84dd4319bd84dd4209bd84dd4109bd84dcc109bd84dc8109bd841d7219bd841d7109bd841d6319bd841d6219bd841d6109bd841d5319bd841d5219bd841d5209bd841d5109bd841d4319bd841d4219bd841d4109bd841cf109bd841ce219bd841cd519bd841cd109bd841cc219bd841cc109bd841ca109bd841c8109bd841c1519bd841c1319bd841c12197f87d502097f87d501097f875502097f875501097f875485297f875445197f845d43197f845d42097f845d41097e85dd03197e85dd01097e85dcc1097e85dc81097e859da4197e859d32197e859d32097e859d31097e859d23197e859d22197e859d22097e859d21097e859d13197e859d12197e859d11097e859d03197e859d02197e859d02097e859d01097e851d43197e851d41097e851d32197e851d23197e851d22197e851d13197e851d12197e851d12097e851d11097e851d03197e851d02197e851cf1097e851ce2197e851cd4197e851cd1097e851cc2197e851cc1097e851ca1097e851c81097e851c13197e851c12197d87d502097d87d501097d879d43197d879d42097d879d41097d875502097d875501097d85dd03197d85dd01097d85dcc1097d85dc81097d859da4197d859d32197d859d32097d859d31097d859d23197d859d22197d859d22097d859d21097d859d13197d859d12197d859d11097d859d03197d859d02197d859d02097d859d01097d851d32197d851d23197d851d22197d851d13197d851d12197d851d12097d851d11097d851d03197d851d02197d851cf1097d851ce2197d851cd4197d851cd1097d851cc2197d851cc1097d851ca1097d851c81097d851c13197d851c12197d849d43197d849d42097d849d4108fe86dd0318fe86dd0108fe861d3218fe861d2318fe861d2218fe861d1318fe861d1218fe861d1208fe861d1108fe861d0318fe861d0218fe861cd418fd86dd0318fd86dd0108fd861d3218fd861d2318fd861d2218fd861d1318fd861d1218fd861d1208fd861d1108fd861d0318fd861d0218fd861cd411fd8784010f254155121dd1315c031dc63784d21dc53704d21d95315d031d55315d431d4f545cf21be18004d21bc683dc521ba58404d21b658504d21a6d86d51219d7874c4319cd839cb109cd839ca519cd839ca419cd839c821) else (0x7484219ef87480209ef87448109ef835cb109ef835ca519ef835ca419ef835c8519ef835c8419ef835c8109ef815c8109ee87c55219ee87c51219ee87c4d219ee8794f219ee8794d219ee8790f219ee8790d219ee87895219ee87891219ee8788d219ee871cd219ee87193219ee87191219ee8714f219ee8714d219ee8710f219ee8710d219ee87055219ee87051219ee8704d219ee82dd7109ee82dd6319ee82dd5319ee82dd4319ee82dd4219ee82dd4109ee82dd2319ee82dd1319ee82dd0319ee82dd0219ee82dd0109ee82dcc109ee82dc1319ee829cf519ee829cf109ee829ce519ee829ce419ee829ce109ee829cd109ee829cc519ee829cc419ee829cc109ee829c4109ee821d7109ee821d6319ee821d6109ee821d5319ee821d5109ee821d4319ee821d4219ee821d4209ee821d4109ee821d3109ee821d2319ee821d1319ee821d1109ee821d0319ee821d0219ee821d0109ee821cf109ee821cd519ee821cd419ee821cd109ee821cc219ee821cc109ee821c8109ee821c1519ee821c1419ee821c1319ed87c8c219ed879c8109ed8794f219ed8794d219ed8790f219ed8790d219ed878cb109ed878c8109ed87848109ed874cb109ed874c8109ed8744d219ed87193219ed87191219ed8714f219ed8714d219ed8710f219ed8710d219ed839cb109ed839ca519ed839ca419ed839c8519ed839c8419ed839c8219ed839c8109ed82dd7109ed82dd6319ed82dd5319ed82dd4319ed82dd4109ed82dd2319ed82dd1319ed82dd0319ed82dd0109ed82dcc109ed82dc1319ed829cf519ed829cf109ed829ce519ed829ce419ed829ce109ed829cd109ed829cc519ed829cc419ed829cc109ed829c4109ed821d7109ed821d6319ed821d6109ed821d5319ed821d5109ed821d4319ed821d4109ed821d3109ed821d2319ed821d1319ed821d1109ed821d0319ed821d0109ed821cf109ed821cd519ed821cd419ed821cd109ed821cc109ed821c1519ed821c1419ed821c1319ed815c8109ec87495219ec87491219ec8748d219df874c4319de83dd7219de83dd4109de83dd3219de83dd0109de83dc8109de839cb109de839ca519de839ca419de839c9109de831d7219de831d7109de831d6219de831d6109de831d5219de831d5109de831d4219de831d4109de831d3219de831d3109de831d2219de831d1219de831d1109de831d0219de831d0109de831ca109de831c8109de831c1519de831c1419de831c1219dd879cc109dd83dd7219dd83dd4109dd83dd3219dd83dd0109dd83dc8109dd839cb109dd839ca519dd839ca419dd839c9109dd839c8219dd831d7219dd831d7109dd831d6219dd831d6109dd831d5219dd831d5109dd831d4219dd831d4109dd831d3219dd831d3109dd831d2219dd831d1219dd831d1109dd831d0219d)) else (if j<3 then (0x5521bcd8305321bcd8305121bb684c5a41bb587d0641bb58404e21bb58404d21bae841d721bae841d521bae841c321bae841c121bae8414f21bae8414d21bae8409721bae8409521bae8405721bae8405521bae8404f21bae8404d21bad841d721bad841d521bad841c321bad841c121bad8414f21bad8414d21bad8409721bad8409521bad8405721bad8405521bad8404f21bad8404d21b7681d4f51b7587d4651b758504e21b758504d21b6f86d5121b6e85d0f21b6e85d0d21b6e859d321b6e859d121b6e8599321b6e8599121b6e8589321b6e8589121b6e8585321b6e8585121b6e851d321b6e851d121b6e851c321b6e851c121b6e8519321b6e8519121b6e8510f21b6e8510d21b6e8509321b6e8509121b6e8505321b6e8505121b6e8504f21b6e8504d21b6d87d4a52b6d86d5121b6d85d0f21b6d85d0d21b6d859d321b6d859d121b6d8599321b6d8599121b6d8595121b6d8589321b6d8589121b6d8585321b6d8585121b6d851d321b6d851d121b6d851c321b6d851c121b6d8519321b6d8519121b6d8510f21b6d8510d21b6d8509321b6d8509121b6d8505321b6d8505121b6d8504f21b6d8504d21b3d85d0d41aee86d5321aee86d5121aee861d321aee861d121aee8610f21aee8610d21aee8609321aee8609121aee8605321aee8605121aed86d5321aed86d5121aed861d321aed861d121aed8610f21aed8610d21aed8609321aed8609121aed8605321aed8605121a7d86d5320a7d86d5310a7d86d5221a7d86d5220a7d86d5210a7d86d5121a7d86d5120a7d86d5110a7d86d5021a7d86d5020a7d86d50109fb87480209fb87440109fa80dd4319fa80dd0319fa801d7219fa801d6319fa801d6219fa801d5319fa801d5219fa801d4319fa801d4219fa801d4209fa801d4109fa801d3219fa801d2319fa801d2219fa801d1319fa801d1219fa801d0319fa801d0219fa801d0109fa801ce219fa801cd519fa801cd419fa801cc219fa801cc109f980dd4319f980dd0319f9801d7219f9801d6319f9801d6219f9801d5319f9801d5219f9801d4319f9801d4219f9801d3219f9801d2319f9801d2219f9801d1319f9801d1219f9801d0319f9801d0219f9801ce219f9801cd519f9801cd419f9801cc219f887415209f887415109f887411109f88740d109f787544519f787484219f787440109f681dd4209f681dcc219f6811d7209f6811d5209f6811d4319f6811d4219f6811d4209f6811d4109f6811d1209f6811d0319f6811d0219f6811d0109f6811cc109f6811c8109f6811c1529f581dd4209f5811d7209f5811d5209f5811d4209f5811d1209f5811c1529f487455319f487455219f487455109f487451319f487451219f487449109ef87c8c219ef878cb109ef878c8109ef874cb109ef874c8109ef8748c219ef8) else (0x21bea8004f21bea8004d21be987c8220be9801d721be9801d521be9801d321be9801d121be98019321be98019121be98014f21be98014d21be98010f21be98010d21be98009721be98009521be98009321be98009121be98005721be98005521be98005321be98005121be98004f21be98004d21be78744b10be78645121be78545121be78445521be78344b10be78344910be78194d21be78190d21be7815d521be7815d121be7815cd21be78154d21be78150d21be78045521be78045121be687c5521be687c5121be68784d21be68745521be68745121be68704d21be683dc521be683c5521be683c5121be68384d21be68304d21be682c5621be682c5521be682c5221be682c5121be68284e21be68204e21be68204d21be681d5121be681d4d21be681d0d21be681c9721be681c9321be681c8f21be681c8d21be68199121be68195121be68189521be68189121be68159121be68155121be68119321be68119121be68114f21be68114d21be68110f21be68110d21be68109721be68109521be68109321be68109121be68105521be68105121be587c8621be586c5121be585dc521be585c5121be58584d21be58504d21be584dc521be584c5521be58484d21be58404d21be582c5710be582c5510be582c5310be582c5110be582c4f10be582c4d10be5828c431be581dd721be581dd321be581dcf21be581d5121be581d4d21be581d0d21be581c8e21be581c8c21be5819d521be5819d121be5819cd21be58199121be58195121be5818cb10be5818ca10be5818c910be5818c810be58185521be58185121be58184910be58159121be58155121be5814cb10be5814c910be5811d721be5811d321be58119321be58119121be58114f21be58114d21be58110f21be58110d21be580dc521be580c5521be580c5121be58084d21be58004d21be48745521be48745121be48345521be48345121be48194d21be48190d21be48154d21be48150d21be48148d21bd7874c431bd7824c431bd683c8621bd683c8521bd683c5631bd683c5231bd587cc631bd5838c431bd48345531bd48345131bce83dd721bce83dd321bce83dc521bce83dc321bce831d721bce831d521bce831d321bce831d121bce831c321bce831c121bce8319321bce8319121bce8309721bce8309521bce8309321bce8309121bce8305721bce8305521bce8305321bce8305121bcd83dd721bcd83dd321bcd83dc521bcd83dc321bcd83c8720bcd83c8621bcd83c8620bcd83c8520bcd83c8421bcd83c8420bcd839cb10bcd839ca51bcd839ca41bcd8384b10bcd8384a10bcd8384910bcd8384810bcd831d721bcd831d521bcd831d321bcd831d121bcd831c321bcd831c121bcd8319321bcd8319121bcd8309721bcd8309521bcd8309321bcd8309121bcd8305721bcd830))) else (if j<6 then (if j<5 then (0xdad205d020d9f415cc41d9e749cc51d9e749cc10d9e745cc51d9e745cc10d9d749cc51d9d749cc10d9d745cc51d9d745cc10d9d415cc41d9d315d031d7b57c1610d7b515c051d7a759c031d7a755c031d7a205d420d7a105d410d79759c031d79755c031d79525c052d79515c051d79205d420d79105d410d7757c5710d7757c5631d7757c5621d775794451d77549c420d77545c420d77105d410d76759c420d76755c420d76315d431d7587d4651d75759c420d75755c420d75549c420d75545c420d75105d410d6f759d721d6f759d521d6f57c9721d6f57c9720d6f5794852d6f54dcf21d6f54dcd21d6f549cb10d6f549c810d6f545cf21d6f545cd21d6f545cb10d6f545c810d6f205d420d6e75c8420d6e759c841d6e759c831d6e759c810d6e758c810d6e7584810d6e755c841d6e755c831d6e755c810d6e754c810d6e7548420d6e7544810d6e72d5021d6e7255021d6e5789521d6d75c8420d6d759c831d6d759c810d6d758c810d6d7584810d6d755c841d6d755c831d6d755c810d6d754c810d6d7548420d6d7544810d6d54dcd21d6d549cb10d6d549c810d6d545cd21d6d545cb10d6d545c810d6d205d420d5f549cc10d5f545cc10d5f515cc51d5e759cc10d5e755cc10d5d759cc10d5d755cc10d5d549cc10d5d545cc10d5d515cc51d5d315d431d3f515d051d3f47d5020d3f47d5010d3f4755320d3f4755310d3f4755220d3f4755210d3f4755110d3f4755021d3f4755020d3f4755010d3e859d031d3e859d020d3e859d010d3e855d051d3e855d031d3e855d020d3e855d010d3e759d031d3e759d020d3e759d010d3e755d031d3e755d020d3e755d010d3d859d031d3d859d020d3d859d010d3d855d031d3d855d020d3d855d010d3d759d031d3d759d020d3d759d010d3d755d031d3d755d020d3d755d010d3d515d051d3d47d5020d3d47d5010d3d4755320d3d4755310d3d4755220d3d4755210d3d4755021d3d4755020d3d4755010cee769c841cee765c841ced769c841ced765c841cde769cc41cde765cc41cdd765cc41cbe769d051cbe769d031cbe769d020cbe769d010cbe765d051cbe765d031cbe765d020cbe765d010cbd765d051cbd765d031cbd765d020cbd765d010c7e76d5020c7e76d5010c7e7655020c7e7655010c7d76d5020c7d76d5010c7d7655020c7d7655010bf281c1610bf281c1210bf281c0e10bf280c5710bf280c5310bf280c4f10bf280c4b10bf187c4210bf18004e21bf18004d21bf08044910beb8048620bea82c1620bea80c9720bea80c9320bea80c8720bea801d721bea801d521bea801d321bea801d121bea8019321bea8019121bea8014f21bea8014d21bea8010f21bea8010d21bea8009721bea8009521bea8009321bea8009121bea8005721bea8005521bea8005321bea80051) else (0x737c4f10dd7378c431dd7105cc10dd6739c452dd6739c420dd6735c452dd6735c420dd6515cc51dd6415cc41dd63784d21dd5735c452dd5735c420dd5515cc51dd5415cc41dd53704e21dd53704d21dd531dd431dd531dd031dd5315d431dd5315d031dd5315c031dd5105cc10dd43744f10dd43744d10dcf875cf21dcf855cf21dcf845cf21dcf835cf21dcf805cf21dcf755cf21dcf745cf21dcf739cf21dcf739cd21dcf545cf21dcf37c8c21dcf378c810dcf374ca10dcf374c810dcf255cf21dcf245cf21dcf155cf21dcf145cf21dce855cf21dce845cf21dce839cb10dce839ca51dce839ca41dce839c821dce829cf21dce829cc51dce829cc41dce829cc10dce825cf21dce825cc51dce825cc41dce825cc10dce805cf21dce755cf21dce745cf21dce73c8420dce739c851dce739c841dce739c810dce7384810dce735c851dce735c841dce735c810dce7348420dce7344810dce645cf21dce3788d21dce3784d21dce374c910dce3748c21dce3744d21dce255cf21dce245cf21dce155cf21dce145cf21dcd855cf21dcd845cf21dcd839cb10dcd839ca51dcd839ca41dcd839c821dcd829cc51dcd829cc41dcd829cc10dcd825cc51dcd825cc41dcd825cc10dcd815cf21dcd805cf21dcd755cf21dcd745cf21dcd73dc321dcd73c8420dcd739c851dcd739c841dcd739c810dcd739c321dcd7384810dcd735c851dcd735c841dcd735c810dcd735c321dcd7348420dcd7344810dcd731cf21dcd731cd21dcd731c321dcd645cf21dcd37d4f21dcd37d0f21dcd37c8c21dcd3794f21dcd3794d21dcd3790f21dcd3790d21dcd378c810dcd3784f21dcd3754f21dcd3754d21dcd3750f21dcd3750d21dcd374ca10dcd374c810dcd3744f21dcd3714f21dcd3710f21dcd3704f21dcd255cf21dcd245cf21dcd155cf21dcd145cf21dcc855cf21dcc845cf21dcc825cf21dcc805cf21dcc755cf21dcc745cf21dcc645cf21dcc374cb10dcc374c910dcc255cf21dcc245cf21dcc155cf21dcc145cf21dba749c051dba749c031dba745c051dba745c031dba205d020dba105d010db9749c051db9749c031db9745c051db9745c031db9415c041db9205d020db9105d010db747c5310db747c5231db747c5221db74790441db7105d010db6749c452db6749c420db6745c452db6745c420db6315d031db5749c420db5745c452db5745c420db5105d010daf749d321daf749d121daf47c9321daf47c9320daf205d020dae74c8420dae749c851dae749c831dae749c810dae748c810dae7484810dae745c851dae745c831dae745c810dae744c810dae7448420dae7444810dae4789121dad74c8420dad749c851dad749c831dad749c810dad748c810dad7484810dad745c851dad745c831dad745c810dad744c810dad7448420dad7444810)) else (if j<7 then (0x3dc521fc683c8621fc68304d21fc6824c431fc63784d21fc6314cb10fc6314c910fc583dc521fc583c8621fc5824c431fc53704d21fc53204d21fc5319c831fc5315c831fc51304f21fc51304d21fc43784d21fb14141110fa78445121fa7419ca41fa7415ca41fa71485321fa71485121fa68404d21fa64745121fa58404d21fa541d0d21fa54199121fa54195121fa54159121fa54155121fa54150d21fa44745121f954345131f95319d031f95315d031f8f4390f21f8f4390d21f7310d5210f731055210f715141510f6b20d5220f6b2055220f695241520f678545521f6771d5121f677155121f675484d21f675444b10f675444910f675404d21f67519ca51f67515ca51f6721d5221f6716d5121f671585721f671585521f668504d21f6681d5121f668155121f665745521f6651d5121f665155121f6641d5121f664155121f658504d21f6581d5121f658155121f655484d21f655444b10f655444910f655404d21f6551d5121f6551d4d21f655155121f655154d21f6541d5121f6516d5121f645745521f555345531f55319d431f55315d431f4f549cf21f4f545cf21f4f5394f21f4f5394d21f354155310f354155110f2f5495121f2d45d0d21f2d4550d21f2d4255320f2d4255120f2d4155121eaf6499321eaf6499121ead6419321ead6419121e6e86d5121e6d86d5121df31784010df2719c052df2715c052df2515c051df2415c041df2315c031df187c4210df1719c052df1715c052df1515c051deb709c321deb709c121deb2788020dea729c051dea729c041dea729c031dea725c051dea725c041dea725c031dea525c052de987c8220de9729c051de9729c041de9729c031de9725c051de9725c041de9725c031de78744b10de78744910de7815cd21de77544b10de77544910de77444910de7315ca31de727c4b10de72788421de72748421de72744b10de7205c420de717c8720de717c8420de71748620de71748420de71744810de7165ca41de715dcd21de7155cb10de7155ca31de714dcd21de7145cb10de7145ca31de7105c810de687c5521de687c5121de68784d21de68704d21de6825c452de6825c420de6819cb10de6819ca51de6819ca41de67344b10de67344910de6525c452de6515c851de6415c841de63784d21de63704d21de61748520de587c8621de581dcd21de57544b10de57544910de57444b10de57444910de5525c452de5515c851de5415c841de53784d21de53704d21de5205c420de517c8720de517c8420de51748620de515dcd21de5155cb10de5155ca31de514dcd21de5145cb10de5145ca31de5105c810de48744910de47344910dda739c051dda739c041dda735c051dda735c041dda105cc10dd9739c051dd9739c041dd9735c051dd9735c041dd9315c031dd9105cc10dd7874c431dd) else (if j<8 then (0x5110f3f4155110f3f4055110f3e4655110f3d4755110f3d45d0d10f3d45d0910f3d4550e10f3d4550d10f3d4550910f3d4550620f3d4550520f3d4155210f3d4155110f3c4655110ebf6499110ebd6419110df9849c031df9845c031df974c0d10df904dcd10df904dc910df9045cd10df9045c910df77645110df574c4d10df574c4910df57444d10df57444910df51750620df514dcd10df514dc910df5145c910df5145c231df5145c221ded874c910ded845cd21ded805cd21ded748c910ded7484910ded745cd21ded745c121ded744ca10ded744c910ded7448620ded7444a10ded7444910ded735c121ded2750910ded274c910ded245cd21ddd3750e10ddd3750d21ddd3750d10dbd809d031dbd805d031dbd47d0d10dbd4750e10dbd4750d10dbd4750620dbd4745210d7f7655110d7e8755110d7e5755110d7e4755110d7d8755110d7d5755110d7d54dcd10d7d54dc910d7d545ce10d7d545cd10d7d545c910d7d545c620bfb8341110bfa8099110bfa8059110bfa8019110bf986c1110bf984c1510bf984c0d10bf980d0d10bf980d0910bf98099110bf98095110bf98085110bf98081110bf98050d10bf98019110bf78645110bf78545110bf78345110bf78245110bf68199110bf68159110bf68119110bf586c5110bf584c5510bf584c4d10bf584c4910bf581d0d10bf581d0910bf58199110bf58195110bf58185110bf58181110bf58159110bf58155110bf58150d10bf58150910bf5814c910bf58119110bee8219110bee8099121bee8059121bee8019121bed8750d21bed8655121bed849c121bed8250d21bed8250520bed824c520bed8219110bed80d0d21bed809d121bed8099121bed8095121bed8089121bed8085121bed8019121bde8319110bdd8319110bbd80d0d41b7f8655110b7e8599110b7e8559110b7e8519110b7d86d5110b7d8655110b7d85d0d10b7d85d0910b7d859d110b7d8599110b7d8595110b7d8585110b7d8581110b7d85191109ff835d1109ff825d1109fe87991109fe87591109fe87191109fd87d0d109fd87d09109fd87991109fd87951109fd8750e109fd8750d219fd8750d109fd87509109fd87506209fd874c9109fd87411109fd87191109fd86dd1109fd84dd5109fd84dcd109fd84dc9109fd849c2319fd849c0319fd80dcd419fd80dc9419fd809d2319fd809d1319fd809d031fe38044910fe37044910fe3108ca10fe31084a10fe3104ca10fe31044a10fe30544910fe30444910fe30344910fe282c4210fe28004d21fe182c4210fe18004d21fe11084810fe10544910fe10444910fe08044910fd1319c031fd1315c031fd13140d10fc9304c910fc73704d21fc73204d21fc7319ca31fc73194d21fc73190d21fc7315ca31fc73154d21fc73150d21fc71384f21fc71384d21fc68) else (0x600d738353c0d2a8342c0cee033120c9b031d00c4d030de0c22030280bf482f7c0bc982ed00b9e82e240b7382d780b4602cc20b1602bf80ae882b4c0abd82aa00a8d829cc0a4e828a80a170281009f10271e099e0262c09780259409520248e08fa0234c08ac021f60854020b4080601f7c07bf81e8a076f01d0c071481b9806d081aec06a581a4a067f819b2065981910062e818640603817a405d3816f805a88164c057d8158c05488147204f08131204b18127a0489011ce045e0112c043801094041200ff203e700f3203b980e9a039100dee036600d4c034000cb4031a00c1202ef00b5202c180aa602788094602348080e01d2806c2017f8052601188039e00cd00270007780138002700000ff98341110ff98141110ff90559110ff9044c910ff90350910ff58045110ff57645110ff54344910ff51655110ff51559110ff5144c910ff5144c520ff51350910fed844c910fed435c121fed244c910fed244c520fed2350520fdd344c910fbd4799110fbd4759110fbd4350520f7d8755110f7d8655110f7d7655110f7d5655110f7d544c910f7d544c520f7d4755110dff835d110dff825d110dff7559110dfd835d110dfd825d110dfd765d110dfd7559110dfd744c910dfd7350910dfd435c910bff865d110bfd8799110bfd8759110bfd8719110bfd8655110bfd844c910bfd844c520ff30545110ff24141110ff141c1110ff116c1110ff114c0d10ff10545110ff104c4d10ff104c4910ff10444d10ff10444910fe9048c910fe90484910fe9044c910fe90444910fe74344910fe68444910fe68045121fe67444910fe66444910fe65444910fe61444910fe6135c121fe60444910fe58444910fe58344910fe5814c910fe58045121fe57484d21fe57444910fe56444910fe55444910fe54344910fe521d0910fe52150910fe5214c910fe51655121fe51559121fe5149c121fe5148c910fe51484910fe5145cd21fe5145c121fe5144c910fe51444a10fe51444910fe51250620fe51250520fe50444910fe46444910fd93050d10fd9304c910fd53150d10fcd3750d21fcd344ca10fcd344c910fcd3250d21fb94141110fb940d0d10fb940d0910fb94050d10fb94050910fb541d0d10fb54199110fb54195110fb54181110fb54159110fb54155110fb54150d21fb54150d10fb54141110f7b0655110f7a8055110f7a5055110f7a4055110f798055110f7954c0d10f795440d10f795055110f771655110f768155110f765155110f764155110f758155110f7554c4d10f7554c4910f755444d10f755444910f755155110f7541d5110f754155110f7516d5110f751655110f6d5655121f6d549c121f6d548c910f6d5484910f6d545cd21f6d545c121f6d544ca10f6d544c910f6d5448620f6d5448520f6d5444a10f6d5444910f3f475))))) else (if j<13 then (if j<11 then (if j<10 then (0xbf0ee923b828ed643b320ec2c3adf0eb1c3ab18ea5c3a7a0e97e3a3d8e88c3a060e7b839d10e6ee39a60e642397b0e5a039320e43638e40e2ea38910e1d038520e0b638040df6a37b10ddf637680dd54373a8dc7637030db8436c68daa636940d9dc36618d93036368d88435fc8d76035b60d682358d8d5cc35560d50235238d43834f88d34634ad0d25e34848d1a8344d0d0de341a8d01433ef8cf2c33a40cdfe33588ccd0330f8cbc032d30cac4328f0c9b4324d8c8b832188c80c31e88c74231b88c67831810c5ae31560c502312b0c43830f60c37830c10c290308e8c1e430638c12e302c0c0322ff70bf862fce8beee2fa60be422f7b0bda02f550bcfe2f2a0bc522eff0bba62ed68bb0e2eae0ba622e830b9a22e4e0b8e22e1b8b7fa2de18b7122d9b0b5ee2d660b54c2d400b4962d0d8b3e02ce28b3342cb78b2742c878b1c82c5c8b11c2c318b05c2c040afba2bdb8af182bb30ae622b7b8ad7a2b418ac922b078abaa2acd8aab82a8e8a9b22a4a8a8b62a180a80a29e58a72229ae0a64e29790a57a29418a488290f0a3f028e90a31228a50a20228610a11028270a02827f709f3627a409dfe275d89ce4271709c0626ec09b5a26be89aae2691099f8266b099602645098aa26178981225f18977a25c1896882582895962548894ae250e893c624d4892d4249809200246a89154243a8908a240d08fde23e208f3223b488e7c238488dbc235988d10232e88c5a22f988b7222c488abc229988a1022698893c22348885422020879e21ca886c02193085ce2156884e6211a083ea20d6082ee2099881fc20620811e202a880181fe407f081fa287e0c1f6387d061f2c07c641f0607bcc1ee007b341eba07a9c1e9407a041e66879261e278780c1dde876f21d9d075e21d54074be1d12873f41ce7873481cbf072a61c94071fa1c690714e1c40870b61c180700a1bed06f4a1bb806e8a1b8d06dca1b5806cf61b1e06c041ae406b1c1ab186a661a86869ba1a5b869221a290682619ea0673419b5066741987865c8195c86512192f064661901863a618d4062fa18a90624e187e061a21853060e2181e0600e17f085f6c17c805eca179f85e32176805d04171a05bf416db05b1616b005a6a1685059c8165c8591c1631858701606857c415de0572c15b585680158a855d4155a8550015258544014fd053a814d70531014b1052641481051ae145605102142b05056140004faa13d504efe13aa04e52137c84d9c134c84cdc132184c3012f684b8412c684ab01291849fa126b849621245848ca121f8483211f70478611cc046da11a104638117b045a01152844f411278444810fc8439c10cc842dc10a1842301076841841046840b0101183faa0fc383e5e0f6b83d580f4083c700ef783b4c0ec003ab40e9a03a1c0e5d838d00e0d037980dbf036) else (0x4cc6d201b4346cfa1b36a6cbd9b2786c889b1d66c629b13e6c3c9b0a66c169b00e6bf09af766bc81aeca6b9f9ae326b771ad906b511acf86b2b1ac606b029abb46acd9aab86a9b1aa206a751a9926a401a86e6a089a7d669e29a73e69a61a64c69801a55a692d1a45e69049a3c668de9a32e68bb1a250686f9a12c682699fea67d619ebc678a99dde675d19d28673719c90670719ba866d719b1066b119a4666749995466309981c65f69977065c9196d86599195f065691955865431948e65069939c64c299264646f99136642198fe063e298ef8639998e1a637398d82634d98cea631118b9e62d218af262a998a0a625b988be62039875e61ab98630615b184b260fe1835260ad9821a606498100601b97fdc5fe417f445fbe17eac5f9817e145f5197c8c5ef497b365ea4179ea5e67979525e41978ba5e1b978225df31773a5daa175f85d52174c05d0e173925cbb172465c7e971ae5c58971165c329707e5c0c96fe65be696f4e5bc096eb65b9a96e1e5b7496d865b4e96cee5b2896c105adf96ad85a8c969a05a439686859f09676c59c5966c05993165d85959164f059269644458f19635c58bc9629c588a161b45852960e058201600c57e895f10579d15dec575915cdc571515bea56db15af8569e95a1a5671159645643958ae56161580255eb1576055c2956be5595155cc5558954ee55211541054ee9534654bc1527c5489951d0545e95124543395078540b14fe053e514f3453b014e56538294dbe535014ccc531394bc652cf94aca5295949e2525b94922522b9483a51f19472a51a614606516e9453c51399445e51021438050be14298508414174503d94078500113f904fc713ea84f7b93d3e4f3293c564ef113b3c4ea5939c84e4d9389a4e021376c4dbb936664d7a135604d42934b44d17933864cb09321c4c65130e44c1212fac4bc912e884b8c92dbe4b5a12cf44b2792c2a4af792b884acc92adc4a9a129ea4a56128bc4a12127ca49ce126ba498c925aa49439249a4907123b248be1223e48701212e48221200047e091f2c47b591e6c477911d7a474191c9c470a11baa46cd91ac24696119e446661194c463b1188c4606117a445cc116bc45949160645671152845349147c4509913d044e11131a44ac11250447c11154443a9108a440d10fd443df90f1443a810e0e435a10d08432290c2a42eb10b5642c010aaa4295109fe426a10916422d9084c42001078c41c1106c2419b1062041779059c4154104d2411f1041c40f19037a40c9102d8409b901fa406410108402c9003e3ffa0ff743fc78fec83f9c8fe1c3f718fd703f468fc9c3f0f0fbe63edf0fb083ea78fa2a3e728f9563e400f8aa3e150f7fe3dea0f75c3dbc8f67e3d850f5a03d528f4d63d200f42a3cf50f37e3cc50f2c83c9c8f1f43c5b0f0da3c0f8ef983b)) else (if j<12 then (0xce5273169ca8a72389c7b271969c48a70c29c13a6fd09be3a6f389bb8a6e8c9b8626d9a9b4c26cc69b1226bca9ad326aec9aa826a2c9a6e2693a9a2f2685299fa2677e99c2a66be9990265f499602652099262642e98f8a639698c8a62b89893a61e49863a6142983da60a0980625f9097cea5ee497a3a5e1a9773a5d64974625ccc971da5c2a96eb25b2e96ac25a46967ea59ae9658a591696352582495f62578295cb256d695a025634957a2559c9542a548c9503a537c94b5a52449480a51709449250d8941ba4ffa93da24ec2939624dc6934824ca29315a4bb092bda4a64926fa4936922ba486292032477a91bca46a6919424604915a244c2911da43da90cd24284906b24160903b2408c900123f4a8faba3e1c8f6a23d2a8f1ea3bde8ed5a3a888e91a39aa8e57a39128e1da37c68dd9a36f28d93235a68d4a234788cf9a334a8cb82324e8c792315c8c3ca306a8bf8a2f508bc122ea48b9622e0c8b7022d748b3da2caa8b17a2bb88ad3a2ada8aa3a2a388a78a298c8a50228f48a2a2285c89f7a279289d1a26fa89aba26628985a25a2894ba24c4891ba242288f82236288c3222c08890a21c4885e2210e8826a201c87e7a1f2087b521e6a878521dc88757a1d08872f21c70870921bd886d921b1886b0a1a588676a197a8646a189c860ca17e685e6a174e85b6a16708581a1588854f2148c8508a137284b8212308462a10ee842b2102e83f620f6e83c120e86837d20d448327a0c1682d9a0aca829d20a00826aa0954823fa08b28219a081a81f3a078281cda06ea81a5206168163a0538813b204a08112a03fe80eca036680c6a02ce80a0a0236807aa0144802a2005c7ff79ff927fd19fe967f7e9fd867f4c1fce47f261fbfc7eec1fb647ec39faa47e939f9f87e689f9567e389f8647df99f75e7db31f6767d881f5de7d671f51e7d281f4227ce91f3267cac9f2347c701f14c7c339f08c7c089efb87bd11eee47b881ed7a7b441ecc47b1e1ec2c7aee1eb6c7ac81ead47a981e9e27a609e9367a309e8807a0f9e7d479c41e66a797b1e56e793c1e45e78f31e33078a51e20c785e9e0e878159dfe277db9def0779f1de2677561dcb277121dbde76e49db4676be9da8676849d9c6765e9d92e76299d83275ed1d76875c71d6c6758a9d58e753f1d48875079d3aa74d01d2cc74961d1c674459d08473f79cf5673b89ce6473771cd7273421ccc672fe1cb5272ba1ca7e728c9c9e672579c908722c9c85c72019c7ba71db9c71871b09c676718a9c5d4715f9c53271399c49a71139c40270ed9c36a70c79c2c870929c1cc705d9c12070329c07e700c9bfdc6fe41bf446fbe1beac6f981be146f721bd726f471bcd06f1e9bc246ef61bb6e6ec89bad66ea29ba166e689b9566e429b8be6e101b7cc6dd39b7026da61b64c6d801b5b46d501b) else (0x910c3a0d8340c4280841d06819054130400d028090180500931183d2d4340ac9f0781d250130348821c06014f90e3a8c6280961a8661003602804b10c3a0d8340c4280841d06819054130400d0280901805009310c3a0d8340c4280841d06819054130400d0280901805009350c400f13a4a025090234691905812440d10c3a2d4340c42827c1d06819250130400d220870180500931103b0d8340cc320a4210741c06c1504c120440d0280901805011510c3a2d4340c42827c1d06819250130400d2208701805009310c3a2d4340c42827c1d06819250130400d220870180500931204610c250881e06a1584e1028430e8360d0310a0210741a0641504c100340a02406014024e438e8338c6280921a864128400d03202804e1244590e3a8c42e0aa280902386a198400d80a0142431003c8ea318a02586a19058128400d80a013e438e8378c62808e1a864168400d0300b80a013ee7beb9e42e776b9d22e72eb9c02e6d2b9a92e66cb994ae624b9852e5fab9732e59eb95c2e556b94a2e4fab9332e49eb9212e44cb902ae3dcb8ebae376b8d22e31ab8b8ae2beb8a42e26cb88fae21ab87dae1d2b86bae18ab8572e138b8452e0f0b82e2e094b81eae01ab7f12df64b7c3adeaeb7962de02b768add56b73b2dc96b70dadbe0b6ddadaeeb69eada1ab6762d950b634ad85eb5ffad78ab5c32d684b581ad592b54a2d4dcb5152d3b8b4c9ad2a8b48aad1acb44bad0c4b411acfdcb3e1acefeb3a52ce34b368acd24b329acc1eb2eaacb2cb2b82ca6cb285ac98eb2442c888b1fdac796b1d02c6eab1a52c63eb177ac588b14cac4d2b11f2c3feb0e02c320b0b2ac26ab0802c196b048ac0ccb018ac00cafeb2bf4cafb8abe78af812bdaeaf512bcd0af1c2bbdeaedd2bb1eaea82ba4aae7aab94eae31ab848adf02b724ada9ab61ead65ab50ead1cab3d6acd12b2e4ac972b1d4ac582b10aac232b00eabe42af12aba52ae16ab63aad06ab1d2ac00aae32ab18aaa6aaa26aa742a984aa4e2a8e2aa232a840a9fd2a794a9cd2a6b6a9982a60aa96aaa54aa93d2a49ea90faa3d4a8daaa2eca89e2a20ea86e2a144a831aa048a7f029f42a7b3a9e78a78129d90a74ea9cb2a71729bdea6daa9b1ea6b229a72a687299bca659a9924a63129864a60129786a5c7296b2a58fa95c0a550a94c4a51e29422a4f5a9358a4c3292c0a49d2921ea47229172a447290c6a41c2901aa3e728f5aa3c628ecca3a028e2aa377a8d60a34528cc8a31f28c30a2f428b70a2c6a8ac4a29928a04a26ba894ea23e2888ea20428792a1c7a86b4a195285e0a15da84d0a114a83caa0d5a82cea096a81dca057a80cca00ea7fb29fcd27e989f8927db09f5427cd29f17a7bea9edda7ada9e97279e89e5d279149e28278189de6a771c9da7a763e9d77a75889d54274fa9d21a74129))) else (if j<15 then (if j<14 then (0x2036068980548f0200621002200a0cc1a2601223c0a220040088028390601604c1103d0b429084150440d02400e0e418054120400f4310942105411024050038310641001c05008011c300600f02003008001c300600f02004004001c394c0270601604c1103d0b429084150440d0240100e53009c18054120400f4310942105411024050040310641001c05008011c300600f02004004001c300600f02004004001c300600f02004004001c390e0360d0312c0af0661584e108360a826068160280520e82829815048110408f23a0d8320b81a0581203403909ca6058130440f23a0d8320b81a05812033c3909ca6054120400f23a0d82a0981a0580a013c3a2e6310a0a72981404c1023c8e8360a826068160280520e82829815048110408f23a0d82a0981a0580a01403909ca6058130440f23a0c82a0881a0480a003c3909ca6054120400f23a0c82a0881a0480a003c3a2e6360a0a72981404c920408f23a0d82a093c3a0a0a6054120441023c8e83606814c0e427298150481003c8e82a06808b0e8b98c42829ca60641404c1023c8e82e098220781a0580a01503a0a0a6054120441023c8e82e0a826058120380a0144398c02729818058130440f23a0b82a088160480e0280120e63009ca6060150481003c8e83209822058120280600483206c102380b0140400c80c4190408e0240500801203106410238090140200480d8210408e0340a02470d01d0408e0340601470cc1c03c8e0300601070e41a03c8e0280600870c4190408e01c05008012031064102380900c0200480c4190400821c0500801203106410024870140200480d82127c100348b02809220872836068152500821c0600880c4190400921c030080120300600f020870100100080c01803c08010830080020300600f0200420c0100080d81a2601523c0801884008802833068980488f0288801002200a0ea310a0a729819050130420b8260881e068160280510e63009ca60601604c1103e0b82a088160480e0280110e63009ca6060150481003e0c826088160480a0180110c419040070140200470c01803c080100100070c81b0408e02c0501003203106410238090140200480c4190408e02405008012036084102380d028091c34074102380d018051c330700f2380c018041c390680f2380a018021c3106410238070140200480c4190408e024030080120360849f0400d22c0a0248821ca0c419040070140200470c01803c080100100070c81b0408e02c0501003203106410238090140200480c4190408e02405008012036084102380d028091c34074102380d018051c330700f2380c018041c390680f2380a018021c3106410238070140200480c4190408e024030080120360849f0400d22c0a0248821ca0c01803c080100100070fc3d0e82d0ac280541304) else (0x33068980488f0288801002200a0c419040070140200470c01803c080100100070c419040070140200470c01803c0800c0200070c01803c080100100070c01803c080100100070c01803c080100100070c81925c1102c0501003203106097040090140200480c41925c100240500801203106497040090140200480c01825c0f02004008002036064970540d028091c340649704c0d018051c33060970480c018041c4209ca6060970280600880c41925c1001c05008012031064970400900c0200480c01825c0f0200400400203106410020870140200480c4190400921c05008012036064152500d22c0a0248821ca0d81a0549402087018022031064100248700c0200480c01803c0821c040040020300600f0200420c0200080c01803c080108300400204209c1823c0a2200621002200a0d81a2601523c0801884008802833068980488f0288801002200a0e41825c1604c1103d0b429084150440d02400f0e41825c150481003d0c425084150440901400f0e53009ca60601604c1103d0b429084150440d0240110e53009ca6060150481003d0c42508415044090140110c81b05c1102c0501003203106417040090140200480e81a0641404c1082e098220781a0580a0138390601604c1103e0b82a088160480e02800e0e418054120400f8320982205812028060038310641001c05008011c300600f02004004001c300600f02004004001c300600f02004004001c310a0210741a0661584e108360a826068160280500e81b46415048110408f23a0d8320b81a0581203403906d18058130440f23a0d8320b81a05812033c3906518054120400f23a0d82a0981a0580a013c3a06819050130408f23a0d82a0981a0580a013c3a06415048110408f23a0d82a0981a0580a013c390601604c1103c8e8320a8220681202800e0e418054120400f23a0c82a0881a0480a00383a0882146919050132481023c8e8360a824e0e81d46415048110408f23a0d81a05303906918054120400f23a0a81a022c3a06819050130408f23a0b8260881e068160280500e819054120441023c8e82e0a826058120380a0140390601604c1103c8e82e0a822058120380a003c39060150481003c8e832098220581202806003c3106497040070140200480c01825c0f0200400400203206d190408e02c0501003243106410238090140200480c4190408e02405008012036085190408e0340a02480d01d464102380d0180520330711803c8e0300601080e41a4600f2380a01802203106410238070140200480c4190408e02403008012031065180400821c0500801243106410024870140200480d821464100348b02809220872836069180549402087018022431064100248700c0200480c01803c0821c040040020300600f0200420c0200080c01803c0801083004)) else (if j<16 then (0x641102d090140400c90c01803c080100100070c81b0461002d090140400c90c01803c080100100070c01803c080100100070cc1c8641284009420050108380a01303406e1904e10024060148420e02804c0d01d8641184009018052108380a0130330721a04891029080140420e022c32064970440b4240501003243106097040094200500801243106497040090140200480c01825c0f020040080020340649704c0d42406014810827060974540a4200600890c41925c10024030080120300609703c080100100080c81b0408e02d090140400c90c41903c8e025080140200490c4190408e02405008012034074102380d4240601480e41a03c8e02908018022031064102380900c0200480c01803c8e020040040020300600f0200420c0200080c01803c080108300400204209c1823c0a2200621002200a0e41a2600f0288801884008802833068980488f0288801002200a0c01803c080100100070c81b8641102c050100320300600f02004004001c3206c118400b0140400c80c01803c080100100070c01803c080100100070ce310721904a100308b024050108380a0138348c41b864138400d22c09018052108380a013c348c41d864118400d22c09018052108380a013c330721a048910308b0140420e022c328c41b864118400b024050100380a013432064970440b0140400c80c41825c100240500801203106497040090140200480c01825c0f020040080020340649704c0d018051c4209ca6060970280600880c41925c10024030080120300609703c080100100080c81b0408e02c050100320310640f238090140200480c4190408e02405008012034074102380d018051c390680f2380a018021c31064102380900c0200480c01803c8e020040040020300600f0200420c0200080c01803c080108300400204209c1823c0a2200621002200a0e41a2600f0288801884008802833068980488f0288801002200a0c4190400e024050080120310641001c05008011c300600f02003008001c300600f02004004001c300600f02004004001c300600f02004004001c32064970451002c05010032431060970410f0240500801243106497040090140200480c41925c10024050080120300609703c080100200080d81925c154400d0280920340649704d100340601480cc1825c1243c0c01804204209c1825d0f0280600880c41925c1001c05008012031064970400900c0200480c01825c0f0200400400203106410238070140200480c4190410f020870140200490c4190400921c05008012036064154400d22c0a0248821ca0d81a0550f02087018022031064100248700c0200480c01803c0821c040040020300600f0200420c0200080c01803c080108300400204209c1823c0a2200621002200a0d81a2601523c08018840088028) else (if j<17 then (0x600f020870100100080c01803c080108300400204209c1823c0a2200621002200a0e41a2600f0288801884008802836068980548f0200621002200a0c81b464114400921c05010034090130300600f02004004001c36086190549402c0a0248821ca0d821864152500d02c0a0248821cb0d82127c158400b028092208728360849f056100340b02809220872c340751904d10026080180501102404c0cc1c4601243c080140440901400b0c4194601043c094200400801400b0d821464154400d0280982005409013036081180550f030090200440901400c0d821864158400d02c0a0248821c0580a0138310a0a605494048110408f238a0c4b02bc2829ca60549404c110408f238d0d81925c152500b0280922087283606497054940340b02809220872c360849f0408e02c0a0248821ca0d82127c102380d02c0a0248821cb0da3108619056100308b028094200480a0138368c421864158400d22c0a0240580a0134368c421864158400d22c0a0240580a01343607e17056100348b0280901602804c0d821864148380d22c0a0240580a0130368c421864158400b0280900e02804c0d8208601583c0c22c090200480a01800d0c41986010024050080120310641002405008011c36086190540d028091c310641001c05008011c300600f02004004001c310641002405008011c36084158400d028091c310641001c05008011c300600f02004004001c300600f02004004001c360861a0540d0280982006808a0d81f85c152500d22c0a0248821cb0d820864158400c22c090208701602804d0d81f864158400d22c0a0248821c0580a01383608619052100348b028092208701602804e0d8208601583c0c22c090208701202800d0d820868152500c22c090208701a02303607e17056100348b028092208701602804e0d821864148380d22c0a0248821c0580a013836082180560f0308b0240821c0480a01800e0c4198601083c098200500801800b0c41825c100240500801203106497040090140200480c01825c0f02004008002036064970540d028091c4209ca6060970280600880c41925c1001c050080120300609703c080100100080c41903c8e0240500801203106410238090140200480d8210408e0340a02470e41a03c8e0280600870c4190408e01c050080120300600f238080100100080c4190400821c05008012036064152500d22c0a0248821ca0d82127c100348b02809220872836068152500821c0600880c01803c0821c0400400204209c1823c0a2200621002200a0e41a2600f0288801884008802836068980548f0200621002200a0c4198601083c0982005010020060030340649704d100350901805409012c34075190408e0350901805409012c340751904d100248701805409012c3106410024070140200480c81b8) else (0x71180490f020050108340901400c0d821464154400c22c0a0260801502404d0d8204601543c0c22c090200440901400d0d821464154400b0280900d02404b0c41904009014030080120300600f0200400c0200080c4194601043c094200500801400b0d01d86413840094200601602804b0d01d86413840090180580a0128340761904e100240601602804a0d01b85c13840090180580a012834076190460e0240601602804a0cc1c8601283c080140480a01800b0c4198601083c098200420c020060030310641002405008011c310641002405008011c310641002405008011c3606e190551102c0a0248821d064150440ce0d81d8641544c0d02809220874190530360851b0461002c0a0248821d064150440ce0d821474138400d02809220874190530340649704d100350901805409012c34075190408e0350901805409012c340751904d100248701805409012c340741302487018051c310a11b054120441023c8e4350c42d064150440d00c4b02bc284791d0549404c110408f2390d419054036064970551102c0a0248821d064150440ce0d81925c1544c0d02c0a0248821d06414d0d82146c102380b0280922087419054110338360851d0408e0340b028092208741905343106497040090140200480c4190408e0240500801203106410024870140200480c41986010024054100200490c419040090140200470d81d8641544c0d028094190528310641001c05008011c310641002403008011c300600f02004004001c310641002405008011c360851d04e100340a02506414a0c419040070140200470c4190400900c0200470c01803c080100100070c01803c080100100070d81e86815248098200641484808b0d81b85c1544c0d02809220874190530340761904e10020870180541202804c0d01d864138400921c0601602804b0d01d864138400921c0601602804b0cc1c8601283c0821c0601202800b0d81e868154480821c0641504808b0d01b85c138400921c0601602804b0d01d864118380921c0601602804b0cc1c8601283c0821c0501202806003031066180420f0260801002006002c3106097040090150400801243106497040090140200480c01825c0f0200400800203606497055130340a02506414a10827060974480a0190400890c41925c1001c05008012031064970400900c0200480c01825c0f020030080020300609703c080100100080c41903c8e024054100200490c4190408e024050080120360851d0408e0340a02506414a0e41a03c8e0280641002203106410238070140200480c4190408e024030080120300600f238080100100080c4190400821c054100200490d819055130340a0248821d06414b0d821474100340a0248821d06414b0d81a05512020870190400890c4190400921c030080120300)))))) else (if j<27 then (if j<22 then (if j<20 then (if j<19 then (0x138460fc2f0ac2305c1303c0b003442856128420fc3309c2305c1302c0700343206c180440f02c080140400c02000c0c4190601003c09020050100200400303106498040070140200480c4190408f01c05008012032064970440b4280501003408a0c41925c10025080140200490c41925c10024054100200490d81925c150340a025084190228340649704d120350a01805411022c3106497040070140200480c41925c10024030080120300609703c0800c0200080c01825c0f0200400400203206d1a0408e02d0a0140400d022c310641023809420050080124310641023809015040080124360851a0408e0340a02508419022c340751a0408e0350a01805411022c3106410238070140200480c4190408e024030080120300600f238080100100080c4190400921c054100200490d819460152500d02809220874190230360851a0410f0340a0248821d06408c0c4190400921c030080120300600f020870100100080c419040070140200470c419040070140200470c81925c1102c0501003203106497040090140200480c41925c1002405008012036064970540d028091c340649704c0d018051c3106497040070140200480c41925c100240300801203206c102380b0140400c80c4190408e0240500801203106410238090140200480d8210408e0340a02470d01d0408e0340601470c4190408e01c05008012031064102380900c0200480c4190400921c05008012036064152500d22c0a0248821ca0d82127c100348b02809220872831064100248700c0200480cc1825c124440c42c064140440cb10827060974400a4240641402404b0e41a4640f2380a4240641402404b0d81a464154400821c0641402404b0981f06c1906017054130400d028090180500801403206c190441002c090140400c02004c0c01803c08010020040020300600f02003008001c310641002403008011c32060970440b4280501003408a0cc1825c120310a0180440890c41925c1001c05008012031064970400900c0200480c01825c0f020030080020300609703c080100100080cc1c4680f2380c4280601102283106410238070140200480c4190408e024030080120300600f238080100100080c01803c0821c040040020300600f0200420c0100080cc180488f03088018042088028300600f02003008001c32060970440b0140400c80cc1825c120300601070c01825c0f020030080020330700f2380c018041c330601223c0c2200601082200a0d81925c154500d42c0a0250841cb0d01925c134440d42c060150440cb108270609743c0a4200641002400b0d82147c102380d42c0a0250841cb0d01d46c102380d42c060150440cb0cc1a4601243c0a4200420c02400b0c81b46411440090140400d02404b0cc1c46412440098200501083409013033) else (0x601123c0a220030088028340689804c8f0288801404008802c310a11905494048110408f238a0c4b02bc28469190549404c110408f238d0d821464102380b02809220872836085190408e0340b02809220872c3206d190408e02c05010032434075190408e0340b01805010032c3106410238090140200480c4190408e0240500801203106410024870140200480c4190400921c0500801201b05c1102c05010031c43308c10fcbe0f43b0e8b92e1364d131094220781a0661584e10543a0a0a6054120441023c8e8360c82e0a824e0e8b98d82829ca60549404c110408f23a0d82a09403a0a0a6054120441023c8e8360c82e068160480d00e8b98d02829ca60549404c110408f23a0d81a05403a8c42829815250120441023c8e2c3a2e6310a0a729815250130441023c8e343a2e4b80a0a7298190549404c110408f238e0e82829815048110408f23a0d8320b81a0581203403a2e6340a0a729815250130441023c8e8360681500e82829815048110408f23a0d82a0981a0580a01403a2e6310a0a729815250130441023c8e8360a826068160280540c81b0408e02c05010032034074102380d018051c32068980448f0288800c02200a0d01a2601323c0a2200501002200b0c42829815250120441023c8e28312c0af0a0a729815250130441023c8e34360849f0408e02c0a0248821ca0d82127c102380d02c0a0248821cb0c81b0408e02c050100320340741b0408e0340b01805010032c3106410238090140200480c4190408e0240500801203106410024870140200480c4190400921c0500801203a0e6360a0270981504c120400e8360a824e0e8280841b068192609785a1584e1284610383a0a02127c1d06c1a0649825e1584e10343206c102380b0140400c80d01d0408e0340601470d82127c102380b028092208728360849f0408e0340b02809220872c3206c102380b0140400c80d01d06c102380d02c060140400cb0c4190408e02405008012031064102380901402004810c3a0a02106c1a0649825e168561384a11840f10c3a0a02127c1d06c1a0649825e1584e10383206c102380b0140400c80d01d0408e0340601470d82127c102380b028092208728360849f0408e0340b02809220872c3206c102380b0140400c80d01d06c102380d02c060140400cb0c4190408e0240500801203106410238090140200481104285a1384a1183f0dc330bc1b05c130338431081a8561384a1083f0dc2b09c1b05c0b013c4306a1584e1284610c370ac2706c1702c04e1082006a1684e128460fc330ac2306c1302c00f1082006a1584a1083f0cc2b08c1b04c0b00384610c250781a85a1584e1284610c3706c14e114420901e85a1384a1183f0cc1b0430420881e06a1584a1083f0ac1b022c438561284610c2f0ac2705c1303c0b01344285a)) else (if j<21 then (0x80c4190408e0240500801203206e190440b0140400c80c81b0461002c050100320348c41d864138400d02c090180500e02804e0c81b8681102c050100380890c81b8681102c0a0140400e022a31866100340b80a011c330ca1ac60120470f0300b80b002c330c81c868120440c02c0a0180400e0236318661002e0280460ca1ac6011c3c0b80b002231866100340c80a011e31866100360280468c6198400d80a011a31866100340c80a011c338c61a8671804a10c3c0c80a01c00c8ea3186a198400c80a012231867188430f03202807002432064970440b0140400c80d01925c130340601470c81b0408e02c05010032034074102380d018051c32068980448f0288800c02200a0d01a2601323c0a2200501002200b0c42829815250120441023c8e28312c0af0a0a729815250130441023c8e3432064970440b0140400c80d01925c130440d02c060140400cb0c81b0408e02c050100320340741b0408e0340b01805010032c3106497040090140200480c41925c100240500801203106410238090140200480c4190408e0240500801203106410438090140200480c4190400e0240500801203106410024870140200480d0310741904c1002c8701805008013032064970451002c050100324340649704d100340601480c81a2601123c0a220030088028340689804c8f0288801404008802c36064970551002c0a0248821ca0d81925c154400d02c0a0248821cb0c81925c114400b0140400c90d01925c134400d02c060140400cb0c41925c100240500801203106497040090140200480c4190400921c0500801203106410024870140200480c81925c1102c050100320340649704c0d018051c32068980448f0288800c02200a0d01a2601323c0a2200501002200b0d81925c152500b0280922087283606497054940340b02809220872c32064970440b0140400c80d01925c130440d02c060140400cb0c41925c100240500801203106497040090140200480c4190400921c05008012031064100248701402004805c154400d028094190540901281905c1002405008011c3106410024870140200480d0310741904c1002c870180500801303a0a02127c1d06c1a0649825e1584e10343a08519054120441023c8e8360c82e0a824e0e8220851a46415250130441023c8e8360a824f0e81b46415048110408f23a0d8320b81a0581203403a0781d469190549404c110408f23a0d81a053c3a0a11905494048110408f238a0e8b98c428469190549404c110408f238d0e81b46415048110408f23a0d8320b81a0581203403a0781d469190549404c110408f23a0d81a053c3a06415048110408f23a0d82a0981a0580a013c3a068190549404c110408f23a0d82a0981a0580a01443206d190408e02c05010032434075190408e0340601480c81a2) else (0xa0649825c1504c102c430a0210741a0649825c150340a024c0e8b90d82808821054130408f2380d0280938340c81d06d1904c11440090180501003409013c3206d19045100240501003409012c430a0210741a0649825c1303406014c0e8b90d0280781d054130408f2380d0180538360841d054130340a0248821c06014c0e8b90c42829ca60549404c110408f238d0e8b92e028068190549404c110408f238d0d0330741c4641304910026080180501102404f0cc1cc6012c3e080180501102c00b0f0330781c4681202a08018050110230330731804b0f8200501101c00a10c280841d0681926097054130400d028090180500801483a2e4310a01a0641504c1023c8e0340a024060140200520e831068190400a024060140400801303f0f43a2e4b80d8340c42d0ac2805413040e0e82d0ac2829ca6094220841e0741a0641504c10403608519055100340c028098200540901343f0d822468150340c0280982006408c0c81925c1102c0501003203206c102380b0140400c80c42829815250120441023c8e28312c0af0a0a729815250130441023c8e3436064970549402c0a0248821ca0d81925c152500d02c0a0248821cb0d82127c102380b028092208728360849f0408e0340b02809220872c330701a048110300a0180501003008c0e831068980400a0240601402004b2e4310681923c0a0240601402004b2f8b52801e068942208701802283a0c41a064102208701805008012c340649704c0d018051c34074102380d018051c36064156500d028096218724360859f0400d028096218724b5064944400d2208741905409012cb527d190400d2208741905409012c36064154400d0280941905409012c36085190400d0280941905409012c340751904d100240601502404a0c419040090140200470d01d86413840090180580a01283206e1904610024050100380a012c3206c1102c090140400c80c4190400941c0500801203106410025070140200480c4190400901c050080120310641002405008011c36064154500d42c0a0250841ca0d82147c100350b0280942107283206e190440b4240501003243206c118400b424050100324340c81d06e1904c1184009018050100380a013c3206e1a0440a2200501003808a0c81925c1102d090140400c90d01925c130350901805203206c102380b42405010032434074102380d4240601480c81a2601123c0a220030088028340689804c8f0288801404008802c310a121054120441023c8e4350c42d0a424e0c4b02bc28489210549404c110408f2390d429094032064970440b424050100324340649704c110340b424060140400cc0c81b0408e02d090140400c90d01d06c102380d02d090180501003303106497040090140200480c41925c1002405008012031064102380901402004))) else (if j<24 then (if j<23 then (0x1a054130408f02806008b0d01b064130400d0240601402004b0d01d064110400d0240601402004b0d01d04c0d21c0601470d01b064134440d42c060150440cb0d01d46c110400d42c060150440cb0d01d064130400d21c0601402004b0d8320841b054110340a0258861c060140400cf0d89f064150400d02809621870180500801383608419250100340a0258861c0601402004e0c419040870140200472d49f064940400d2208701805008013031064100240540c0200480d01b064130400d024060150440c02004d0c419040090150300801203407419044100340901805411030080134340761904e1002487018054110380a0134310641002487015030080124340741904c1002c87018054110300801343a0681926097054130410d4290941905409013c3606497055100340a0250641502404c0d821464102380d0280941905409013032064114400b4240501003409012c3206d190400b4240501003409012c3206d19045100240501003409012c340751904d100240601403409012c310a11a46415250130441023c8e4350a425064150240520e81a06415250130441023c8e4350a425064150240510d01925c134400d4240601502404b0d01d464102380d4240601502404b0c42846919054130410d429094190540901383a06819054130410d42909419054090134310a119054120441023c8e4350a425064150240500c4b02bc28469190549404c110408f2390d4290941905409015036064970551002c0a0248821d0641502404e0d81925c154400d02c0a0248821d0641502404f0d821464102380b028092208741905409013836085190408e0340b028092208741905409013c32064970451002d090140400d02404c0d01925c134400d02d090180500d02404d0c81b464102380b4240501003409013034075190408e0340b424060140340901343106497040090140200480c4190408e02405008012031064100240500c02004810c3a2e4360d0310a0210741a0641504c100340a024060140200551102908c1d0701b0681905813048110340c02c060140400d310c280841d06819054130400d02809018050080140c72b0252809f0781d068192500d2208734430c42827c1d06819250130400d220870180500801443b0a41b05813048110400d0300b01805010033c3a0c42806819054130400d0280901805008013cbe0f4b52b0252809f250130400d22087343a0c42806819250130400d2208701805008013c3106618040090140200480e83106a180400a0240601402004b0c4190420f024050080122390c41a0660f0280901805008012c3106410026080140200480e831068190400a8200601402004b0c419042070140200470c81b0641102c0501003203206c110400b0140400c80c81b0440b024050100320430a0210741) else (0x150481003d0c42508415044090140100e418058130440f42d0a4210541103409003839060150481003d0c425084150440901400e0e53009c18058130440f42d0a42105411034090040394c027060150481003d0c42508415044090140100c01803c08010024040020300600f020040090100080c01803c08010024040020310601043c094200541002005002c310651803c094200541002005002c31065180410f0200541002005002c31065180410f0250801002005002c300600f020040080100080c4190400921c050080120340c41d064130400b21c0601402004c0cc1a4601243c0a420040090028340691804d0f0290801402400a0c01803c08011030080020320601143c0b4200501003409002c3206d1803c0b4200501003409002c32069180450f0290800c02400a0c81925c1102d0a0140400d0228340649704c0d4280601502243206d1a0408e02d0a0140400d022c340751a0408e0350a01805408a0c42846815048110408f2390c429064110238312c0af0a11a0549404c110408f2390a419023c36064970551202c0a0248821d0641102343606497054940340b02809220874190234360851a0408e02c0a0248821d064110234360851a0408e0340b0280922087419023432064970440b4280501003408a0d01925c130440d02d0a0180500d02303206d1a0408e02d0a0140400d022c340751a0408e0340b4280601403408c0c41925c10024054100200490c41925c100240500801203106410238090150400801243106410238090140200480c4190400921c054100200490c4190400921c050080120300600f0200400c0200080c81925c1102c050100320340649704c0d018051c3206c102380b0140400c80d01d0408e0340601470c42829815250120441023c8e28312c0af0a0a729815250130441023c8e3436064970549402c0a0248821ca0d81925c152500d02c0a0248821cb0d82127c102380b028092208728360849f0408e0340b02809220872c32064970440b0140400c80d01925c130440d02c060140400cb0c81b0408e02c050100320340741b0408e0340b01805010032c3106497040090140200480c41925c100240500801203106410238090140200480c4190408e0240500801203106410024870140200480c4190400921c050080120310641002404008011c3a2e4310a01504c101c3a0a01a0641504c101c430a0210741a0641504c1024340761904e10025080180580a012c3d0d01e868130290801805808a2d49f064940348821c72d49f250100348821c71102908c1d0701b0681904c0d01805303b0a41d05813048110400d018052c3708c1d058130340c02c0a02406014c31cac094a027c1e0741a064150340a024d2f83d0d8ac094220849404c100340a024d10c2829c210741a0649802806008b0e8b90a)) else (if j<25 then (0x470e418058130440f2390b429084150440d02400f0e418054120400f2390c425084150440901400f0e53209ca606c1604c1103c8e4350c42d064150440d10e53109ca6064150481003c8e4350a425064150240510e53009ca60601604c1103c8e4310a421064110240110e53009ca6060150481003c8e4310a421064110240110e4272981a054120400f2390a41902303a4c42829819054120441023c8e42d0a4250541103409014c394c02729818058130440f2390b429084150440d0240120e53009ca6060150481003c8e43109421054110240500483a06819050130408f23a0b8260881e068160280500e418058130440f23a0b82a088160480e02800f0e418054120400f23a0c826088160480a01800f0e81805c1504c108360a8260681602804d0e81a0641404c1082e098220781a0580a0138390601604c1103e0b82a088160480e02800e0e418054120400f8320982205812028060038310641001c05008011c300600f02003008001c300600f02004004001c310641001c05008011c300600f02003008001c300600f02004004001c3a2e6310a0a729819050130408f23a0b8260881e068160280540e63009ca60601604c1103c8e82e0a822058120380a0048398c02729818054120400f23a0c826088160480a0180120ea310a019050130420b8260881e0681602804f0e63009c18058130440f82e0a822058120380a0040398c027060150481003e0c826088160480a0180100c419040070140200470c01803c0800c0200070c01803c080100100070c419040070140200470c01803c0800c0200070c01803c080100100070c41905c10024050080120390601604c1103d0b429084150440d02400e0e418054120400f43109421054110240500383b4c82909c1b058130481103d0d4310b4190541103443a0e5310a0270641504c1003d0d42909419054090144394c0270601203d0c42908419044090034394c0270601203d0c429084190440900343a4c42806415048110410b429094150440d0240500e53009c18058130440f42d0a42105411034090040394c027060150481003d0c42508415044090140100c419038090140200470c419038090140200470c419038090140200470c419038090140200470c419038090140200470c419038090140200470c419038090140200470c417040090140200470c419040070140200470c01803c0800c0200070c01803c080100100070c417040090140200470c419040070140200470c01803c0800c0200070c01803c080100100070c417040090140200470c419040070140200470c01803c0800c0200070c01803c080100100070e418058130440f42d0a4210541103409003839060150481003d0c425084150440901400e0e53009c18058130440f42d0a42105411034090040394c027060) else (if j<26 then (0x25c1002405008011c1925c1002405008011c1925c1002405008011c17040090140200460e418058130440f82e0a822058120380a0038390601604c1103e0b82a088160480e02800e0c01803c080100100070c01803c0800c0200070c01803c0800c0200070c419040070140200470981f06c1906017054130400d02809018050080140300600f02003008001c300600f02003008001c398c0270601604c1103e0b82a088160480e0280100e63009c18058130440f82e0a822058120380a0040300600f02004008010008064970440b0140400c70d01925c13034060147064970440b0140400c7060970440b0140400c705c1102c0501003183b06d1905413048114420b82a0981a05812033c3d0781d469190549404d108360a82606814e0e819460150481043e0c82a098160480a013839060150481003e0c826088160480a01800e0fd3a08821469190581525012045108360c82e0a82510fc25088214691905815250134420d82a09383a068194601504c1043e0d82a0981a0580a013c39060150481003e0c826088160480a01800e0c01803c0800c0200070c81a4601143c0a420030090028310640e02405008011c310641001c05008011c300600f02004004001c33071180490f0200501102405002c31065180410f0250801002005002c310640e02405008011c310641001c05008011c300600f02004004001c36081180550f030090200440901400c0d01a4601343c0a4200500c02400b0c4194601043c09420050100200500303a06415048110410b429094150440d02404e0e9310a019054120441042d0a425054110340901401925c130340601460c81a4601143c0a420030090028310641001c05008011c300600f02004004001c33071180490f0200501102405002c31065180410f0250801002005002c310640e02405008011c310641001c05008011c300600f02004004001c36081180550f030090200440901400c0d01a4601343c0a4200500c02400b0c4194601043c09420050100200500303d8d02b4a01d0549404d108360a82606814e0ea310a127064150481043e0c82a098160480a0140398c027060150481003e0c826088160480a0180100fe360b528084160549404d108360a824d0e9398c42849c19054130410f8360a826068160280510e63009c18054120400f8320982205812028060040300600f0200400c0200080e418054120400f832098220581202806003839060150481003e0c826088160480a01800e0c417040090140200470c01803c080100100070c01803c080100100070c01803c080100100070c01803c080100100070e63009c18054120400f8320982205812028060040398c027060150481003e0c826088160480a0180100c41905c100240500801203106410024070140200480c417040090140200) else (0x51003502404a0dd1965c160340c02c70dc234418e0340c02c70c93106d190451002c090140400d02404d0cd1a6601263c0b409802032465970440b0140400c80c81b4418e02c050100321314a1a6058124418f63884c5194400c22d0240470d91a054940308b40870c91965c1102c0501003203206d106380b0140400c84c51965d100350240474c5194418e0350240470c4170408f024050080120310641023c070140200480c417040090140200470c419040070140200470c01803c0800c0200070c01803c080100100070c417040090140200470c419040070140200470c417040090140200470c419040070140200470c4190400e0240500801203206c180440f02c080140400c02000c0c4190601003c0902005010020040030310640f238090140200480c4190408e0240500801203106410238090140200480c419038090140200470c01803c080100100070c8170449002c050100320300600f02003008001c3205c1102c05010031c300600f02003008001c310641001c05008011c300600f02003008001c3205c1102c05010031c300600f02003008001c300600f020040080100080c81b0408e02c05010032034074102380d018051c3206c102380b0140400c80c81b03c8e02c050100320300600f02003008001c32069180450f0290800c02400a0c417040090140200470c419040070140200470c01803c080100100070cc1c4601243c080140440901400b0c4194601043c094200400801400b0c417040090140200470c419040070140200470c01803c080100100070d8204601543c0c02408011024050030340691804d0f0290801403009002c31065180410f025080140400801400c0d01d0408e0340601470c81a4601143c0a4200300900283105c1002405008011c310641001c05008011c300600f02004004001c33071180490f0200501102405002c31065180410f0250801002005002c3105c1002405008011c310641001c05008011c300600f02004004001c36081180550f030090200440901400c0d01a4601343c0a4200500c02400b0c4194601043c0942005010020050030300600f0200400c0200080c419038090140200470c417040090140200470c01803c080100100070c417040090140200470c01803c080100100070c417040090140200470c01803c080100100070c417040090140200470c01803c080100100070c4190400e0240500801203106410024070140200480609703c080100200070c417040090140200470c4192601001c050080120310641001c05008011c300600f02003008001c300600f02004004001c310641001c05008011c310641001c05008011c3206c170440b0140400c80c41905c100240500801203206c180440f02c080140400c02000c0c4190601003c090200501002004003018))))) else (if j<31 then (if j<29 then (if j<28 then (0xd0f0290801403009002c31065180410f025080140400801400c4e9314a1a6058124418f63890d01d04c0921c0601470d01d864138400921c0601602804b0fc36468150310219314651002d0240460d01d86413840090180580a0129430c92808d1a4659865c1604c120440d0300b01805010034d3a0c92806c160491063d8e0340c02c060140400d050d314a02346919661974400d40901313a4c528464160491063d8e03502404c124370b82509023469190580d0300b30400f13a0dc2e0942408c16049100340c02ce0ce310721904a100308b024050108380a0138348c41b864138400d22c09018052108380a013c348c41d864118400d22c09018052108380a013c328c41b864118400b024050100380a01343607e17056100348b028092208701602804e0d821864148380d22c0a0248821c0580a013836082180560f0308b0240821c0480a01800e0d81f85c158400d0280901602804b0d821864148380d0280901602804b0d8208601583c0c024080120280600313a4c425469194400d0300b409012c3c0cc24468120300b4088110320a4230741c06d1a4641604c120440d0300b0180501003503b0c82906c1604c12045100340c02c060140400d00c81b8681102c0a0140400e022832069180450f0290800c02400a0c417040090140200470c419038090140200470c01803c080100100070cc3286a9804811a3c0c02e02a00b0c4194601043c094200400801400b0c417040090140200470c419038090140200470c01803c080100100070cc320721a048110300b0280601003808d0d01a4601343c0a4200500c02400b0c4194601043c09420050100200500303206c1102c05010031c34074130340b018051c3286a980468f02e02a00812c400f13a6e5b80dc334c42e0a92805812440f90c368a02386a19a6297058150340c02c0a024f8e8368a021058128428fa380d0300b02809383206d19045100240501003409012c36086190549402c0a0248821ca0d821864152500d02c0a0248821cb0d82127c158400b028092208728360849f056100340b02809220872c33071180490f0200501102405002c368c421864158400b028092208701602804e120360b423088212809f86a19058150340c02c0a02511202d09423088212809f86a190540d02809383f0f0360b422084160549404a100340c02c0a02500fc360b4250882105815252100340a024d4e5300811843c0c0280801102400b0d8204601543c0c02408011024050030368c421864158400d02c0a0240580a013436866970549402c0a0248821ca0d82127e10a380b02809220872a318661002e028046110320a4230741c06d1a4641604c120440d0300b0180501003503b0c82906c1604c12045100340c02c060140400d050d314a025469194400d40901293a4c5280951a46) else (0xc08010020040020340691804d0f0290801404009002c36068156510861c0600880c41704009220050080120310640e024880140200480c417040090140200470c419038090140200470c01803c080100100070c417040090140200470c419038090140200470c417040090140200470c419038090140200470c4190400901c05008012031064180400f024080140400801000c0d83108419054100340a0240601402004d0c4190400821c050080120310641001c05008011c300600f02004004001c3205c1102c890140400c80c01803c0800c0200070c8170440b0140400c70c01803c0800c0200070c417040090140200470c419038090140200470d01d04c0b21c0601470c8170440b0140400c70c01803c0800c0200070981f06c1906017054130400d028090180500801403809819050110400f0380d0280901805008013c310641002405008011c348c41d864138400d0240601602804c0c419040090140200470c4190400901402004710c310a0210741a0641504c100340a024060140200510e8310a01a0641504c100340a0240601402004f0e831068190400a0240601402004b0c01803c08010020040020310641002405008011c360681525009018021c360c82106c150440b028092208701805010033c3708d190580d0300b1c3708c164400d0300b1c3206c1102c090140400c80dc3308d1a058120340c02d02283206d190440b0140400c80c81b0451002c0501003203206c11024870140400c80d01d04c0921c06014750d3a4a023469196619705812440b0c81b464114400921c0501003409013033071180490f020870140440901400c0d8204601543c0c22c090208701102400d0d8204601543c0c22c09020870110240500383206d190440b0140400c80c81b0451002c05010032131465100350240464c5194400d4090119430dd2808d1a4659865c160340c02cc4e8374a023058124418f6380d0300b30330721904a10025080140420e02804c0d01b8641384009018052108380a0130340761904610024060148420e02804c0c81b86411840090140400e02804b0c81b464114400921c050100340901303406e1704e10024870180580a012c34076190460e024870180580a012c330721804a0f020870140480a01800c4c5194400b40901183406e1704e100240601602804a0d01d86411838090180580a0128330721804a0f0200501202806002c33469980498f0300b4098025430c92808d1a4659865c1604c120440d0300b01805010034d3a0c92806c160491063d8e0340c02c060140400d00c81a4601143c0a4200300900283105c1002405008011c310640e02405008011c300600f02004004001c31065180410f0250801002005002c3105c1002405008011c310640e02405008011c300600f02004004001c340691804)) else (if j<30 then (0xc0200070c41704009014840080120310640e024052100200480c419040070148400801203105c1002405008011c310640e02405008011c310641001c05008011c3205c1102c05010031c3206c180440f02c080140400c02000c0c417040090140200470c419038090140200470c419040070140200470c417040090140200470c419038090140200470c419040070140200470cc1c064120400c0240501002004b0cc1c068122440c0280501083008b0dc23084160540d0300b028092831065180400901402004850927069180280600874e41a43c0a01802193547c19450100350841c0601402004c0c41904009010830080120310641002403008011c3206c190441002c090140400c02004c0cc1c064120400c02405010830080130300600f02003008001c3206899044900288900c02204a0c81a4601143c0a4200300881400b0d01a4601343c0a42005010022050030340691804d0f029080140300881400c0c4194601043c0942005010020050030310641002405008011c340751904d100240601502404a0c41946010024050080120310641002405008011c340751904d100240601502404a0c4190410f024050080120310641002405008011c300600f02004004001c310641002405008011c310641002405008011cb50d09f0749404c0d22087018052c310641021c05008011c32066170440b0140400c80c81a8601183c0a8200300a002831065180410f025080108300801400c0c41945c100240520c0200490c4190410e0240520c0200490d920064150400d42187018050080130364801a055940350861c06008a0c8170440b0140400c70c417040090140200470c419038090140200472d43427c1d250130348821c06014b0d01d86413840870180580a0128330701a0480c0280601404008a0c81b064110400b02405010030080130340741303487018051c430a0210741a06518054130400d028090180500801454249c220781a0651802806008a0e9390c42806819054130410f0340a024060140200510fc3d4e5270881e0681504c1043c0a01802382607c1b0641805c1604c120440d0300b0180501003442607c1b0641805c1504c100340a024060140200500e026064140441003c0e0340a0240601402004f2d49f2500d2208718b58c49f864948400d2208701602804c0c01803c080100300800203206c1a0440b0280501003008a0c81a4601143c0a420030090029394c01a4610f029080180501002400c1182b0841e0751a4641504c0d028090180538430a0210741a06518054130400d02809018050080144430a0210741a0641504c100340a024060140200500f4340ac1e0741504d100340a02406014d0e9390c42806819054130410f0340a024060140200510e8310a01a0641504c100340a0240601402004f0c01803) else (0x19250130420da2287383a068194601504c120410f8360a826068160280504e4220781a4601504c120410f82a06808d0e81a0649404c1083688a1e0681602804d06517040090140200470c41945c100240500801203a06415048110410b429094150440d02404e0e81a0641504c104350a4250641502404d06497040090140200470c41925c10024050080120310641021c05008011c3a0681926097054130410d4290941905409013c3a4c42829ca60641504c104350a425064150240500d01d064130340601470e81a0649825c1504c104350a4250641502404f0e9310a0a729819054130410d429094190540901403a068190549404c110408f2390d429094190540901443a2e5310a0a7298190549404c110408f2390d42909419054090154310641021c05008011c430a0210741a0649825c1504c102c3a0b42b0a0a72981504c1024be0f6b52b02b0a09f250130420da2287343a4e6310a1270641504c120410f8360a826068160280520fc3d4e42d0ad270681504c120410f82a06808f0ea310a019250130420da228781a0580a0138430a0210741a0649825c1504c102c430a0210741a0649825c150340a024c10c3a0b42b0a0a729825088210781d068190541304111202d09422084a027c1e0741a064150340a024f0e8b92e028068190549404c110408f238d10c3f0f43a2e4b84d9344c428094220841e0741a0641504c105034064130340601461202d094220842007c1e0741a064150340a024f0c419040090140200470c419040090140200470ec1b4641504c120451082e0a826068160480cf0ed3a06d190581504c12045108360c82e068160480d1064970549402c0a0248821c90d81925c152500d02c0a0248821cb0e8394c42809c1504c1003d0d429094190540901403f0f03a0e42d0a82809c1a054130400f4290640900e81a0649825c15250130441023c8e303a2e6360a0a7298210549404c110408f23a0d82a09443f0f6360b42b0a02105815250108360a824e0ec2909c1604c120440f4350c42d064150440cf0f1330a8270481103d0c41904283a4c4280641504c104350a4250641502404e0c42829815250120441023c8e28312c0af0a0a729815250130441023c8e343a0a0a605494048110408f238a0e8b92e02829ca60549404c110408f238d0e8280849f0741b068192609785613840d10c3a0a02127c1d06c1a0649825e1584e1038300600f02004004001c3205c1102c8a0140400c82243205c1102c05010031c3105c1002405008011c310640e02405008011c310641001c05008011c31064180400f024080140400801000c0c8170440b0140400c70c8170440b0140400c70981f06c1906017054130400d0280901805008014032068980448f0288800c02200a0d01a2601323c0a2200501002200b0c01803c080))) else (if j<33 then (if j<32 then (0x11c33071180490f0200501102405002c31065180410f0250801002005002c36081180550f030090200440901400c0c4194601043c0942005010020050031394c01a4610f0290801802400a4e5300691843c0a420060090029394c01a4610f0290801802400a0c4198601083c098200400801800b0c419040870140200470c4198601083c0982005010020060030310641021c05008011c31065180410f0250801002005002d4249c220781a4600a01802243f0f53949c220781a0541343c0a0180234340691804d0f0290801402400a0c419040090140200470c419040090140200470fc360881e068150280902006008b0fc360891a0540c028080190228340761904e1021c0601602804a0d01d86413840870180580a01283106410025070140200482d49f064940348821c72d49f250100348821c70c4190400941c050080120c72b0252809f0781d068192500d2208734be0f4b52b0252809f250130400d22087343106410024870140200480c4190400921c0500801203206c1102c090140400c80c81b86411840090140400e02804b0c419040870140200470d01d86413840090180580a0128340741303487018051d31465100340c409011d3a4c51a465100310240480c81b0440b0140400c70c81b864118400b024050100380a0130368c421864158400d0280901602804c0d2310761904e10034870180580a0130340761904e1002c0601602804a0c419040090140200470c419040090140200470c419040090140200470c419040090140200470d01d04c8701805183f0f03a0e42809c220781a054130481003c0a0180244310641002405008011c3106410438090140200480c4190410e0240500801203106410238090140200480c4190408e024050080120310641021c05008011c34074130400d018051c310641021c05008011c3a2e4360a0220841504c1023c8e0340a024e0e8b90c42829ca60549404c1023c8e303a2e4b80a01a06415250130408f238c0fc3d0e8b92e0360d0310b42b0a01504c10383a0b42b0a0a729825088210781d068190541304100fc3d0d82d0942208415250130400d028093834074100340601460fc3d0d82d0942208415050130400d0280938310641002405008011c310641002405008011c360849f0408e02c0a0248821ca0d82127c102380d02c0a0248821cb0e418054120400f4310942105411024050038394c027060150481003d0c4250841504409014010108270881e068190600a0180228390601604c1103d0b429084150440d02400e0e53009c18058130440f42d0a42105411034090040450a8240781c06c1a0601203006010c0c419040090140200470ec1b0641605413048110410d4310b4190541103403b4c8290a01b0581504c12044104350c42d064150440d22f8252809f0781d068) else (0x1003c8e028060080124390681003c8e0280600a00243f0f03a0e4b80c41040880a027298220781a0641040890fc22054940400a02502203c07813048910420f01805408a0d81e468150348b02809820060150230302bc2729815250122441003c8e408c0c0af4791c0540f2390c41905410b2c11a0408f2390a6210641102283a2c11a23d0a621064110224b02bd1a0408f2390a62106411022c3d4d02547416250138400d418a328c10e8b92e1310b4ac0ac290a0a686a1584e1040b92c01a2608f0288801a0501002200c0f5340951d0589404c118400d02d06414d0f01e04c120449083c0601504808b0d01e868130340b028898200601504808d0c0af09ca605494048910400f238b2e6360891a04c8f2380c028884190230b98d01e468152508f2390a01a05408c2e4b029d1a0549404c110408f2390a4190238b92e01a26015250130441023c8e42906408e2e4330791a0548f2380c4280681404408d2e63106a1923c8e02a0901a0500a0130b02bca72991a0549404c110408f2390a419023c302bd224801203c8e4310a425082c302bc2729815250122441003c8e2c39088120400f0380a8250224394c02d0a82809ca686a1584a1083cc0e6304691805494048910400f238b0e63009d224791a4621584a1083cb0c0af4691805494048910400f238b108c10e5300881e06818856128420fc2b06c08f328420fc3c0e8394c027856128420f30398d8272981203c8e8320a826082c398cc272981503c8e83206816042c392e0272980f23a0a81a0224398c02729815250122441003c8e2c392e0272981a06015250122441003c8e34398c4272980f23a0a8260681602804c0e63009ca603c8e82a0881a0480a0030302bc272991a05494048910400f238c0fd3608a1a0540a4220680890f13307a1a04a0a0190480890e6304680f2390a4190220394690a4190214302bd1a03c8e4290640880e6360891a0481003c0a82106408b0e6330791a0541003d0a01a04408b0e63009d1a054120400f2390a4190230392e01a860150481003c8e42906408c0e5300811803c0c0280841102400b0f5340951d0581504e1003506283f8d82246815029061c3c8cc1e468130490a01880e5300691803c0a4200641002400b8cc1e46a120340c0280640890e63006a180400f02a0801a04008b0c0af09d1a054120400f2390a41902303906a0f0280600864e42706a1843c0a01802203f8d81a0540a8200600880f23306812028068100220b92c01a2608f0200621002804802cb92c01a2608f022070188400a01200c0ea360891a04c100288841902283a2cc1e468150410a01884408a2e63106a1923c8e0290801a0500a0130b98d8224689223c8e02a0942106408c2e63106a1923c8e0220701a0500a0130340741a04c0d028060140224310641002405008)) else (if j<34 then (0x1200c0ea3106a190400881c0681402804b0e41a0540f02a0801802203f0681543c0a018021c3c0681243c0a018021c3f0881543c0a8240800880f01e0490f01a0501002203906a1083c0a018021c3a0681002a08018021c3a068120400a8240681002243f088150410f02a0982002243c4e41e068120410f0280681604008c0e41a04c0f0280600900203f068154410f0280600880f01a04c124410f0280600890f01e04c1243c060160400890e81a0408f0280600801203a0681023c0a0180200488d82246a150340c0280640890fe36096210581504d100360a2a360891a8540d0300a22006408a0f2330791a0491043c0a8200681102303a8c41a8641043c0a82406810022c3d0d025074134400d82406014a0f41e04c1223c060160221394c0204610f0300a02004409002c3f8d822468154410f8300a82006408c4e5300691843c0a42006814040090031394c01a4610f0290801a050100280500343a4e63106a190410f02a0901a05008c0d01e868130340c0288801805808b0f01e04a0f018050110220330791a0480c02a0801805011022c3d0d025074134400d02e09018052c390801503c0c0280840080f436094210549404e100340b02809414d0fc220560f028090210220b98c41a8648f2380881c0681402804c0ea3106a190400881c0681402804b0e4220481003c0a82070e4200540f0300a02100203f088150400f02a0840880e41a04c0f028060090020390681003c0a018028050024394c22706a0f4290640888e4270690a4190218428e4272981883d0a4190224392e0272981a03d0a4190226390b42a0a0270690a4190224428e4270881e068190620f42906408c0fe360b5270681543e0a81a02283c8cc2a49c1a0490f82a06808a0e63009c1803e0c82a0881202800b0fe360b5270681543e0a8260881a02303c8cc2a49c1a0490f82a0681604808c0e63009c180480f82a0881a0480a0030390881203c0a022021c304680f2390a4190240080c11a03d0a4190240070c0af4691803c8e42908419044090030390c01a02806008001c390680f02806008001c390680f02806008001c390881203c8e0280840880e41e0540f2380601102203909c150481003c8e40880e41a054120400f2390220390680f2380a0180280480e41a03c8e0280600800203f088152500f0280840880c0af09ca605494048910400f2390230390a01504c1080860e81a0541304202183a088130400a026021c3a0781504006016021c314680f2390a4190240480c51a0410a4190240470c0af4691903c8e42909419054090130390c41a02806008011c3a0681002806008011c3a0681002806008011c3a0681002806008011c39088120400f2380a025022439078150400f2380601502243909c150481003c8e40880e41a054120400f239022039068) else (if j<35 then (0x22c0a02006011022c3f088152500a0240840880f4360942105815250138400d02809414d4e436080152510f0300a0240881302303f0d822080152510f0300a0240881b02343d0d825084160549404e100340b02809414e0e8390681003c0a0180240490e4220480f2380a0210220390781503c8e0180440880fc220549403c0a02102203c078122440f0180440880e4220481003c8e0280940890e427054120400f239022039068150481003c8e40880e41a0400f2380a0180280090fc3c0e8392e01003d0220390a027298220781a0400f42906408c0f436094210549404c100340a02505303f088152501003c0a0250224390681003c0a0180280080e53009c1803d0a4190240090e53009ca60600f429064090028394c0272981803d0a41902400a0e53009ca60600f2390a41902400b0b42a0a0272981a03d0220398c0270600f82a0881a02800a0fe360b41a0560a82202204209ca60881e0681803d0224394c028064104290640901243a4c427298190410a41902404a0e93109ca606010429064090128394c4272981903c8e42906409012c2d0a82809ca60681040880ea310a0190420a8220680a01283a8c4280641082a0981a0480a012c3f8d82d0681582a0982202243c4e6330a9270681243e0c82a0681604808e10827298220781a06418041022839068150481003c8e40880e4272981a054120400f2390a4190230394c5300881e0681040880fc3c0e8394c53006810408910cc10e9310b4ac0ac290a0a60681985613840f2e634ac0a72601323e0aa220681604808d0f2330a9274681243e0a8220681604303a8c42849c190410f82a0981a0480a01343d8da340ad2807416054134420d82a0981a053c3d8d02b29c1a04c1223e0a81a05808c4e636cc1274601543e0c82a0982204c08d0fe360b5274681543e0c82a0982206c08d4e634cc1274601343e0ac220681604808d0f2348cc2a49c1a04c1243e0c82a0681604808f4e631cc1274601043e0a8270881a0581202804f0e9398c42849c190410f82a0981a0580a0138392e0272981a03d0a4190224394c4272981903c8e42909419054090134394c0272981803c8e42908419044090035364cd314c1af09e1a054120400f2c3909c1a0400f4290640880e63609ca60801203c8e8320a8260830398cc272981c0540f23a0c81a05810c0e636cc027460152500f8320a82608303f8d82d09d1a0549403e0c82a09820c0f2330a827468122440f832068160430398d33009d1804c9003e0a81a05808c0f234ccc2a09c1a04c9003e0a81a05808d0e531cc0278601003d0a4250641502404d0e8394c42809c190400f42909419054090139306bc2729815250122441003c8e2c302bc2729815250122441003c8e2c392e02729815250122441003c8e2cb92c01a2608f022070188400a0) else (0x9403c0a020403c8e00901102746820541202806110a01820408e0090010390c53000840540c02a0610431083a0e41a142746820541302806100a050a0182258120320a11150300a81840480c828061112018204d0c0280610120300a81840400f2390210390400f408402a06082809ca60690214ca1083a0e42809c60e5314c10210420e4270684054128320a818504d1282a06101003c8e40848420f02908808583c0641038e427469021015029080c130480641040e53083c38e42746838300a01838490a01834540a81830e61083e02101003c8e0c3a0e4b80c1003c8e0cca0e83909e1a1496032060c9581820e42806a1003c0a0180240090e41a03c8e028060090120390681003c8e0280600a0024394c4300680a0180280080e41a0551003c0a0180280090a0270881e0691884002203a0681043c0a0180280480e81a0481043c0a0180280490fc220550f02a0900870f1390781a0490f0280681402283c0781243c0a0180440880e81a0481043c0a0180280490fc220550f0280801902203a4e41a0410f0280681402804a4e43608a1a04d0f0340c0280942206808d4e43407a1a0550f0360a01805808b2e41a0408f029880190400894e41a43c0a0180219394c12786815650132441043e0a81a023539069180559404c910410f82a06808c4e4310681943c0a0240601402004b0d01e06813221870180500894e5300691843c0a4200601002400b0f43407a1a04c1243c0d828060160230360d01e8681504c0d0300a420060160234360891a0540d0308b0280982006408c0e8b90a01a054130408f02806008b0f4340941d04c10036870180529390681043c0a018021c3f0f5394c21a054130481043e0a81a0235424e5270881e06918054130481043e0a81a023c3f0d822868156510f0340c0280942206808e8e4330791a0560f0310a0180501102303c0cc1e468122440c4280601404408c0cc1e468120308b02a08018050110230430e8b94c42d0ac280681905413040c0e8310b42b0a11a4641504c1028b90d01a04d1023c0aa200601604008c0f01e04c124410f0280601502283a0681043c0a0180200480f4360d0250841d04d100340a02406014d0f4340781a04c8f0280601402283f088154410f028090190225390c41a0641043c0a027080180581002004e0e831068190410f02809018050080132390d01a04c9083c0ac200601504008c0f0340781a04c122420f0280601504008d4e5300691843c0a4200601002400b4c12786815650132441043e0a81a02303f088152500a021021c360791a0540c)))))))
def genIndex8 (j : Nat) : Nat := if 7 ≤ j then 0 else (if j<3 then (if j<1 then (0x507afe00078000e02b78001e0007800049d378001c5e078239e00078001e91fe1537e000503ff11834023cb0b9f816681062808be496ed340600c3055360d2f80014174703bb018ca0459e000583c060bf9807c618f202f5e000005d3857e30137e0005026f4129f44510155f8001c03fb90a085c7f800041a178143a02e74436002be93ad403e2804fc1d5585c5a5d48c7d7e0007800040c5c5696f4ce7800121d978001e00078001e00078001d19778001e000301a640aa78001f12cf9769e0004818de0fb81801e00050361249ae8734c16268620e54d616cea0671a33f8117d802321dda9489b19102778ea0c780012084787edc568f8000e20b9c67ad1f63c68020be78235e0007800021c578001e00078001e0003802d8010f8399e000284a081f378001c20d2a4dac130e45d8115958225e0002065fe0004049a21f001251e000002ca11a2e0196c07df8001e00078001e00078001e0001915825d0597f5e00078001e00078001e00078000d5fbf8001e00021744d173c1763a07a343875175601f0a55a384c5e00065760000e38837e000383e2e0589054be0000470060ea7800105e5307b8a534815606567994eda187f80e9e12ba8612409d9c4c8015bf8000212778000650ff8001e00078000e5a5e85b5418778000d10b78001d4c68014be0007800001b2493bfe000501a1656a525e9a112615f0f17ca86c3619b4879cc921d858ca4e73065d94c58a309e000503d6d1bef8001e0007800160cf7800189c29126221dab812f21fe485ebe00078333e0007800100da984d7e00078001e0004d819515419783812aca06c6516ac2e8a59678001e000070a0880006500040868002000c98238240000a540829c140820214b000010b0814542024c040a5160e7030804103042420002087050a38200042480a0218c070080681000c3840008a83080c1920c003970426603440c20406080000000181400ca820234101101018100081801a11d001238500008c3811a1400206100000008380040808326240060c683840814080164400126187871a0c28606002020c0c18306184822e003180e4408700040040078282020878602007045804110003c10000500181628385062010304000020c0820d0a3c000000048a040030602200050814300023c0040e081070e0060e06081850c4000000004060e0048118400850054487220008c0800289020400202085080200209320c9011e2c1010010000020000100401810458007042c600001870300000070a0400e06000071a0c001080801b0e0408908045830c304911e0010002280800854083000480f1408288120c00000140801e0c0010e2c40000001020004085180440e1818000041800002100000404381021c0000800504221812d440c300203030104041000a002850c180810a0000f) else (if j<2 then (0x8b172f8000313a78000001890019e00070227e0002140069946d07d213c897a0d149257c8600ea0761a18d8a80670f7b01b7e000005deadc5c82e065b830778f0be1a583e95f78001e000154e3e01caa568649c48819f18df80004159884ede000783bc61a8f8001e00078001e00070529e0007800061e3f06c469c578001f13a886dc21ae481d331cccd4db603af800100b178001e0007930ac0d230115e0001176fe00a0067500db61533e000780011570f8001c09e69457e0006041fe0007800160ff7a323d485bd600e4d4d00a70054b0053c137c443fe0006855e81f8c8071810db86e6116af8000e1ad1050ac1fff8001c04878001e17b7174200d7705fb61601c6842098ba5c0a198b84922112e04e9e0006507e447ea44efe00078001e000295a0618898021e00078000418e9156d40b0714dde00078001a1a578001e00078001e000582810143f8001e0005067922033c443e00042791e00078001e0004115120314456fe0e07800165fe81109e00078001256cc0439005a78000314f8011d600ff800045a7507b3e00078001e0006982af0c6513db815ec0409e0007800169a4f8766610a78000652478000e0ae91443a03ea809ce4c8d035aa59ef815c25030d4410455f8001e00060775e00078001a1734264305d478001000cf80017135f8001b020f8000e06448681e00078001e00078001e0007800081db202f2c4def800051a27800149d4e02b34003a034fe00078178c5e1f8000114ef020c707b9845a40a65c69da1b28c314256be077fe00042368247f74398d1ce5849741f64a36469e2787ac71b70c597e0005c4abe00050318b14a451e6512478000b18b6472190bc9575581757800004ffa86ed418a78001f48541538a06ea93b7e000502a5855978001297bf01d9621078001e0001d8320867e818a211da503e21bc20243118d113c0e150396e4d0fc50803e04ae14115153f8000c055f80005539f8001e0007d52634c02c417c81a6051ce19ef8001e000658164536b07d5e0002249fe0007982910e4e8261e000583508500d96a6e0187800100ebf8001e00078001e00078001e00078001a04a78001c06f78001e0001872da18c78001e00078001e000344c1e20078001e00078390153e1e5f1b4785060de000052ec78854275de00078001e0007c513e00069796a064d05cfe0007800031ed00295e00078001e00078001e0007800065b1d860291d55468c721278001e00078001619578001e000290a3009ef8001f5f5f8001e0007a0a1e00078001002a694d9e00078001e00031661e000702842011e078814c0da35600602871de09d78001e0002170d201fb867c613e9a03de0004c57a559b7800121938c427b15e28401e0446867fe0005814d54baf03d188a4800b655cf28092f1c5347abc0d8f8000f113257d1c169) else (0x78000d5be78001510f0c52fe000403f9e0005832fa16a40456a12e5a546c45b88113d5bf645a4b57078001e00078740752cf8001e0006879fe0003839c450e244ade0001066784539953021c36157560e0980e30030b86d8050c3c7e4e4e6780014121883106016f8001e0004858e417ba066521e0982fac1b7985da613e406594099396dba19df8001e0002d6c3a160f80016108602a260c278001e0003915fc1dcf860a4996e811920bdb81772046a8257e000004e4c06188059e0007800181d5a0597e00064737616ef8097e0007800151d84467ee4ce6c5a8f19f78001e00060345e5edf8001e081e010de000002931113f8001e00069255e0000028cd44250752e495805cb6092e873161a6d45d1f1da3c30ce55c4884681fbf5446c401f03e92a0d6d58814f67045445cb80035e0004827dc07fea4bfe5c5b8155e0004028390db78000a20b78001c139f454be00078001e000581ecc09778001e0005c5d2c5eef8000412b78001404d78001e0005c51ee5fe614dfe000780011a007800120cd30713e00004432c0d0a07be407e7227f75fa84673e0006d42be00028049911e78001b1285164d25d1f8001e195a125d95e878001e1a2b947f60544049ec056f230be0004c83c7d1270358b5ee542fbe00010195952c6d57ea20ef800088d335318d02631341e10af8001a456f8513245d78001e000384f03200b816be000106ba002c10744e07271259e00002759e0002a34ba941d016ce0fdf8001e000747bde000780016039a42e005c54481fe10cf8100a86cf8001e000105a6e1be78001a0b1f8001e00078001648b554c128c8381af60f1f8001e0004a71101e66838fe09ff8000404f780000822181b415a1694ffc0f6503e5c0dde8326cdd3ec53214c5184657106382d511df295f7e000144e50810714a1e000782ad4831f8001e0007072280817800041ce096fbe0007800081328060e81e9504efe00060825e0004c2e5e0007800091cd50236f54c5c6098110092416118f8000c09578000605ff8001e00078000553778000d5f97a0f3e0004837eb11f780008823f8001417e78001e0000021e460ff8001e000702bc049b78001e00078001e00010751e00078001e00030403e00078001e0007800005e8f8001e00078001815af80008093d00c104ecf8001c94df8001c0a41800be00078001e00078001e000585854171f8001e00051732a1b3114d6f0fcf800061e33d732752d5123af11878000a17a144fc519df8000917bf8001e00078001e000284616075f8000301d195e7b18a80330804f887e58031a0165e000400f72205503b8d10d78000801ed8519e00040139649cf825be00078001e8d4c803d010f286e8614ba8011f1f1280a301420081de0007800184d1cd5c561338012dc16cf800035f37800151ed98830e1d7127c))) else (if j<5 then (if j<4 then (0x1b5561174d04c73953be0000071be00078001b100d0563e0007800045e178001a151181e3120ee822ed4207800051dff8000657b78001955df8000e1250832b20868552fb0f9780fdc1dec01d4695ff8001e000681ace1b6801a5e0000d7c7e000185aee514c8425e00078000a104e855c849a60786e146d837161387800140354046be1a76466084d588296d5ed9a0a5a084b840aa10bf800069a57838771e66169221caa073f414e2568864baf8001c0ed78001c0b5f03037192786a1d11e897f3e000693c221fa701f2b5df117b8857a244e6e82400447e0006156fb548583d5e00018527a10ef8001e00078001e000303cb60ca78001e00078000a0411c30599936458c21aa20736b4209542c713c285b8119d584ffe11e7c559283378145c1919054c21aaf80004113f8001e00068090e01740000e5b7a88298138e8378c0aafd6d26099c00f0a57af800141a5f8000d5dd696ef60baf8001ca0af80368d5a4030120b740617c0e2707ca81faf8001e0007800128cc922d748cc3808da0fcc2719e000603b12072b0431e000754c521077800131775984540d7a005fe000495f5e00078001e00078000b17c6880fe0005830fe000112ede0007019fd1a38c72ba1b9527a1410140661815fe85e560f7d0252755d225c4b01df8001e000482d064df6e3dbe0007800001910446aa14030396c15cbc5f5e00078001e5d2206fde00078000202871650b426187d3616f78001c594f800040b0f8001e0005882be18fb83ade0007800001b1f8001e0003054fe00078001e00068357c50af081fc14df8001e0000a110a609a82b10190d948de00078001e00070689e00078000609a8012325c3a830dc10308593e00078001d53da06f6a427f0126297978001a1c0f800040a6f81a9e000401f5e0005056d25b60c40020fa90591e0002274b711d78001e0004157761ca28817a1c21a355e000017bde0002c60fe0002059be00000209e00078001e0007800121ee98055e00078001409450069012a717c1e000780008832954f3e0003075a21da5451061e478001e0006231e6040f8000b15d780018815386d3f195c8534451360201e00078001e0003a6e3e0001006fe000106d16510581e601688079700142233a45d2a838be000783a1960578001e00078001c1a1f8001e00078001e00020337e00041393406c744fbe00078001e00078001e00028183e00039449b1e98a7ed2a0b9473ac5c2f4097a1fd183bea0cfe453db1d778001200b945a71136a02ce045cf800180df50057e000420c9e000381c5113b78001e00078001e0000174f31951c5f9e0005084220f8495e3e000680def1cbf8001e0005a325e499d9355e0007800084a30134de0007800080e978000a167b853de00040683e000416b54144087804458183cec15878000c81bd041be00) else (0xc2c010e60a9bc5d7e00078001a11a70305e00012829e000693afe0000451645e478001304f78001e000104bbe00078001a11ff8001e000047dee1af4c678a1b3f8001e00008673e0003164ec178f8001e00078001e0000030ae131a84266063f8001e00024311e00078001e00078001e00078001716278000482185839e000385f340b9e06347510b0066555778001e0001023f00505026d212ff8001a08b78001713f8c1fa6426903b3e00028273e00009725e0003d73fe000645cd4993b002601f878001e00078001e00058321416f88548016c54590a0feb821de000186fba0fd244a2850bd870f29ac7864a402278001e00021162849d6181fe0003c63f89d3f8001e000026c3e00078001e000301e485ab7800041c58979b85e4c458fe0ae600cf65e290231c0fb10084554678000814510366c0d19570100a260558d5e57a2acd1cc701dc354e3c75f4042f07bcc1241007655ce300d28459a4440257b8134ae1a7b008fc1f7785f585fb302dbc89b45721211f30606e1ed2006b400530517e08394439e0006038de000104b2a19c587fd805c00618e61094553e000786b781ccfd66f01df7800175da6a03e81d2cd621e0007068de00078001e00078001003270368259978001009100609e0004c6db21059c43b0097f8001e00078001801d78001e00078001e00030445d4de78001e0003c3ede000005fc40f16a76901bfc0503d4c9f8001e056322afe0005126f6186f8000e1d1a451821f7b8489910a501dee92278001e15934841e00078000e150e2782b1843044308cf304b1e0007c071e000704a5e00078001e0887800020d4a8822a1ec78001c14cd25869192917dab198f8001b156f8001e0007800080a3f8001b0b8f800160e7e4501e0007800051114073d0047da71645027176a20a83d63d4148684eb60397800105b88d5d7a1c678000a1c18857c41321c63a2006ea09b10bb8846c713e7c50c61a3c03a74962596cc80020971ca0b620148e15a2076e0425b11652105494cc0108b4725008af84516596fd6c7e0000231de00078001a12d507a7e00078001e00014548a4ed4a5b4513178086b186987a3215e48600a0f778001e0007800141c178000d61178001e0005c557e00078001e00078001e00000720999978001e0007800081d08d591307da01fb019a88323a026385a1405d2c68321d278001e0004971185ac7800071f3f800170c3f8001a980f8000213578001e00078001a09078000e5e6501c2001178000c179f8000b1cf0036e404278001e00078001a1fef800020bf7800100a7d175480742c7b3e0002a79600ded83f1e00078001e0006d097e0007800121815881be0007800101ea78001281ad85ad416af8001e000246fc88de78001c14178001e000783b7e00078001e000542f0212378001e00078000c604780)) else (if j<6 then (0x247e00078001e00078001e00078001e00078001e00078000e0e56e5f3e0007817c320710641e00078001209278001e00075075f07c605b601942071e00b268467e0006c7be45182c0e9c193390a6054bf8001e000681c7e000104dbc201b44afe00078000414af8001e00078001e0007800000e1107b780732c795e00078001e1a4f8000701cb80ede00078001e0003140bd53a50570e04ea85dde0003d51e113dd882791421c3d9e0000074c65bc0c446c18e780006891f80009210f8001213f7a7cf0076d024de000387c7e4ee406a5e0003a0a3758ff800160cb243e6612050173e00078001e00078001e0000065260380983bc5b098821c1f47b789e000684d8f56d70809e00059528405eca183c04c78001e000747ea917df800049802182fe0000442ee07be4571e0007862fe0007800160852044d8010481e1458c6d077e000024dca0362842ca0d5645dbe00061376c032c85e0d91264583e00050392a1b8706f4e1f598522c1aff8001e00078001e0003d51de0002a6e1e00040233d540f031ee02798313d5390846ea17db0727007f242f484ef4c687e0005034d55d910555e0000016fe00034215e000090a5e0003033be00078001e0007c4d9e0000c659c1843436f64d26d5e4c9b1a1837e000746c3504978000c1208048be00038758b0422862b41bbf05d7e0006572de00078001e00078000c1abf8001e00024623e00078000c14fad4003531b448d8128f8001e00078001e000102d3e00078001e00079609e00004641403478001e00078001e00068325e000206a6202f78001a082a85d9e9d1680dbe00078000605878188e9dd4853bf1ea387c3e0005c6d3a12df800181aca853161e6e445de00068223e00078001e0003c515e0007800025db5a619e0007040fe000796d685aff800084e068547e000754fd41342850d057ca883ec202f8000000191483c17c78001e00078001e00078000958178001e00078001e00078001e0005c50be0005266ae12678001e0005c52d35bd8580de00052483e0007851fe000580bb80eae82f1e00078001f0f878000a20438627e00048339857978001e0005c44ba0ba68259e000780014007f828aa0e8f8001820178001e0004079490fa00551e0003831a318715525f0f77050724d3c0472f0c1f8001e00078001e0002072fe00020307e00078001e00078001e00078000a5e278001e0007800140f6f800080e6f8001e00078001e0005075fe0007445ba1239451b51f8c87f001b57800030fd78001e0bb0801661d3f8001e00078001e0007800101bcc10a9e00078001e00078435e0007c4564824b845da527f8000204cf80010167786ebe104601c0f07f7800031be1800cb138ca155e00078001c10f991714004f800040371a7fa41b8d02bfe0004463d460d78001b500d881340f36a60681) else (0x78001e0003915de1e4b06142948cf3dbc8a428146620f6865be0003c7ee60b8f8001e481f0845e000480efe00078000a019043f9e00078001e00078001e00001261e00030832811c5029da0d058217419be4431e00004765014b7800061a4323e3c02d7809a00dd2804c80ad7084981a62142cf182897eea1fdf581c216678001a83c0852410bb086ad40611064840c71d6039085bc2f7c60b087a1b0787800161894878a94c3105feb123f04d2c00978001102078000e1330058664e7f04f7e00078001a0dca800560f2685c1a02ff8000807ad42ebe121225c3600af8000c20e20271e000603c34012f85c9e00078001e0004449de000606c1a08a70269c06ff8001e0007800024d14055b402cc280ac454d81cfe000102ae860c7800020a1aa288219a483e772062957d615dd276fe00078001a035f800009bbf80012080f808364a0404c1e0007800051d5902ee6494f8001e00078000406ce4541e00078001e0004015f29e1f8001553d4078421eaac4f3e0007800164d0900abc11ef04dcb1ff68771e000016c5e0006c3401206f8001e0003116949e578001c04948453e000102de8162f800074c3ca5555197b07c9d187f84754101f8001e1cef8001e0001c77b20f4d001dd5ced15ce14f4f8001a18b086d691f508078a0c578000208ef8001e0003125fe03d4c647202078001206e7800105058583e61fcfc805e00078001e00029824a0b9102cd4165602b7c0d978001889f207e7e000780018577f8001e000280a5e1f138107e00068199e00078001e0003c339e00078001e00078000c03cf8001e0002c847e00041155e00078001e00078000c1f3a806da170e01ab202578001e00078001e00064631e1c978001e45b78001e00078001e0007800091e7745072066f8001512c78001e0006a28692087800171acf8000f5c578001e0007210921ac4955e60539821801f6e04f585339070160332931e11c7284bde00000002e1c478001e000127a301d888116253278001e00078001e5b578575e00078001847afc4549114f8001e00078001e00078000e068c116ab5f09483e90fbf8))))
def genData9 (j : Nat) : Nat := if 14 ≤ j then 0 else (if j<7 then (if j<3 then (if j<1 then (0x4c42ff3a4a57f9d251bfce918dfe74886ff3a4417f9d210bfce898dfe74486ff3a2217f9d051bfce818dfe74086ff3a0417f9d010bfce7a8dfe73c86ff39e217f9ce51bfce720dfe73886ff39c217f9cd21bfce6885fe73146ff398837f9cc21bfce6085fe72d46ff396217f9ca52bfce528dfe72906ff394637f9ca10bfce4885fe7214aff390a37f9c841bfce418dfe72086ff390417f9c810bfce3905fe7194aff38ca37f9c641bfce318dfe71886ff38c417f9c452bfce228dfe71106ff388637f9c421bfce2105fe71042ff386a37f9c321bfce1295fe70946ff384837f9c231bfce110dfe70882ff384217f9c052bfce028dfe70106ff380637f9c021bfce0105fe70042febb4837f5d721bfaeb905fd75c42febaca57f5d651bfaeb20dfd758c6febac437f5d620bfaeb085fd754c6febaa437f5d520bfaea885fd750c6feba8437f5d420bfaea085fd74d46feba6437f5d320bfae9885fd7494afeba4a37f5d241bfae918dfd74886feba4417f5d210bfae898dfd74486feba2217f5d051bfae818dfd74086feba0417f5d010bfae7a8dfd73c86feb9e217f5ce51bfae720dfd738c6feb9c437f5ce10bfae690dfd73442feb98a37f5cc41bfae610dfd73042feb96a37f5cb10bfae528dfd72906feb94637f5ca21bfae5105fd72842feb92217f5c851bfae420dfd720c6feb90217f5c720bfae3295fd71882feb8c217f5c452bfae2105fd70d46feb86437f5c252bfae128dfd70906feb84637f5c221bfae0295fd70146feb80837f5c031bfae010dfc75c86fe3ae417f1d710bf8eb18dfc75886fe3ac217f1d531bf8ea90dfc75482fe3aa217f1d431bf8ea10dfc75082fe3a8217f1d321bf8e9885fc748c6fe3a4437f1d151bf8e898dfc74486fe3a2417f1d110bf8e818dfc74086fe3a0217f1cf10bf8e710dfc73546fe39a837f1cd21bf8e6885fc73086fe398217f1cb10bf8e5085fc72546fe392837f1c931bf8e4885fc72042fe38aa57f1c520bf8e0a95fc70546fe382837f1c131bf8e090ff310843f590441f9dc521fce4310fe715487f38a243f984d21fca2a90fe514487f289621f944910fc82690fd7318c7ea98863f39cf21f9ae790fb741907bba8ca3dbd5321edea890f6f5294bb6aa2437e9c052bf4e028dfa70106fd380637e5c052bf2e028df970106fcb80637d9c452bece2105f57114afab88417bdcf21bdee690dee72c42f7394a37b9ca41bdce518dee72146f7390837b9c831bdce410dee72042f6b9e437b5cd21bdae5885ed72946f6b94837b5ca31bdae510ded72146f6b90837b5c831bdae4085de73c86ef398a3779cc41bbce6085dd73c86eeb98a3775cc41bbae6085be74146df3a0636f9d020b7ce8085bd74146deba0636f5d020b7ae80857e750c6bf3a8415f9d410afaea18d7d75082beba821735cf21) else (if j<2 then (0xfbd4d21fde8790fef43487f792e43fbc9720fde4a90fef25483f792643fbc9320fde4890fef24483f791e43fbc8e21fde4690fef23087f790e41fbc8621fde43107ef21483f790843fbc8420fde41107ef20083f78ae43fbc5521fde2990fef14487f789e43fbc4d21fdceb90fee75487f73a643fb9d121fdce790fee73487f739621fb9ca51fdce520fee728c7f739263fb9c851fdce420fee720c7f739021fb9c321fdce090fee64c87f732243fb95121fdca790fee53487f7290a5fb90f21fdc8690fee32c43f719421fb8c910fdc64087ee25c87f712a43fb89321fdc4890fee23487f710a43fb88120fdc2b90fee15487f70a643fb85121fdc2790fee13487f709621fb84a10fdc24887ee12043f6bae43fb5d521fdae990fed74487f6b9e43fb5cd21fdae5887ed72947f6b9483fb5ca31fdae498fed72147f6b9083fb5c831fdae4087ed70c87f6b8243fb59321fdac890fed54487f6a9e43fb54d21fda8790fed43487f699621fb4ca10fda64887ed32043f692e43fb49720fda4a90fed25483f692643fb49320fda4890fed24483f691a43fb48c21fda43907ed21883f690a41fb48421fda42107ed20083f68ae43fb45521fda2990fed14487f689e43fb44d21fda25887ed12843f689221fb44810fd8eb90fec75487f63a643fb1d121fd8e790fec73487f638643fb1c121fd8c990fec64487f629e43fb14d21fd88790fec43487f612e43fb09521fd84990fec24487f60ae43fb05521fd82990fec14487f609e43fb04d21fbe6318fde73c87ef398a3f79cc41fbce6087de314c7eeb9e43f75cc51fbae620fdd73043ee98863efd0d41f7e8320fbe74147df3a063ef9d020f7ce8087be41507deba0a3ef5d031f7ae8107bd74043dea1a83ef50441efea99077f54c43bfaa443dfd5220efea90877f54487bfaa241dfd5110efea810f7f54083bfaa021dfd4f51efea6a8f7f5294bbfa8ca3dfd4451efcea18f7e75083bf3a821df94952efca2a8f7d750c7beba841df5d410efaa99077d54c43beaa441df55210efaa89077d54443beaa043df55020efaa80877d53547bea90a5df54451bfeeb90dff75c42ffbac637fdd621bfeeb105ff75842ffbaa637fdd521bfeea905ff75442ffba8637fdd421bfeea105ff75042ffba6437fdd231bfee910dff74842ffba2a37fdd131bfee890dff74482ffba2217fdd031bfee810dff74042ffb9e437fdce10bfee6a8dff73506ffb9a437fdcd10bfee610dff73042ffb96217fdca10bfee4a8dff72506ffb92637fdc910bfee4085ff7154affb8a417fdc152bfee0a8dff70506ffb82637fdc121bfced20dfe75c86ff3ae417f9d710bfceb20dfe758c6ff3ac437f9d620bfceb085fe754c6ff3aa437f9d520bfcea885fe75146ff3a8637f9d421bfcea105fe75042ff3a6a37f9d321bfce9905fe7) else (0x4a94aa4a20a4e6525d0924048d0a44092132900c47c423bed1cdc8de146aea338918f28bec45afa2b25147889d344ac2244d111e880b43c3a1c310d46865542e8a15350992844e41e9a0d3d05a882474101206f502f08133405c20088ffa87f863f9c1fba8fcde7df43ebc9f3f8f8e27be43dab9eb28f47a79f83cd99e474f10e77f13bad9db14ecee76293ab31d2b0e7e4734a39439c758e26e709837fc9bd8cdd9a6e4036e29b528d9d46c4235c89ab80d45e6975346f9a124cf54671d3348197a0cab664ce322098ed0c66062ac310f98624c1e6605d2fe397cc4bd365df32eb7973d0b8f25bec2db896bfcb4e45a092cc71644cb11e580b2bc395c30ad3456282ad695480a94a543329e994d84a5de527d2901145f8a21850a3281893efc9e9a4edb2734937dc9b1c4d25265e1314c97c24b6f257e92a50944449d424c3124e091d4489c2427120248f88477f239891b8c8d2a464722fc916ac8aba450f226091160882643ce21c490d1085ec42a8212d10830837c415e207f102e480d6401d1fe78fe047e663ed31f398f84c7b8a3d771e8b8f2dc78ae3bf71dcb8ecdc75ae3a021c968e1846f1836d21b0c0d6bc6a6834dd1a118cf9c665a326a18d80c39060302f4317370b73c5a842c6d160b0ad0454d82997146a09ffc4e54265512c9092f447d02313111f0861041ee203d0fb887a943bd61d160e2086df8355219d40ca3863783048176a0b58057d82a78146709c904b3c23f4112e082c83e101d5e0de30687030e416c80a8f04e6023dc1044074d0345016d409c0041d01a4009cc036000db000300003ffa1a21ffd0910ffce8887fe70507ff32221ff95110ffc28887fe04443feba221ff5c141ffac8887fd54443fea1c21ff50d21ffa86887fd424c7fea1221ff50620ffa82907fd32443fe98a41ff45210ffa28887fd04443fe32221fec8220ff640907fb10843fd88221fec1620ff60b087fb05483fd82a21fec1210ff608887fb03843fd81a21fe9c052ff4e028ffa70107fd38063fe88020ff420087f97014bfcb80a3fe5c041ff2e018ff920083fc88021fe41610ff20a907f905443fc82221fe40d10feea328ff751547fb90c43fdc8521fee2d20ff715c43fb8ac63fdc5621fee2a98ff715487fb8aa21fdc5310fee2918ff714887fb8a263fdc5121fee28887f713c43fb89a21fdc4b10fee24887f710843fb88021fd9c452fece2107f651147fb20883fd8c431fec4210ff613887fb09a43fd84110feae2297f571083faa88a3fd48421fea2b887f5158c7fa8ac43fd45531fea2a90ff515443fa8a621fd45231fea2910ff5144c7fa8a243fd45110fea27887f513443fa89621fd44910fea20087f413887fa09a43fbdd721fdeea90fef74c87f7ba243fbdcf21fdee690fef71487f7b8643fbdc121fdea990fef54487f7a9e43))) else (if j<5 then (if j<4 then (0x188a03e1d0d06428130802c1208038180a0200aa421c8dc68321809c401b0d0602c130883c160a040140803010017210e46c33188c04e200e0643015090401e0c048200a040100400b90c74351a0c4501f0e86832140984016090401c0c05010055210e46e34190c04e200d8683016098441e0b050200a040180800b9087236198c460271007032180a848200f0602410050200802005c0a0bad03c68159403a9fd6cfca67d6f3e459f004f65e7a153c7d9df84ed46759b3a5b9cebce52a718d38399bdf4dc7e6d49363b9ad74d4ce69dd34739a174cfa66749333b99694ca36644931df98bb4c4c661d930a798314c0765fb12f9397a74bc265d892e5296f04b54e59c32c8195fa4ae2e55c72a9e9511ca77a5333294b94834a306509f27dd93ba49c9a4dc3269c9315496e24a9f2501924c4912a47c3239391a748c264589227f911d487d64361212c904b4814640191fc78f98c7afe3c411d8a8e7a471c237c71b838d724695e339519468c53c60222f1b17248b50458de2bd3159b8a94c536e292d14488a01c4ed626e112c889344484623091100883543f761ea10eba87364387a1b6b0d4c867f432c2188f0bde85c842c0e15110a1f84dfc25c611ed0884841fc1f7e0f23074c8383c1b0a0cfb063882f9c16ba09e9046781e440cca054b022180e9c063a02930104804dc015a0022ffcc7fc3bfc31fd10fe1f7ed23f4a5f992fc607e0dbeeedf6a4fac57d2e3e7a9f302f8c77c1d3de6dee0af6817b1e3d7ddea8cf48379f23cca9e53af1ec78cf3c445e150f03f77c2bbc4ddcfaee1476b63b3a1d946ec5e760cbaf51d730eb5375873ab25d508ea1274ddba3e1d0c4e7b17384b99a9cb96e53e725d390d9c788e352714c3879dc2b4e0e8702937f15be70dec66f183771dba98dcc86e26b6ffdb72cdb486d54b6829b2fad8f06c3ab5fe9af6ad7166b56b58edabdad5a86aad35455a98ed4826a1134ee5a6b2d2de693f34855a36ad14c687f34255a08ecfde67c833d099de8cea6672c338299b78cd6e6694b3391993ecc5a660ab2f419716cb46657c329ad943ac9d864c9b25399212c8c4643fb20e98feac7b0639631b798c90c5a9628e3121987f2c363616b3096d83aec1536067b01997fe8bfa65fac2fc4d7d9cbe895f222f7fd7b74bd755e982f3ad7886bb9b5d82ae9e173e8b95e5c642e0c96f38b70f5b60ad9cd6c4ab5d75ac92d5356a10b4c35a3f2d0e567e8b3af59b52cc9565c0b29b5926ac8216386b17e588f2c3656128b04f5809abf395f12af44577b2bac55c90addf56c8ab50d59fcacb95635ab099577aab545575aaa7554b0a9dd54c32a42d5132a83053e829d794d12a5cf528f291d9478aa3145131a8711424aa0aa5017a7ef53ea89eac4ef9274bd38ea9bbb4da026a85341699754c66a60952efa96de4b24256c92a) else (0x421c8dc68321809c401b0d0602c130883c160a040140803010017208ec6e34198c84c1f0d86430170b04c24110683016060281006b90872371a0c860271006c34180b04c220f0582810050200c04005c883b1b0d0642910874381b0a84c220b050240c050200d4230f46c34158843c1d0a84c1a0a048180a790c7436198c450210e068321509040180a04814080200a845218e86c34188a850210d8683215098401a0a048180a0200ac431e0e86c34188a0421d0d0642a12088401a0a048180a0200ac431d0d86831140843a1a0c85426100582812060280802a108823a1b0d062271307c36190c05c2a130803414090301404015c86391c0d86831130843a1a0c8502210078381a0a048180a0200ae431d0d468311407c3a1a0c850261005824100703014040154863a1b0cc643114084361a0c85424110802c140902810060200ae421c8d866311809c401c0c8602a120803c1809040140802008017240fc6e361688c44210b0541a0c058281279207e361689444210a83414092c863a1b0d062281087434190a84c200d050240c05010054218e86c34188a0421d0d0642a1308034140903014040150863a1b0d062281087434190a84c200d050240c05010054218e86c34188a0421d0d0642a1308034140903014040150863a1b0d062281087434190a84c200d050240c050100542110474361a0c44e260f86c32180b85426100682812060280802b90c72381b0d062261087434190a044200f0703414090301404015c863a1a8d062280f87434190a04c200b048200e060280802a9087236198c460271007032180a848200f0602410050200802005c883b1b0d06632148843a1c0d85426120882c14090301408035884411d0d86831138983e1b0c8602e15098401a0a048180a0200ae431c8e06c3418898421d0d06428110803c1c0d050240c05010057210e46c33188c04e200e0643015090401e0c048200a040100400b91076371a0cc642911874381b0b04c24110683016060281006b108823a1b0d062271307c36190c05c2a130803414090301404015c86391c0d86831130843a1a0c8502210078381a0a048180a0200ae421c8d866311809c401c0c8602a120803c18090401408020080172110474361a0c44e260f86c32180b85426100682812060280802b90c74351a0c4501f0e86832140984016090401c0c05010055210e46e34190c04e200d8683016098441e0b050200a040180800b9087236198c460271007032180a848200f0602410050200802005c84411d0d86831138983e1b0c8602e15098401a0a048180a0200ae431d0d468311407c3a1a0c85026100582410070301404015484391b8d0643013880361a0c05826110782c1408028100602002e421c8d866311809c401c0c8602a120803c1809040140802008017218e86a34)) else (if j<6 then (0xa0d0642a9409a49221047a38b1b084208e068281238d03a10470340c051c661c07a381806020e390d03d1c0a03008718864208e038140401206219082381203010048180601e8e040100200206219080210e05010048188642009438140401206c190aa501a8b050251087286c214f8401a8b05025108728681d098250e06028e360d0552808438180440c4321004a1c06020090300c03c1087020040040c432100481106020090300c03c1004418080040d0321348835160602a110650d03a9b08035160602a110650d03a9b09a44120602a110650cc34124882808830110300c03c1004418040040d0321348035120602a090250cc3499092401489020090250cc3012478311006022090051084e18478291006420090050e43498078291006420090050d834980aa3c1006420090050cc34980923c1488020090051087236198c460271007032180a848200f0602410050200802005c84391b8d0643013880361a0c05826110782c1408028100602002e441d8dc6833190a4461d0e06c2c13090441a0c058180a0401ac431d0d86632188a0421b0d0642a1208840160a048140803010057218e86c34188a0421d0d0642a1308034140903014040150863a1b0d062281087434190a84c200d050240c0501005463af96aac12a813e9406a210e59208c43168ac5025110843c1d0d064d1f8f4742d158a02a130812431d0d86831140843a1a0c85426100682812060280802a0883c1a0501804310c74b51a0c4509f0e8683294098401a88438180a0200a8431d0d468311407c3a1a0c850261005824100703014040154863a1b0d062281087434190a84c200d050240c05010054220ec6c34198c852210e870361509848220b050240c050200d6220ec6e34198c852230e870361609848220d0602c0c050200d6218e470361a0c44c210e8683214088401e0e0682812060280802b908823a1b0d062271307c36190c05c2a130803414090301404015c863f1e0ec742811084361a0c8582a130904420890c7e3d1d0a04a22108783a1a0c85426103c823b1b8d066321307c36190c05c2c13090441a0c058180a0401ae3f1e8e85a2b14054261024823b1b8d066321307c36190c05c2c13090441a0c058180a0401ae42208e86c341889c4c1f0d86430170a84c200d050240c05010057218e470361a0c44c210e8683214088401e0e0682812060280802b90c74351a0c4501f0e86832140984016090401c0c05010055208ec6e34198c84c1f0d86430170b04c24110683016060281006b908823a1b0d062271307c36190c05c2a130803414090301404015c86391c0d86831130843a1a0c8502210078381a0a048180a0200ae431d0d468311407c3a1a0c850261005824100703014040154823b1b8d066321307c36190c05c2c13090441a0c058180a0401ae) else (0x1388034180903c180a040180802001e391809c401a0c0481e0c050200c0401000f1f8f46c2d1288842150a04c200d05024e1e8f0682b128783a1309044200d03014e1f8f07439138883c1a0a848200f050180478e86227130602e15098401a0a048180a0200a03a188a034190a04c200b048200e06028080280e862280c85424110802c140902810060200a0391809c3016098441e0b050200a04018080080e460270c05424100783012080281004010020471b0b046211007c381b0c8602e15068281280dc6c321188436160a8441a0c058281206028100690d862210c854200d050241006028080270d862210c854200d050240c0501004d1b0c442190a8401a0a048180a02009a361888432150803414090401c0c0501004f1b0c442190a8401a0a048180a02009a3918080300f060281006020080060f46c34128843c1d0a84c1a0b050240c053c7e361107834150502410060116361887c2e15080341409030140401346c3110864280e068281206028080268d862210c854200b050240a04018080270d860200c0541e0c048200a0401004007110682911874381b0c8602e13068180a70d0621d0c84c200d048180a0401004d1a0c43a19098401a090301404013068310e8642610068240c0501004c1a0c43a19098401a0b048180a02009a3418874321308034160903014080301004f198c038180903c1808030100602001a33180703012078301006020080060f0661e0d0481406028100450d0621b0b84c200d048180a02009834188743211070341206028080260d0621d0c84c200b038180a020098331807030120783010050200802003468320e86826110682c14060281006023868320e86426110682c0c050200cc1c8c03418078281006020080058e4601a0c03c1408030100401001834190642e13088341606028100660d0601a0c04c1e0a0401406020018422089c4c200e0683017050180460cc641c0d048220c050180803011833190703012088301606028100660e8621a0c04014090301404012c72310d0641e0a048180a0200963a188683210050200c0501004b1d0c43419080281206020080258cc64180b848220c058180a040198421889c3017080281206028080260e4621a0c83c1c0a048180a0200983a1886832100401c0c0501004b198c434190904014090200c04013064194b84416050200c8190612e110581408032062184b8401205010048188652e100481404012062194b8401205010048180612e0f040100400206c194b8541a0a048e340ca5c260d030147198612e12060180839084ea60c25c14060110310ca5c2007028080240c432970802406020090300c25c1e08018080040c030970782008010010320d8411c0b028100640c4320f470240a020090310c8411c09028080240c43210470240a0200903)))) else (if j<10 then (if j<8 then (0x886c32110802c12050200c04013464300d860220f058200a04018080068cc601c0c0481e0c040140883010040070d0641a4c84c2290052240a0301204d1a0c8321308a401a0b448180a0401a090278c42e100481404011c6219070240a02008e310c8400e05010047188642009018080238d0601a0c04c1e0a04014080240800d1a0c8321709845200d05a240c050200d04814062190b840120501004818864200e048140401206219080240e050100481886420090280c04012068300d060260f050200a03012040068c460190c0401e0904014080200800d211044e260c05d1e0a440190802401a3319069301208a3c14880200c04803466320c048228f0602d1006028100682401e421889c301047828128803015080200a00f1c8c434194c03c1409440180a8401005007ae462b00d0653010478200c054200802803c66310d06530120823c1409440100401401e300c03c1003010007180601e08020040038cc64180b848228f0602d10060281006824020421889c30170823c1409440180a84010050080e4621a0ca601e0e05025100602a1004014020b918ac034194c0411e08038180a84010050080cc621a0ca6024104782812880200c04014020300c03c1004018080040c0300f0401004010010431d0e46c34188a0421d0d0642a130803414090301404015488321488c3a1c0d868321609848220d0602c0c050200d4220c852230e870361a0c058261208834180b030140803508631140843a1a0c8602a130803414090301404014888321488c3a1c0d86430170b04c24110683016060281006a90c62281087434190c05c2a130803414090301404014c8631140843a1a0c85426100682812060280802890c62281087434190a84c200d050240c05010051218c450210e8683215098401a0a048180a0200a2421809c401c0d060240f0602810060200800810860271007034180903c180a0401808020020481b0b44a221087c3c1d0d0642a0d05024f230d056250f074361a0c84c1a06029a45198a8481e0e06c3418090300c043484271107834190c0280c022886311407c3a1a0c850261005824100703014040148863114084361a0c85424110802c140902810060200a6421809c401b0d0602c130883c160a040140803010013210c04e200e0643015090401e0c048200a0401004009928823a160a450271308c401f0e06c34190c05c2a1308283b190a43616098482210068301606028100680ec64290d85826120883c1a0c058180a0401a03a1c8c4501a0c85426100783414090301404014476321486c2c13090441a0c058180a04019e3a188a034190a84c200d050240c0501004f1d0e462280d0642a130803c1c0d050240c050100521d0c4501a0c8542610068281206028080278e862280d0642a130803414090301404013c7230) else (if j<9 then (0x341409030140401488631130843a1a0ca612e15098401a0a048180a0200a643188a03e1d0d06530970a84c200d050240c05010053218c450210d86832984b85426100682812060280802990860271006c34184b8481e0c050200c04010011210c04e200e06430970903c180a0401808020022431b0a03e1d0d06530970a834140934863414084361a0ca612e13068180a690866271006c34184b848180602184213a98401c0c8612e0a03008b208c44c1f0d86430170a84c200d050240c05010052218c4501f0e86832984b850261005824100703014040150863114084361a0ca612e1509044200b050240a040180802a90860271006c34184b85826110782c14080281006020028421809c401c0c8612e15090401e0c048200a040100400a0e84e260c05c2a9409a49221047a38d1d0c8501b0a848221047a381a0c058180a0401a2391909c3616098441e8e068301606028100680e462270c854241007a381a0a048180a0200a03b19098361609848229047a381a0c058180a0401a43a1889c4c1a0c854261047a381a0a048180a0200a43a5c8c4501a0c850261047a381a0a048180a0200a43a188a0321509044208f470341409030140401447230138602c130883d1c0c050200c040100101c8c04e180a848200f4703014080301004004074b91b0a044210a04d241047a381a0a049e3a1a0a03a1509044208f470340c053472270d054241007a38140601163a1889c4c180b854261047a381a0a048180a0200a43a5c8c4501a0c850261047a3816090401c0c050100531d0c450190a848221047a38160a0481408030100521c8c04e180b04c220f4702c14080281006020022391809c3015090401e8e060241005020080200446c1f0b855280d4582812884396361908436150882c14094421c0c050200cf1b0c440190a84018090421c0c0501004e1b0c43e190a8401a0a04a210e06028080278d862210c850200d0502510870301404013c6c31108642a10058281288438180a02009e36180803015078301208438180802001c361a0843a150982c14094421c0c05346c200d055280c048210e060116361887c2e150803414094421c0c0501004f1b0c442190a0381a0a04a210e06028080278d862210c854200b05025108702810060200a03618080301507830120843814080200800f1a06c2e1348835160602a110658cc621c0c848200c04814088301004d1905c220b028100638d0621b0c84c200d048180a84418080270d0621d0c844200d048180a84418080270d0621d0c84c200b048180a84418080270cc601c0c0481e0c04014088301000d1987034124883014050220c0458c836170882c0a040190341886c2e1308034120602a110602009c3418874321107034120602a110602009c341887432130802c0e0602a110602009c321) else (0x5088341205004072200d0602a120803e190a8441a0902801e3d1d0943c1d0d0642c1509848221086c1a0a80f072240f07034180b04c241107c320d043c72220f06832180a848200f8541a0468e8321509044210b854260b0481c0a0270e43016098441f0b854220b0481c0a0070e43015090401f0c84c220b04814060071044c1f0d86430170a83414092c86281087434190c05c2a0d05024c1906c2e110581408032062190b84012050100481885c2009028080238c432100381404011c6018078200602000e300c03c10040080071906c220b028100638c432100481404011c62190801c0a02008e300c03c1003010007180601e08020040038ec73321489c361609848220f86c32170682c120690e873311409c321509848200f86c2a130682c0a0290e660270c05826120883e190a8441a09028020399809c3015090401f0c854220d0481400f1e0e6662a138702c13090441f0c83410e1f8f07439168a850270d054241007c2a0d02407531140642a1208842170a84c1609038140501ccc04e180b04c220f85c2a11058240e0500407330138602a120803e190984416090280c010240b44a22108803e1e0e8683215068281278c836170882c0a040190310c85c2009028080240c836190882c0a040190310c8602009028080240c432100481404011c6219080240a02008e300c03c1004010007180601e08020080038d842190a83414091c681d0c84c1a06028e330e060240c0301072109c3418050180438c432100381404011c6219080240602008e300c03c1003010007180601e08020040038c836110802c0a040190310c8401205010047188642009028080238c0300f0401004001c863a140843a1a0c8542610286c210a8401a0a048e340e84c200d03014719870240f060180838e4340f050180430c432100381404011c6219080240602008e300c03c10040080071906c220b048140803206018078200802000e431b0a0421d0d0642a0d05024b1d0d85022108542610068281258d03a130682c120602903f1b0682a0a040180440c432100480c04011c6018078200801000e310c8401205020080240c0300f0401004001c8634140843a1a0c84c1a0602963a1a0a03c1d0a84c200d03014b1b0d0421d0a84c1a0a048180a58f0661a090280c040110300c03c1004008007220d052230e870361a0c84c1a06029a330e068240c0501808022488331488c3a1c0d86830120601808690c8428138843a1a0c860140601183a1c8a03415098401e0a03008b1b084341506828120803008a1a0cc3a1a098481a0a0301408023086391c0d86831582bc50210e8683215098401a0a048180a0200ae43190a0421b0d06530970b04c24110683016060281006a10864271006c34184b858261208834180b0301408034c84311388038190c25c2a1308))) else (if j<12 then (if j<11 then (0xa7236980823015878301409040120500387e3611082341506028120803408c1b08230158783012080240a03003088321488c3a1c0d868321609848220d0602c0c050200d4220a4461d0e06c34180b04c241106830160602810069918682b1288c3c1d0e06c3419098340c053c8a2a12078381b0d060240c03010c1d8c8521b0b04c241108034180b0301408034076290d85826120883c1a0c058180a04019e3d1e0d056250f0742c1309044200d03014f1e0cc54240f0702411078300c04307a361a094421e0e854260d0602c14090301501b08632158802c140901c0a0258d03a1a098441a0b050180a0401808d9c8d2601a8c04e1e0a840180a0401400e1e0d0661e0d04c240c050180a04011a310c8401205018080240d0351809c3c15080280c05002c6018078200803010008218c450210e8683215098401a0a048180a0200a243188a0421d0d0642a13080341409030140401447431140683215098401a0a048180a02009e3a188a034190a84c200d050240c0501004f1b0c442190a8401a0a048180a02009a36188843215080341409030140401346219080240a02008f3918cc034198c0421e0a04c200c050200803004474310d064200a048180a020096310cc60210f04c200a04010060060c832970882c0a040190340ca5c260d0301471906c208e05814080320681d082381a06028e320d8441287028100640d03a1304a1c0c051c641a4c0451e0a4400c048028681a4c04d1e0a440140802401631142982a9409044208f471431582bc50a7530552813088411e8e346c194b855280b050251087286c194b855280d05828128843963610a7c208e05828128843943610a7c208e0682c14094421cb190652e110581408032068194b84c220d058180a040196320d8411c0b028100640d03a1b082381a0b0301408032c62194b8401205010048188652e1004814040120621908238120501004818864208e048140401206219080250e05010048188642009438140401206219080240e050100481906c220b048140803206217080240a02008e310c8381205010047180601e08020040038c432100481404011c641b0882c0a04018e310b8401205010047188641c09028080238c0300f0401002001c6219080240e050100481d0e46c28110842a13090401e0e068281278c43210070240a020090310b8401205010047188642007028080238c0300f0400c04001c6018078200801000e310c84012050100471885c2009028080238c432100381404011c6018078200602000e300c03c10040080071f8f46c2d1288842150a04c200d05024e18864200e0481404012076390d8602c13090441f0d8642e0d058240d01d0e434190c05426120803e1b0a84c1a0b0280a23a0d0642a1309044210d854260d0581404f1c88034180b04c241107c321) else (0x361a0ca612e13068180a78e864280d85424110823d1c0d0602c0c050200d11d2e468280f0742a9409844208f470340c05406c321086c2a11058281288438180a04019e361a0843a1509834160a04a210e06029c310c8401205020080240c432100481404011c6219080240a02008e310c84012050100471b0d0421d0a84c1a0a048180a58c42e100481404011c6219070240a02008e310c8400e05010047180601e08020040038cc641a4c048228f05220080301200d5c8d1601a4c04d1e0a440180a0401200e1d0c450a60aa5024110823d1c58e972311429d4c154a04c221047a38d1d2e570280d0642a9409844208f471a36108642a94058281288439436108642a940682c14094421cb1905c220b028100638d8429f0a840160a04a210e50d8429f0a8401a0b0502510872c68330e8723213094401208030140902809e330e460250f040180a0481400b1e0cc3c1c8d048140803014090230661c8c04a1e08028120501801643190a0421b0d06530970b04c24110683016060281006a10c682810a7c3a1b0d0653097098340c053c74321406c2a12088411e8e068301606028100688e97234140783a154a04c221047a381a0602a0361a0843a1509834160a04a210e06029c310c8401205010047180601e080200800390c62281086c34194c25c2a130803414090301404014c8631140853e1d0d86832984b85426100682812060280802a8e862280c85424110823d1c0d050240c050100511d2e462280d0642a9409844208f470341409030140401506c31108642a10058281288438180a02009e365a8c4429f0c85528100682c14094421c0c050100531886420090281004012066310d06630120843c1409840100401801e3a188683210050240c0401004b18866301087826100401006005910642911874381b0d0642c13090441a0c058180a0401a8461a0ac4a1e0e8683213068180a60ec64290d8582612088401a0c058180a0401a03d1a0ac4a1e0e84c200d03014b1b8d864231086c2c1508834180b050240c050200d21e8d86825108783a1509834140903014e188642009028080238c432100481404011c6219080240a02008e310c84012050100471b0842a0d0502461885c2009028080238c4320e0481404011c62190801c0a02008e300c03c1004008007198c8381a09044180a030100602307a340f068260a0301404492c7e3c1d8e972b81b0cc6431168a852280b05426120884151faf87a3b1d2e570361a0c45a2b14054261040863a16ab056291429d4c25110843c1d0d0642a130826481b0b4462210a813e1b0d0642c1506830160a04a4481b0b44a2311085409f0f07434190a8341409447e3c1b0b444210b0552812088401a0c058281288fc7a361689444210b05528130803414093c6c21104642b100683014090401605013)) else (if j<13 then (0xc0501004b1886420090281004012074310d064200a0481808020096300c03c1004010040040c0300f0401002001c64170882c0a04018e300c03c10030100071885c2009028080238c4320e0481404011c62190801c0a02008e310c84012030100471b08432150802c14094421c0c0501004e1bad4469f0e85928130683016094421c0c05406018078200802000e320b84416050200c7180601e08018080038983e1b0c8602e15098401a0a048180a0200a0320d8642210058240a040180802610c50210e86832180a84c200d050240c05010051218a0421d0d0642a130803414090301404014086281087434190a84c200d050240c05010050240b44a221087c3c1d0d0642a0d05024e2310c5628128843c1d0d8683213068180a79084e220f0683218050180450e87231140683215098401e0d050240c050100511d0c4501a0c8542610068281206028080278e862280d0642a130803414090301404013c7e3d1b0b44a22108542813080341409387a3c1d0d05628128783a15098482210068180a88fc783a1c8a04e220f0682a13090401e0a0300911b0843215080341409040180a02009a3f1b0883c1a0a828120803008b1a0c43a19098401a0c048180a0401004e1e0cc3c1a090301406028100458c0300f0401004010010310c8401287028080240d0621d0c84c200b438180a020098320d864220b028100640d03a19098340c051c641b0884016050200c81a0742610068180a38c83611058240a040190340e84c1a090301471a0c8621d0d86426110803416090301408030100521906c3411058280a0401808a1a0743413068280c050112431d0a0421b0d06530970b054261208840f218e850214f874361a0ca612e1509840e218d850210d86832984b8582a0d0602c1409408636140853e1d0d86832984b8541a0a049e3a1b0a0421509044208f47034180b05024f1d2e46c28110842a9409844208f47034140940641b0c84416050200c81906c301105814080320681d0c84c220d058180a040196330e06024110602c0c050200cb1906c221005814080320641b0883c16050200c81a0743613080341606028100658cc381b0903c180b0301408032c641b0882c12050200c81a0c83a1b8c84c2310048180a0401c0a0278d0641d0d84c220d058240c050200cd1906e3211880240a0401c0a0258c8361a0882c14050200c0450c432100481406020090331906a301208c3c15080200c05003466320e0682411060280c0401808c188642009018080238c8351808c3c15080180a0050c0300f0401006020010300c03c1003010007188642009028080238c432100481404011c6219080240a02008e310c8401205010047188642009028080238c432100481404011c863214084361a0ca612e1609848220d0602c0c050200d4218d050214f874) else (0x391b088411a0903d1c0c050241106811c3919878391a0a83d1c0c850180a04811c395c0681e0a0300871cac034980803c148803210048030723013a9a34154a049221007a3a1506811e395c06830154a049221007a3a1506811c3918868320f470281206028080260e4601a0c03d1c0a0401808020018390d0401e0a0300871d0e4501a0a84c200f050180458fc783a1cae060278d054241007c2a0d023c843913a98441e0d0602a120803e1506811e391b4c041180aa501e0c05024110481400f1e8da682510c742c154a04c200d05828130682a23f1b088411a0aa501e0c050241106811c3d1a0943a13488401a0b848180a60f0661e0e4682491078321406028120470e469300d46026900782a100602c1005003c7834998783413092401e0a030160802386c330f072341509031160a040180a04811e349987834138902912080301608023472319806833180803c1409840180b04010060088e872310d064200f050240c0501004d1c8c03418078281006020080058c15e27534682a9409244200f4742a0d023c64300d860220f058200a04018080068c836110581408031c62300c860200f048200a04010040068c432100481404011c6018078200802000e300c03c1004010007198703012078301006020080058e4601a0c03c14080301004002c6018078200802000e3918068300f050200c0401000b180601e08020080038e4601a0c03c14080301004002c64170882c0a04018e310b8401205010047188641c09028080238c432100381404011c6018078200602000e300c03c10040080071905c220b028100638c42e100481404011c6219070240a02008e310c8400e050100471906c30110782c10050200c04003062190c0401e0904014080200800c2109c401c0d060240f0602810060200800791454240f070361a0c0481806021842138883c1a0c860140601143f1e0e87227110783415090401e0a03008f1f8d8441e0d05414090401804590462260f86c32180b8542610068281206028080291044c1f0d86430171c64310d8642210058240a04018080268c836110581408031c6219080240a02008e310c8602009028080240c432100481404011c6219080240a02008e36108642a10068281206028080260d0621d0c84c200d048180a0200983a188683010050240c0501004b18864200f048140401206219080240a02008e310c84012050100471b08432150803414090301404013068310e8642610068240c0501004c1c8c43419078281206028080258c43210048200a0200903a188683210050200)))))
def genIndex9 (j : Nat) : Nat := if 11 ≤ j then 0 else (if j<5 then (if j<2 then (if j<1 then (0x6e6c08af0001ce74506afc000f000048a22220926c5f00020470b50f8655ec13abc000f0003c000f0003c000e17c7c00090ca7c000f0003c000f00014560f224b4655f0003c00072d58c626f000041a810c3bc000f0c9c0e4be22f74235f00034d6cd3ae811a68037bc000a8dbfc00090bcc853039713c0000300cc1d191250401d618cfc000a02b1c58bf00028b7ee138a06cdf0003e609b126926151004906a6f0002c52b894d2419f59a37c000514ebc000a54d3c000d1b17c000ab4dc00f4d4c9086a2f000386e1211a7c00010bbbc000a8443c000f00004584f0003c000f0000c1a1f0003c000f0003c000f0003c000f000205d312303c000d955fc000e1942cc3190b77c0002bb18c8a33054dc46ff12140286f0003c00031507c0006027945ce50f020abec35a7e22e205cd020350ea68c16818a34889c0b82002078f399007e3037c000f0003a424f0003c00060597488b338f05010e207810c18104180410d08190001000403001d0811400d0214243070e0ca032818701200410004040020a3800a0ac000902c062700402000e4000502080012010182041401f2a1050202040852a04484020cc040a000061e0800a2a9c6001a200020408105040c4000c0c28e0228a83026419626000800404d0602003820000201040c4160a300800cbc100040928d200018b2608086200010808040862a1060900083800030002040c08000646020a08c00060430918040060e9c28002140091c040050600187142c009084028d140608c40000850800f030024396001c983040df800e1400106243004204380002c00104000030c0c11b0804181000048014287803005a0902946823400582043448600244810e14128041c000060c001000490f08142800454308540c1a70604901b020184002cb041e241000a00c011050104064898204040040004100460c1820020105101008616084020a3c087040c28912103803204022465460c0e0408b00005030830891120420a0c440850404108801c2893200780080c000044c02904040000e04100040c3a2000c2011008784203410b1e0818000001800600d180408101060850f02e440014041000400a02000c00222180050e10d0106048860400383009c0032c103812008297000018726340800a2809f1e00cbd781410000303040e080000e240831800781140000004280820c1068b2c041830018314000c0012e0c20410240120220015020c18300100811c341031240003000830a1c00784021428304007820a247022208300005c287060408308040810a1c10e0c002810018c2b1000181062c10308000030e2800202104800804007000028210000800e14602100018000003000808119100009922143820c0848514382010a0438e060420300000020004602040000c000079206004220c08209) else (0x512ffc000700638256f000344a960c2fcc01e1147c580f0003c000f0000918cf000385fc81623eb26c047bc000f00008528f0000c08eb15dd8c1260d7a92c6f00034638e1b91d425703b3c43e7388bc000f0003c000f0003c000499e7c000f00008ae260f7122c8c1053c000402325560d03efc000f0002800db8afb0419f0003c000a01bfe348f0002c03d82df1e9acdb7cacdd819567c0009099846dde14c900c112d6bc000c11abc0007a88f8e3da149400f96097b04ce05aa2c1a2815e8eb3fe16ffc0000a81f8c08a09bce23ee087de685b0a3bc000e20adc191f000385e8d16aaede3f000303c8f0001827e90e97c000f0001060a3079bc000b14bbc000f0003c000f0003c000e8c97c00051307c000595440c87f0003c000686d5665df000184db73b06e677b9757c0000195c48bfdbb8d8085f0000ade180e254c22b987d8be3f000184e0f000211b5f0002e6c7d99290271b4923c000f0003c000f000282de39532c16ff0003c000001215eeb015290899f391c4697d87e942f9e4b678ca1f0003a36a6012fc000f000266737977bc000f000143d7f0002001c6111d8063578c8ee19337ffc000b96ab83d5f0003c000f0003c16df0003824fc13efc00031989c607301e606f5b1b5d810af000281bff0003ccdcf00030391f000081868320004e1046c8450bf00014087b4f714605f0002e5383802bc000f0003c00010fd7c000f00018e81a05308bad6192bc000f000381d6c54ba04211b7dd21f2322e848b1f0003c58df000085e6e16824c503171bccab99b13c000510e7c000f0002d1b6c86cfc000f0003450195a5fc000f0001c559c8adfc000f0003c00094ac7c000a37ccc576f0000823951a8d438f20ff38522f00004e34f0000e6dc9829fc000b188d561f48817c000a9357c000653fc82c4f1bbdc13205971852c13aad16d8f000285e300ea2ed6af0e6c0ec560d99c561aa8a062fa71a25c23ebba55d1a9c3003c0007b8570368297300147b4b700e3a711ea55ef49348420ef00038ec9f00018a4bf0000a6cdf00028449f0003c000f0003c00041b0401f7f0000c402f00030578f9787c000f0003c8a691a3c0c15139412556230b746da601c403b2f0003aa43f000204efa9b8c6acb915c9812db8853402d6a96465cee0f99cbfbf0000cdc7e0eb14041fa8f1800a88417c000f000345eef0003c00060d9fc0002b7d3c6e8e16444066f0003c000f00000278db94fc000f0003c000f0003c000098672e5ff0003c000f0003414ef0001c0afc18758489811b9c11af0000a6f700a13c00098837c000f0003c000f0003c0008bb9569f3301d4264d61633c55750fb3c00058c36cbae622abc00030aee5ef1f0003c000e97df5421330ef449c02888404da8ccfc000f000042e60015b069ae164f488af0003c00054effc000d0)) else (if j<3 then (0x17e4441d40edbc000631f32d4150ab0e3cdf0003c000d07728090f000242d2630df860ff0001251fa06f80e796a82bc000f0003c000f0000e2aa12237c000b3a6ba5fc60c37c000e0b3fc000f0003c000095f3c000f0002058a617710b18f0003c000f0003c000f0000d580011580c48f00008c23f0003c000f0003c00053bd946abf0003c00070e87c000f0003c000f0001015bf0003c000f000280c6f1398e1a851b2c4407f0003c000f00020c2c2160dc14b538cc94e5f0002023cf0000455c02f37c000005576a1502d88428590f27c000a08e2cd73b856fc000618eb83fde0ede4d0360e4fc000f000014c7c55e8963549753c000f0003c000718e603e5808a702b4b002da65bb07ab418f61be74e53bb7a6c604587c504ade199fc0efd1396ea0e605f46657c09f440450b981d133c199415a4d8017ade6546a3c000019b948a5a02c0c68ac006bc000e0cec29aa714aa847940f0a2234116bfc0009081fc000f0003c000856720ecbf0003c000906908397f0003c000104d3c000cacf3c000f0003a6f9d0e1bc000122cfc00010c97c000f0000c22334f2585b3f0003c00040d2322b67144bc0005a905c19890c8bc000f0003c000f0002a614f00024043a1885eddfe2c202608e0547c000f000042e1d0339c010f0002c057f0003c000f0003c000c00fdcd5370223c000f0001e14cf0003293d500cf02ecf000261a650b6805edf58b243c460a59c58260cf9045cbb79306eaf0003c00000db7c5ca212b3c000f0000032ef0000060b038ef80e91014f029a613c1432d10a65489d508b3c00034b30ce31f109fc000c0f87c00093a0bc000f0000ce44f0001c333b057fc4d4f0003c000f0003c000f000244b8b4c94159342defc0007157fc233a87f35314b3b5e6109f13b4660ea46914272a0aba2553f0001264cf000283ca63ba3c000f0003c00041bc905e74026bc00065bbfc000646dc411821097c000f0001c3f8f0003c000f0003c00080c13c24bd3427a5e891177e219730be45516596c867d900d1c07f30f15c14340e8fc000f00034600317d6c028aba17c000f0003c0000436d4627719e36660f000325c8688b7d22cf0003c000f000280ab9951acc20f00000172915c7c00050e7fc00030df6062034950c48de141d05f2e0f4e631240dde0051f515a2e5df0003054e17a77c00030cabadd5f00030ef4b0f38ca54f00028125c1098cc92e94d8ea8a4977e92c3607d341c320af564bfd22bb84a4315f20645f000084134169702b62990003bd211f04027f0000822f83892050849bcf84c9f000142897154b038cf00000448a1b7a2ed83b7b3c000ea7fb6354f075cc5b79493cc091f00005514b089c51ac3225bc29ff0002d5a2306da25f8ab77bc000f00030004f0003c00011403c0007085fc6cfd0737c000807ad8017d0903c) else (if j<4 then (0x897497ab8215f0003c000f0003889870957c000f0003c000c4a97c000f030bc00040d0bc000038d806b7297f452a4f00020534f0003c000b151fc0000140bc000f0003c000f0001eb39f0003c000d3147c00094ab3c000f000181caf0000cbabf16f841828393381b315a912a16706ab843bf00000612f0001003ec01a3c000f0679a21878bc861fbf0001c0fd60537c000f087841fcf000125a959a12818ad2032c5a1b10e900e2613034d55f0002c1faf0002c0add9a3e048ac0afbc000012a8054fc0a37c00099a522a3280d07c000e18b2c07a3054a21f9f186fc000593a3c0006953d8310b9782057064c545255202c8e653f0003016e598634bafd22a006f471043c000c5137c000f000346bff0003c00021af00d46f00004126b169fc000b071d2e92f0003c00001357041cb0dc3c097f0000cb79a1935053fe0d92402950f2ee0d11989785a254ec64e71e101226cb95a60a229bacde4d67f0003c000f0003c00041693c000f0000009f30093c000f0003c00050d03c000f098fc00060027c00020623c000f0000c5ded2b63c0003ac88139ef093a0338f0002ccddf03f8a54370ef34221f000141eef00022396f0003eed9d97600e97e9b6c81e4f0003c00040017403c90453c000f0003c000f0003c000f0003c000f000005d0f0003c000f0000668e3131bc000605e6cc467b73fc00090e3b85d980293c000e0476438bf0003c000f0417c000f0003c0001a8bfc000f2967c000f000241c8f00010ec8e984106b273bd700f5f00014cde5061000cc80c0bc000f09272a0331a95a55509b1ad582f0000c440d2f64c641f2252048cf1b6105b1018186e40c1aa9017610c26053978db7c0002150bc00080af32d55806164305b30cf058f94c404ea9808f440dc71823c000f0003c000facaa80a920837c000e315ac43f00151c1bdf000000800230bc000f0001ca4aa1857c36ef0002a23d50273c000f0003c000f0000c649f0003c000599cbc000f0003c000f0003c000e8dbbc000916afc000f000181e379b63c000f0003c000e00bfc11942977c00058c93c000f000200f7f00006692f0001653bd3a2285dff000252498165005cdd3b9046687993fc0009b73a4ef971a4b46726b893c00042c502155f0003c000d0995c006b945fc000f0bf0c261a225766b4f0000e69f50455d40130777c000f0003c000f0003c000018dbc000602df81c0f86d1e0f0d468122ed9048bc000f000185964b95d46930553a037a4b4bbc000f0003422ef0003c6b9d5a6fc000c05afc000f0003c0004164bc000c0579ed75db4e7c000f03a3e5227077fc000f000180edd3bbe8170f1b464d63db851c406c1676800f806828328c037f01ba132e725d3d0f1c4388f00036d33e1a35c5b8a8bbfaa4c80aa425677036f2e2c3b7940326d0aa22e6c11b21d2b2f) else (0xf0003c000f000105b0f0003c000509d6012ff0003c000339b081f6105ebc00014bf5c4718889381b2a061c813ef0003c000b46b7c000e082fc000f0000839c70785234018823c000235ad03f4f0003c000dbb47c000f0003c000b102e16eda0377c000f0c5bc000d571f2a3ef00022e3b81b4bc000f0003c000f000000eae567b43436116fc000f0003c000f00020429a0effc00021312423b83aed81b57b767253af0001eb25f05dfc0003b86a0548118c9e547f0003c0002094fc000f00014d0462fdbc0000073b42b3f0003c000f0003c000e3a87c000106d1a2ee10e1c42c2f0003c000f0003c000f0003c000f00020311f00020095f0003c000f0003c000b90bbc000612384d54f00014ca3811f7c00020934805af0003c000f0001e6d9f0003c0003144e85d7c100fc000d3a0c057f3191fc00020faf03795502fc000b19dfc00051057c0007179483245b7340597f0003c000f0003c000958cbc000f3415d62bb8bb2a055f000243b3299a746ba910e0465df0001c5ff3008463d25097fc000f0003c0003007fc00030f3cc4dcf00029009637c6062df00028072f0001c251f0002c54bf0003c416513a7c000851490038f197bc00001bbbc000500ab64eba0ef88524a9b47411bf00028d15f0003c000f000345113a6bfc000001c0405f79b3904d3f0002e563402e50688110da4e395a9a48c35608ac66807543f4314f2b6a8ba0d031092c970cf4c44df0003c000f128b468ef00008598b19efc000f0003c000f0003c000b3bab0e1f10a024807d086fc417105094589f19080e6b92ea00011e17a685d18a699c58661163231a8b090026df07cfc000a460304d1f00014ecac307e8145f0003665a49767c000f00000477f0000850ff0003c000796c4261af000384c5e9b78024af0f4a846b317af8565c142a0b5bf000101e9f000316f0f00034dc15052a055be9890c0da30c1fc000f00008a57f1ac3c6e6094b62e84f000086c941223c000f00004663f0001c5ae71bcfc000aa6cfc0007398ec0d8f00030352f0003c000f202a8630f1452c2e5317f642a2d03b902e9801ecc49b41517005ea14d821aaeb78340a5e0b04c5e1cba510e3fb59006e03f000029b1e9b87854c8b863c27082fe9c0fa61047c000710b88619c0f43c000d0ad7e233f0001d5b060d41015df000012f9310370232f9aabc000001f406e2999daca51188ab41741b4fed0064391a0ea472fe423c350a3fc000f0003c00018ef3c000f4c9b83c1a224ce2b550396c369f0000ce548166e664bf0003c000f0000c353f00028318f00010349f0003c00032dfe021669b7fc000f0003c000f15e60378803e3c000f0001c060f0000026ef0000ccb271027c000f0000540e81b8fc0008190cd4c6f0003c0000b76101d3e3901ea20f533ca9a4f000381ae04ba8d33111639)))) else (if j<8 then (if j<6 then (0x28eae2b86fc000f0003c000d5a6686130b7b7c000304b90452f0003949cf0003c000f000342c5f0000465c30c7fc0003059bc000f000185a893bb10163a3570c5eff00030ea7e05a60e7a3b7da46ccc196016caf00006af8207ef260ff0000c158f1776257df00026613702bbc000a30c3c000637f26e2e41a6e566a60187c000f0003c000f0003c0006890ed33d695c7c000f98b385bb1a6138e4af0003c00080e624189f0000c5acf0001c8840000844c84070940bb613f48c57406720c0af0001c332a97d14418e157929a3f13dbc00040a21c116386c36533b8db3c0001a8d0e68c64bf3c000f000000fcf0003c0004b85885c5222bd653f70fbec1b8f000145a9c0607c0003310286fa34ca0829cf0003c000f0003d533f0002cbda63aa10ea0f0003c000818bda23a30ebbc100a49875327f0003c000a957f91a55040840d55a9b7c00090cdfe61bb0e29833ff0c4d448bf0003c34d058dbc000f0003c000f0003c0008088a0568f0003c0009329704b7c3847c000f0003822010f5ac0baf0003c000f00014475c150f5462c030fc000f00028408f000392ebf00026dc414cca0e5170ee3d41841ad7c5b2f0dc4253ec4c2800aab1a4408a042287c000f000245ad917598345559afc000f4c7104ff601fbc000102d5ce9ff0003c000b159a81c61469f65edf00024bff7133014f6122b3c0005567ea6be30bc802481084fc000f00020276f0003c00068ffbc000f0003c000f0003c000f0003a55471910a537d9b27c000914e3a6c2d0143c0003120129f5f0003c000812e605636b59cea0020e43c000f0003c000f0003c000f00000e1802963c00041563c000f0003c000a089a8094f000366b8f0003c000d1a77c00090ee982f523547c000132b904578a867c00060dd3ea27f0003c000b08ffc000f00028e0634608c3dd50503805978b3dc373c99c612b9705efc000606b7c66df0000c520f00034b57f000243f1b147fc00083a1bc000f15bc48a40b92f055df000303fe513e86612f0003c000910d1c5a6f0002e9f9700e7c000fa7db826494b29d6d6f00028250f000186b30003bc000b56b980a3f00000eb742f3aea58f0002889a89571e17230b4cd3baf0003926af0003cdca0053d2a3bc0eabc000f0003c000319f8d61e50098415955a7646ecf187bc14803096213da0fca403a69a4dc2421229d8e6ac055f822d92ef6c51d6296e42d6c0adf03e400fe542fb51947c000813c440cdd13d604a5a297d069f98ebc865f0484240f2717b3c399d006fc000f000386b48048e04003032b4473051630129f0003a67e919d3c00091847c00048eb24260000bbc000f0000231f1954943b010637c0004074bc0007a83f84fec0f1acabbf0003c000817e3c000f0003c000c39cfc00061aee62bba11cbcec0f000262f6517d00ece903668082) else (if j<7 then (0x70d33c000507e0404cf000202cb70023c5f6f0000edd62388fc0007a6a30401ba827c00084b62c0c8e15aa8459f9502c13bb19f3c000f000355944084500d760393c000e0e0125cdb1bc026f4f00028a523024fc000f00018252d9807a4eda0c68c4b0f0000c430f0001421d987d2068779a1fc000f0001c65bebbf20537e0f47c000f00004d70113de0dbff0003c000f0002c43710c2296b550fc0ca63f59a481cbf00036e6319343c000f0003c00010100440a038c80d721145441a9a8facaa14a3727820a412554bac7192f489e756b32338c49ac459c504df8bcb818050581b1ac5882a10603c000014b7c000db78bc000f0003429ba00b08243f00036dc8309adc042899b7c000393abc000f00000624d0352e5e740b28812a13b188595604b39211e9967c000f00002a0df0003c000c508a844ea3087c000d0fa4d3e221364c24c618bbc000f00024510919fe118a48c8fc000710a28e48f13760c1e288c1c1241034404e8410b3c000c18d641f938b368c7e63603c00090b88c61690b38461af000140a01acefc000f0003c0000176bc00080914ae25646c40673f1119e31e20447c000f00004497a1a53054010fa2a4f9f0003c000f0003c6224976fc000f0003c0008997086ade0f8a44de63ace4394f0003c000901afc000f00018376f0003c0008038d65f2a38a7c000f0003c000c0867c000d8810c5d8c83ae820c9176fceee10b53c000f00035c50317dec44bc0bac232bf888e2207f000106f8f0002e33ff0003c00001abd46a9f0001c550f0003c000097586652109b202c3f000341069066c013fa069fc0003168ec535e13ae0599f0003c000154b7c00053b87c000b1beea6633295bc526f06bfc000c37ec4344f0003c00060dad082ce870129f0f00002695eb4efc000fb83fc000cb84e1558f0003c000f0003c000538e302e491993c00038454805dc1b6460b44195aa5e2f00004022f0000c431f0003c000515101610b46e7c000f00010a5cf000102c67034142e8c58ed5597f0443c000d0587c00023956c454f00026668b117bc000804e4818e114248e4e4042742314953701dbf0000113bd0bfe010d5073c01c4d15d50e6ff01abc000f00036a8ef10b6a675f00022a8923af24294322f20da9e97fa80d6dbb8b44d0f0003c000f000144f3e1a07c00040acbc000b5b4206e7412bec50ce040695fb9166bc49ff893744a6f0003c000f0003c00094befc000d35f283adf0001e63be1b1bc00074ce7c000f0003c000f000345640155b4ef1612d501b7f0003c000f00036524f0967c000f0003c000115b70891f0003c00030870042bf0003c000a2150e9fdf000208b4f0003c0005124a8d7610a33c21480953c000312fa46f72120fc00010267c000718df62bcd1a5724d76147b8e70d498102d8c39a505e2503c48c32f000) else (0x5d031e78caa80e6294c74ea2c1707c000f0003c00081841c5cbf0003c00080dfde69068640c171106590003f00000032c0c1bc000215a7c00071a67c000f000385c9913bac52370ae7c000e5677c000f000044f9b0cebc000f000325d7b52274a5ecb93fc000f00038e785031e00f3f00035643301f24e80f07156de86103a40a61126160e76132bc42f21a860331e95ecc603e02254287217104092c389f469ef0003c000b170a425bf00036a31959b146e089837c000c3acb12c10104bc00033a6c035c51a15ced880b37c000a1a0211b4a040d41a3a298545fa6300bc000f3883c000f000000b8f0002cef0f0001460ef0003c000f00006e64f0003c000a0a056d36f0003c00015513c000610f7c000f0003c00061a5b260af0003c000f0003c0009bbe400cbc2f3d0346f0001533af000283a6e3549dc56f0002c466f0003c0004861f43fab32efc000a3817c33680059a24ca1113c000a193fc000e1b098445495040354f0003c00085399168382e23c000b0e9c80e0f000243bb70c87c000f0003c0007086bc000e0095a9b8f000048bbf00008c39f0003c000512f20192f0003c000f000341de819e5e1acf000182a3f000081daf0003c000814c7c0002084a80d2f0003c000b53bc05032146f45e0905810315f0001c8c1f0003c0006b9c3c000f0003c000f000000c9f0001846cc0ee4c41af0003c00061723c000f00038474f0003c00091b2bc000f0191ed52778c6c27f1021bd6ac6091dc073602378c2419876c0d3f0002533e90be1c661b4a2e40bff0003a58682f4a83b1f00020156f0001c2f4f0000037cf0003c000f0003c00041a600ebd5048141bb23ab7c000d117c44e3f0003c000b1afbc000f0003c000a02c713dff0003c000f0003c000f0003c00010decc2d7011e3c00061b4fc000c0e37c000f00038330aba1ec15a981b453296979bc00030c74e5e9f0001852f90c0fc000d0127c000f00030e9df0003c000e1863a6648016305e4014f7c000805a3c000f0001c3dff4d48854d52f40530ff0003c000f0003c000f000342aaf00010ef8802fa4625d108bc000d2313c000d88e7c000729420241409ebc000199b8cdef80dbe0646aaef1805bf09dc4585f000306a45004fc00092bb844bdf0002404a12d61ca5a10a92060cb51b3ce4232ff700b38400040811b97b29a18199bc553b11ffc000710cfc000f0003c68bf00038c199956fc000f385e92ce88887c000f0000c3b4f0003c000b049fc000f000103eea585f531d2b4e1c09890c5c82f7f00025145f0003c0003110fc19df0003c0008303fc000f0003c000f0003c5c0f0003c000f0000e66f11a0bc00088cebc000eb502662ea11a3c64ef0003c0004351c8519e22d4059ecb5d084a810fef01d07b76fc000f0002c43240f315107f0001621320ae24adb83a37c00))) else (if j<9 then (0xb405baa528c994f11185f000085d4f0000e156f0003c000208114210f0003c000f0003c000f0003c000d2df7c000d0d2c41414059fc000e18268055d029c6a3df0001453ef000246d0f00024138f00006564f00018c36b18a72e72104ac4d82b07d614b1917cd01339516b4533c304f01d98025812f48173c4015f00032b244305c8c2730daa0262f0824e184f0003c000f0003c0008133e0ebff133608b6c0c07c000f0003c000f000303e3f0003c000357c20e68f000206dbf0002419014ced836c8980bea42c09cfc00030665c890f0003c000f000286a8409a8019481a83829dc43968bf8f0003c000f0003c000f000242c8917eea2f07ba1bc0006815bc00003670c023135a3c000f0003c000b223b8c09f000011b8f0003c000f0000030c11083c000f0003c000f0002c2d5a466811472079f4590dba4e4b61a999e830af8577c0004106fc000f0001c357f00018c14f88813e8833063c000f0003c000f0000835ff0000006cb028bc000f0003c000f00011e97f0003c000f0003c000f0003c00020697c000f0003c000f000083f6f00010069f00010653f00024206f000380b6f05f3e6c300a54d190d0863e33992e2944abf0003c1eff0003c000f0003c000f0e8b22124145f114a03a8d02dbf00024183298aaaa68087dac3abe09108164053dfcb64c05b3c000d0763420ff0003c000f0003c000f0002c61cf0003a1b819473c000f00038467f0001c1c1f0002c6ed0887fc0008114f8ba1f0003817ed0ba94555f0003c5ccf0003c00022e27c000f0003c000f0001266a0080453e3f12efc00051ba595a000e11810ff0003c000f0003c0008496bc000f00034b59f000146d6f00028bf7d0cbd43af710d7ceaf2135e439ef0002ca4d5058b2259f0003c06df0003eddc7b4d2c37ef00008e58718efc000300dbc00053013c000f0003c00090dd6c1cc20bf7c000b594c4269119c6c06ec06f1623cf0003c00038cdfc000e15d12686f000008b8522ad2805514f1ce6e5399fc000f0003c000f0001011f409754d778115501e099b33c000f00035303f0802405200c67c00034acea69641a13c000f0003c00050ac5caa6a95b286b850fcfc000f00010a4f20c6f863e8227fc000b8c884ad9009626b271da21c19784b77c000d1213c000d0a0fc00030bf883c3f000081d5a4f67c00000b46eb9621197c000c0abd61a110a9c4e2131458c2dfc2ff34676f0003c19a0110445c3629278067f0000e600f00020351988bf4e4ff0003c00013b090442f0003c000f0003c000f0003c00041b38828b35a2fc000c1b96c365f00018312f000251ae40e9354834033fc000f000143d9f00026d2d60e146a24315b3c1fe68bc52203239350660b2d71d69cdad0382b030448c2efaa82385f0f000169f290d6e21aff0003c1e824a8c4144f3a990128104) else (if j<10 then (0x7fb8372e0b25e21e72f4583cd41133c29ee132fd2a632e2e804fc0ce7c000c4f6fc000f00000686f356e13da60a4c457338857810b6496f4a5355bad03ea00d3d6b38f0001857bf0001848191487c00053b0c01f063ac0805c38c6546ae54aeb049e51900534b613f2e5852185e825ac0b304ecff0000e258511b58e9941033c000f00030c6e9137f40b4f0001c3dba078bc000506b3c00035686003bc88efc00014ad0c32cc37c08001f000202adf0003c000799d3043c1883bc0008b841e2f3f00016dddf0003c000e03ffc0006a8cfc000f0003c000f193388c3f0001a262422e5cee280fb7c000f000004a1f0001025cf00036b2391143c000f0003c00028cd3cec4d3ae1930202983866af0b02c883b0d2bc000e1923c00010e07c000799e003357a688c65aaa9b3c0002372e9518d02f2ea30f1437c000f0003c000f0003c000dba07c000f000202f1f995904ae60633c000419d7c000f0003d186f0003c000f0003c4b1f0002a52e7051acc264b871cbe2f0003c000b19b3c000b2fd3c000e0d77c00039bea0320f0003c000f0003934cbb7a9aa04c19526b2b008e90395e123e856bb999682e3b2debc000f0003c000151424ec750f83c0007118a8044c1267c000f0003c000f000344f4f0000447bf0003c00000d67c000f0001410ef00030504f0003c000f0003c487d46ad4562f0003941fa301bc000f0003c2f0e38fbc000f0003c0006080a29fff0003c000f000305d2e878e5491249116e79f3bcb6107c128fc00021b0c84daf0003c084f0001400cf0000e188f0003c000f0000415000b4246b6817544282f00036a18f0003c000f0003817f61415cd4f899f1031cf0003c0009107cc3f7f0003c000f00024554c113fc000f0003c000e0051802b81b03c00095bc4c1540b733c000915f94683f0003c00001b73c000a0d60a5ddf0000ce989039fc000f0003c000502a3c00033917c0009a8a5858722d55c35a4124662e5b4b018493f0003d545f0003c000001d10c07f0002ceedc55d10dbef00010113f491c04f830277c0006120a062b898fd0527b1169888cf0003c00011bc4818b8a937c000f000344e790a43c000c1b1202c7a9a0569b5f000280ebe01e305c7f0003c2e7918abc000e2ef3c0006359041d4a2d8fc000b4ba121fe058ea16f2f0002c225a22b4463c82e7693e0f000301c901966c8b0d9883d245f0003c00093014661ca07b083a080423c000f0001667ff0001a3531539fc000f0002a67bb1836c5ea54a9ec04e61b1ec0bdf00028c4bf00024031f00000b86f0001061f004f6066b3468bc000f07954dfac16e402faf022fc00091af4c2abd125b8c38700d40c4463703c0002bb13c000db9aec69cf0003d1ba20affc000f0003c000f0000c53bf0003c000b9aae0104f0003c000f0002c2a688b1406a700d8405) else (0x3c000f0003253dc19bd8e6d048afc00070821811c635bee1f7f00000460496cbc037d0d8fc4d2e01dc4360d1391854620c01413cc0cf061f3f0002810781473c000103c126e5704d8e2c710d584463f0002957542e9f03e764ab422e472270cbaa810abc567d18f484c2c316c61a3f949fc000018d00e04108928e7e633ac468c6387905b594ba7e638387e3c000f0003c00039bf3c000f0000c631f00028205f12d21e10f0003c000509f3c00070c8fc89bb026ee542a493a450ea1bf10c0e73b43c000f0003c2f620f7bc000944e7ae5811bae82edf57e6e1fdf000205494127600a1f00014d9fb08dbc0007011e665033948c131f0003816a619c3c000f000384b6206990669e129d4246708abc00070a45a6c8f0002c36271853c000f0003c000f00028cecf00001530f0003457df0001d29c60b73c0005a7e3c00050cd3c000f0003c000f0003c000f0003c000e16dbc461d214f440fe3a97c000f09eee5f6d08d26ec203047c000f0003c000b58c5c4c3f0003c000b30d3c000019ebc000f0003c000f0003c000116ebc0000136146d4e39274518114a640e1f0003c000f000221a413042c0c0604eb2ceaf0003c000f22dfc000f0003c000f000183ffb018b92f5f0003c000f0003408fb8323c15c609d200f64146bc000f0001041ef000183b5f0003c000f0003c000c293381494020e82a1a11dbc000f0001cdc8f0002847e8135ba67ab05d7c39ae0a4843d8236c445068508e4383516f506dff4cf08076a4fd24195f0002cd4cf0003c000c1280ed3af0000c4b330f6bc000209a202a0f0000434712957c000f0003c0006124002d935a2801fff0000c2a513840c030e0433c000608dc46f6f00010ed6f87c3c00010cafd311f0000023009727c000b9963c00041a40c423b95ac8e775293bc000e09e7c0008064fc00030a2bc000394e7c000f0000aa8d69b06856ef0002a346f0002c1789a6d24228f0003c0001a88603d4146aba2c42b95bc000f0003c00030c3c8405a13b348b2a83328121bb87629b0f07cb842432e1c0652729234c0b10e75c59fc095fae61922a4c6020007b83551acebc000106c053def156842ba016f08019f000248beb0317044a31192c63f0131e81b1f00008396007f44135d2f3012c2ea85dc046a3714ddf0c87d5aefa901974382c881bc000f000386acf0000a57ee2315034ef0003c00080a5fc000f0003c000239efc0007099fc000c994584f291b5604b21223e5482735ab8298f0003e5fff956bc00070e4a41f1f0003c000407b684baf00004dc2b04c04007f0003c000c1219667dc1)))))
def genData10 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x4a47444342412c292827262321201f1d1c1b1a1918175910ecdcd0ccc8a48c74706c584c484434302c1814100d6443b3734333229231d1c1b161312110d0c0b06050403590ce8d8d0c4a084746864544c40342824181408054443b3734333229231d1c1b161312110d0c0b06050403590ce8d8d0c4a084746864544c40342824181408054433a36343128211d1a191513100d0a0906050201510ce8d8d0c4a084746864544c40342824181408054433a36343128211d1a191513100d0a09060502015108e4ccc09c80706860483c3028201810080124239333027201c1a18120f0c0a0806040200492d25191510b8aca8a494908c7874706d04846432d2b282522211e1d1a1934fcf4e8b4aca0544c409483f362d252221150d0a092d18f4d0ac9478744c341814b453c332a241e1c120c06042c8878682818086413b37343332261f1b191817161312110d0c0b060504035d0904e8d8d0c49c987c6c64605c544c4034282418140805743393836343126211d1a191411100f0e0d0a09060502015d0ce8d4d0c4a07c746864504c402c24201c181408055433a3633323128211b1a19151211100b0a0905040302015d08e4dcd0c8c09c806c6860584c443c2c282014100c0801742393633313027201c19181512100f0c090805040201005c00393365b3830eae12b7a8e264a3b2159f01ce9b319f98817095914b91c0ec8bd0918620328030018003ff51ffc87ff20ffc43fe52ff947fe41ff8c7fe21ff883fe10ff54bfd51ff507fd31ff487fd20ff443fc52ff147fc41ff0c7fc21ff083fc10fbc87ed21)
def genIndex10 (j : Nat) : Nat := if 5 ≤ j then 0 else (if j<2 then (if j<1 then (0xf0007800201e1060459547800242bd6106f0002024d83e5e000f0002a907e3e3e000f00078003c000f164d148780024049b2a6f00078001d34f21eb501878003604bca2ff07ef8003c000929cf0001808bc00071cc82c6557ebc001e10af00078067c001c159f000780001086864a551078002c0d38074e900f8001a40b60abf000583ffc001e000f0007800081cf402af000302b3c00181acf0004d6abc00120ca002d403caab2062ad4151f8003c00141f5e0985088ac2c5e000b0edc83438331e00030f2617c7c000a096e0d264568836e554fe2e38959641509167f000199a9c20589a8f000101948489666c0008e083bc001e000f000596efc0010278e0367800200d182693011c568c0198e27ef0002871ecac6157bc9549a4f3c001a04452d3f8003c001e0002096892bbc001e000f000485fbc001015de0fc30603c001e0006a1878003c001e0007143f8003c0005236f4afc294343736002b100f800323ef816e4945e0018548de000f0007a74f0334803bf000584dbc000d68df00078003e2d7e000705ef8000c437e000db4ff8003c001063710a49044b6077e000d021423de8cd64298f22338103c001e000f000219258c00221810482145f139be000a8e3903dd449729fea06c32659a3f505f812d8b827701abe000b01a7a8d3c001e000a08c6862aec5be0007823689360219e000f00078003c001e000f00018a20a55880ebf00078003c001e000008cf8003c001e000ca7478003c00182a1f00078003c000e1aa21537800301d58268e83d78003c00126abf0006a0b5c326717cfa62f8001a8fde000f00019aa4d49480d6e817687bfe2d1746ef00078001c29d50c51116f8003c000129d34fb303646d41e000d11d780000102e2817024b2410cb4691a3f000188e38a27d1aa60b63946fc000e9a46090388736491e000a111d869fcb03e0000074d87464015e1ff72c11161f8113e000004d1d697c001e00052355a3b8030ec16518919063fc0003479331f281070499c062f00078003c0013198f00078003c001e000f00078002816a2806402205012038381020018b0e94605009c9020e00a0e140098616381802a0808c0000082281010202044800034404021c1001608500040c00c080028132480064e0448f100c089161838712140030200c2c02042092454007020418c0414089000000c040050402042000250000001828400140830600000242ce9102150010610004020008500000000208300060050928040000840203021400b300c080001400a040c2862004500042c098161c0800e0c60b08380100e1030204008100a000060220020000c20200080000030009004c0000c0000100040a500683820404b041a0420224241800000008041000200202800430080040000716100830628287001018400000800040004) else (0x2e0d3872a3f000397c14383a2350069907d104a3e0006206f8003c0016407e52bf8003c0002a28f94778002654fe00062dd78003c0018253f00070777e302d29b8030e482fc0012551f00078001cd5bc01bb07add5954207e00002d3689c6c3bd62894005a847a844de00030ee005e04325614190fbf8000933be000d8eb7800282d320a01334f8923c000757ea0f1c02c522a416958b3e780020370c02699258897510e7e11a7892003d8845de00060ae7800280e4c02bf00078000cc6de00088b09aa27c000e273f0007086903f7e000c287f80010d4d840ec035346efc000a0c8801c892b2011c818e6b15c090913a261b1f00078265815a25fff00010a6811194104f2c19ca88d386419fa097c43d002576252012df80030323e000b06fc84d4e39a65f7f00078003c00151f9513ef8003c0000220a0aff8003c001061ba052485c00276c2a9f0000c617439e25e7f0007800381dbe0002130c05b64af940843037e06124d50a035128ef8000a2a3e000e8b3500702aa3e000301c78003c001661400abf4167c000456aab02780004189e00090eaa03efc00101eef000756908a21e00024fe780030457a87b194c78003c001528fc0921892bc0016145e2d151027c0009657f00078003c001e000f00024187406d828d22a5f2707c001e02950e1789700477e000a2bec468a02742142c4bbf80004cd1e000289b78003c000c1a6d52cf800112b9e000f000480cbc001e000c52e08147c000a176f000403818059a28e606079a7680fce03d02e47017a410aa07ff000780004244e121c224f8002109141bb6232c004bc000325df000788d8007461346889c45fbc0014a56f0000083503a7f6a1780cc5a3d853be00070e40a6e0c0cea22ff00050665c39bb5d8209718003c0016183f000100dc6c0a04aff0001880bc001046710d83a7fd4201e000f00078002814ff15e3b19f8003c0017525f00078003830ac11cf109285f200b321083474b813cc1e9722be8c79492702a9805bf81878003c000a0e4f0001aa85d0ab051c6093f800341c46249c8b1b18cb018fe0005417f8003c001e1f1f0005971a41f9e000e051b048fc001c025f00078003c000a67930d0780030d43e000f00078003c001e000f0007800243fb040b209b987ead2bb054620e370118c019e000a49af80000c91406bf0003d7df6c6cc17d334f606a7c001c4b5901078003c001e1773725780034a94c23eb10608717c001c075b0a39d5a9c4c50295f902385ab4972416172a7d0011810c258ea14f70aa8848c1579025d9c6928a1c61106b3d450edcc7b11ca702b900cfc001c9c230efd16000227a57ef00078000c05d0267e02c78003c001e000f0002d71fc00180e5f000524f690b7a0ae98ec0827d440a7165e07990034826241af821df8897c001814af000780038a19e0)) else (if j<3 then (0xba256a945440da824310bdbc51a20dc28eff00078002c43a555af0003817c83d3e000f000103bbc001e0003100305c58515e000f00078002a375e000e445f8003c001e000f880f8002c2f2b47142b3541cf433dd055c08be063682a64080f0007551eca35e000b0dfc84cde39721bdf0001882b10a8661af000705d7c001e000e2a3b02d86afec0cbf000192cec24be00098082c39bc001a589f0001824528e0308c228b12a69932200505235f8003c0006111a13a40743d46be00080548856bc000151141376453f802ee1d8987b308cc126d328d40ea0079d02ab2550f0002959c252fe000d4e7884fbaa24929ef0002a7f7c4120283f00078003c0018151f000780000978a04cc05878003c001b4c3f0257800300b9e000b11cf80011121e00042bfba1586495e000b05d5030f01b8942e212780643c001e000311458252807c8903714e78003c001e00094fdf8003433ac01af85078001d0fd06a748ae48522415ea0f1849fe03e903cdd63288c278003408ee9a5f000288862baff55e415078001437436a8154e4815ac3fde000f00078236011141d97147b9a5cc3ad36a6e8c8787abc00151c6f000305cfc001646ee13d78001847be1d2785950ab1813dc11bf0001072d4a9b8291f00078003014a200364aa24497c54960b3508af8002c2878286f00008993c000e1daf00000377c001e000f0b5b80a3c001e0009234789798483e000f00078003c001e000aa467803bc000c9a68140483468119e0002031aa89a0d372166f00048963c000a126e12a1569dc0c00097f00078000c0aab182c234f8003c4f689bf50388810c0af4b1c8f00078003c000d180b53000859ca313523da3d507c1a3ba6514a4f7f800140a5e000435678001c41f16a9f000603a344abe000f0003181b00f14299f0007800002ffe000f0007800383f280c190009819a000a615bf926cd2cbc001e0008aeb45543c000a5690b45b868fc00020f80080f8001e2a7e000a0b3d80b4c3cbe000305378001c3517563f14b392d3c001e000813378001c9746439f00048398e225e000f000200bd823a8196f0001aa834173c08a213bf80038459e000f0007119948dfa20b9009ea3a094bfe000d2a678003c0004007f0006805bc001611461149424e8387a16f710fec75f81f2a59f00272d7e7c001717672387800393a5228bf0000280e027be000b02ef8003c000018caae9f5ab3c289e1e2c836809d9c97c8079613fe999fc00081b558c54809fc001e00000c4651b7c001e00038f8609d7c00160deb4e5b09c1402a85d3fabe404a7a33ef5cdf0004836fc000407ce152e01ebc001c9d5f00078003c000c512cb4ef8003c001c2723472b88c1428de000f000605ebc001262da93e78001022d222af00068543c00081ecf0001d68b035ce04b40cd90384c1304a692833b9a) else (if j<4 then (0xbc001a1fc305df8003c27941e12aae78001401200ce7101f95a3c001c4b6f00074983111d6107f000348b7c00129eef000780000d3e09d0f00078003c001669690557a4dd84294633f54fad1556c0de000f00078003c001e000f000581dc22f3e00002c6f8003c001e000f00078003c00081947051318b3c00140ef4007f8003c001e000c2a7304e7c00080213131c06722327e000312078001139de000f00038687c000a293f0007800341a9e000f000502fb944401c060868ba6d018b609bc0a6f8001511ee586f000780028303a092f0007800282e8c8e3f00058aa20105e000a0da7800381fde000710851033a34a41827ac161527c001e000f000780014271e000f00078003c00175f800c59022d0479e000212bb007bc001e0005513f8003cd450018f0000d8df6b4dea02249f3c2cec1c609c4f00078001832be000f000143a3c001e000ea9b098aa4b61656453258a6e7c001a9d4c21e507cf2b0340d2234c7da8e440cf17bf000045ab4c9be000f00020983c0002208e00a3a800c0e68158a132c0503c000203f10a938a496d5b227c9ae4f8003c001e000f00078001816e3169e029a89b3c001e000b8bd78a14c367e00039264296ac42fa26a0286e8847443de000f000780020814320632f37891fc001e000f0005a0c04c0ac0c6f00078001040ec0bc825bf8003c001e000f10af8003c001e00020d178003c001e00040b478003c001e000b352f80010b10a1adf000781f40364ea47f09478003c001c224aaa378001a275327a2067f01d91cd380640a3309857c001117d144aa8327c000a10fd0c4e19336b5645c95ae91069583da026da83f58151420bf6a214ce481c3e0f3812a903de45096cc10279f000406fba0cd21c914a80167a622300ec712d487a38960a2941113c8713944686a088b878003c001722a2ae58ba73c000a57b606d7c1c6e0e1e000d91bd02d30185e000f0003c7e3429fe5d2e127392f7c001e57950b978000c39d0256f08580137c000c2974135f8003c000a4b1aab32d1ce0078246d38c1f80004143e000f00078003c000410e431594679639282a21041f8914c298225ff00078003c001e0004146780010398c548e236728c68504029ff00019467c001e000f000704ffc000a219f00000593c000e010f00078003c36dc087309978003c0008408a022c88fe0469e000c084f80006aa4d22cf00070559c537e0002004004b3c00181f6f00078001017f4204f000780039337e000308fb29bfc001e000f05978003c001e000f000586ad04df3014e2eb58a9fc001e000d92bf80005537e000f000780020426b47c005c78003e28fe000234678002c13989a9e4177823d412be000d066f8003c001c06ef0000a314e2fe42509155f80010b17e00010a5f872b61860a4298d5f8003c0012160f00078001803f456) else (0x2803be163c0f07800201afe000512cf8003c000223240de7800185084511f000188dfc0019568e0c378003c001e000f0001a897c001e000f0004c1f1432e285cb018f8003c0012231394a8012083afe000f000712c))))
def genData11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def genIndex11 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x1e01e01885905721e0c4b5e0185ba27e01e01e89e01e01e01e01f32d4549be01567f6f50a62a103e8e523469a2e357615743e00aa4e4cc34a1b573518a2ce28900541f4e018129e00717e01811d6aee952de00a9dc01e17881e017358aeb25e00b2be01a97e00eda109115e01e01803a33e00a21775e01e01e01b6981d0ab161e00e922ccb27e01e00e13e017a852f88da8330e107e00364404be9e01cb3e012a0353e01e012a7e01e01e00606131e01e01e0020e91d40be00209e00031e008a9e0101fe01e00e23e00b5cd13a25e00b480093b084010500001bd0c10200720034c021cc01)
def generatedLevels : Nat → Packing
  | 3 => (7,8,7,0,0,6,0,genData3)
  | 4 => (87,7,7,0,0,10,0,genData4)
  | 5 => (195,6,7,0,0,13,0,genData5)
  | 6 => (462,5,7,0,0,15,0,genData6)
  | 7 => (1061,4,7,0,0,17,0,genData7)
  | 8 => (1789,3,7,0,0,18,0,genData8)
  | 9 => (686,2,7,0,0,17,0,genData9)
  | 10 => (27,1,7,0,0,12,0,genData10)
  | 11 => (1,0,7,0,0,0,0,genData11)
  | _ => emptyPacking
def generatedIndex : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 2 13 0 8 3 1 genIndex4
  | 5 => lookupWord 32 192 5 14 7 3 genIndex5
  | 6 => lookupWord 83 496 6 15 8 3 genIndex6
  | 7 => lookupWord 220 1315 6 16 9 3 genIndex7
  | 8 => lookupWord 481 2886 7 18 11 3 genIndex8
  | 9 => lookupWord 778 4666 7 18 11 3 genIndex9
  | 10 => lookupWord 307 1841 7 17 10 3 genIndex10
  | 11 => lookupWord 23 139 7 12 5 3 genIndex11
  | _ => fun _ => none
def qF_ : Forest := ⟨509,11,fun i => generatedSamples[i]?.getD (0,0),generatedColumns,[[], [117], [66], [66,117], [82,99,116], [82,99,116,117], [114,99,84,117], [114,99,84]],generatedLevels,generatedIndex⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP3_0 : block qF_ 3 0 7 = true := by
  apply cellsBlock (ar := 4) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB3 : block qF_ 3 0 7 = true := genP3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP4_0 : block qF_ 4 0 87 = true := by
  apply cellsBlock (ar := 5) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB4 : block qF_ 4 0 87 = true := genP4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP5_0 : block qF_ 5 0 6 = true := by
  apply cellsBlock (ar := 4) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP5_6 : block qF_ 5 6 21 = true := by
  apply cellsBlock (ar := 5) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP5_27 : block qF_ 5 27 96 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP5_123 : block qF_ 5 123 72 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB5 : block qF_ 5 0 195 = true := (@block_merge qF_ 5 0 27 168 (@block_merge qF_ 5 0 6 21 genP5_0 genP5_6) (@block_merge qF_ 5 27 96 72 genP5_27 genP5_123))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_0 : block qF_ 6 0 82 = true := by
  apply cellsBlock (ar := 5) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_82 : block qF_ 6 82 96 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_178 : block qF_ 6 178 19 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_197 : block qF_ 6 197 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_293 : block qF_ 6 293 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_389 : block qF_ 6 389 73 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB6 : block qF_ 6 0 462 = true := (@block_merge qF_ 6 0 197 265 (@block_merge qF_ 6 0 82 115 genP6_0 (@block_merge qF_ 6 82 96 19 genP6_82 genP6_178)) (@block_merge qF_ 6 197 96 169 genP6_197 (@block_merge qF_ 6 293 96 73 genP6_293 genP6_389)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_0 : block qF_ 7 0 5 = true := by
  apply cellsBlock (ar := 5) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_5 : block qF_ 7 5 96 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_101 : block qF_ 7 101 96 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_197 : block qF_ 7 197 96 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_293 : block qF_ 7 293 96 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_389 : block qF_ 7 389 96 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_485 : block qF_ 7 485 6 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_491 : block qF_ 7 491 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_587 : block qF_ 7 587 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_683 : block qF_ 7 683 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_779 : block qF_ 7 779 65 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_844 : block qF_ 7 844 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_940 : block qF_ 7 940 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_1036 : block qF_ 7 1036 25 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB7 : block qF_ 7 0 1061 = true := (@block_merge qF_ 7 0 491 570 (@block_merge qF_ 7 0 197 294 (@block_merge qF_ 7 0 5 192 genP7_0 (@block_merge qF_ 7 5 96 96 genP7_5 genP7_101)) (@block_merge qF_ 7 197 192 102 (@block_merge qF_ 7 197 96 96 genP7_197 genP7_293) (@block_merge qF_ 7 389 96 6 genP7_389 genP7_485))) (@block_merge qF_ 7 491 288 282 (@block_merge qF_ 7 491 96 192 genP7_491 (@block_merge qF_ 7 587 96 96 genP7_587 genP7_683)) (@block_merge qF_ 7 779 161 121 (@block_merge qF_ 7 779 65 96 genP7_779 genP7_844) (@block_merge qF_ 7 940 96 25 genP7_940 genP7_1036))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_0 : block qF_ 8 0 17 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_17 : block qF_ 8 17 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_113 : block qF_ 8 113 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_209 : block qF_ 8 209 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_305 : block qF_ 8 305 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_401 : block qF_ 8 401 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_497 : block qF_ 8 497 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_593 : block qF_ 8 593 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_689 : block qF_ 8 689 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_785 : block qF_ 8 785 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_881 : block qF_ 8 881 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_977 : block qF_ 8 977 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1073 : block qF_ 8 1073 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1169 : block qF_ 8 1169 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1265 : block qF_ 8 1265 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1361 : block qF_ 8 1361 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1457 : block qF_ 8 1457 8 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 1)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1465 : block qF_ 8 1465 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1561 : block qF_ 8 1561 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1657 : block qF_ 8 1657 86 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1743 : block qF_ 8 1743 46 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB8 : block qF_ 8 0 1789 = true := (@block_merge qF_ 8 0 881 908 (@block_merge qF_ 8 0 401 480 (@block_merge qF_ 8 0 113 288 (@block_merge qF_ 8 0 17 96 genP8_0 genP8_17) (@block_merge qF_ 8 113 96 192 genP8_113 (@block_merge qF_ 8 209 96 96 genP8_209 genP8_305))) (@block_merge qF_ 8 401 192 288 (@block_merge qF_ 8 401 96 96 genP8_401 genP8_497) (@block_merge qF_ 8 593 96 192 genP8_593 (@block_merge qF_ 8 689 96 96 genP8_689 genP8_785)))) (@block_merge qF_ 8 881 480 428 (@block_merge qF_ 8 881 192 288 (@block_merge qF_ 8 881 96 96 genP8_881 genP8_977) (@block_merge qF_ 8 1073 96 192 genP8_1073 (@block_merge qF_ 8 1169 96 96 genP8_1169 genP8_1265))) (@block_merge qF_ 8 1361 200 228 (@block_merge qF_ 8 1361 96 104 genP8_1361 (@block_merge qF_ 8 1457 8 96 genP8_1457 genP8_1465)) (@block_merge qF_ 8 1561 96 132 genP8_1561 (@block_merge qF_ 8 1657 86 46 genP8_1657 genP8_1743)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_0 : block qF_ 9 0 1 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_1 : block qF_ 9 1 78 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_79 : block qF_ 9 79 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_175 : block qF_ 9 175 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_271 : block qF_ 9 271 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_367 : block qF_ 9 367 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_463 : block qF_ 9 463 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_559 : block qF_ 9 559 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_655 : block qF_ 9 655 6 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_661 : block qF_ 9 661 25 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB9 : block qF_ 9 0 686 = true := (@block_merge qF_ 9 0 367 319 (@block_merge qF_ 9 0 79 288 (@block_merge qF_ 9 0 1 78 genP9_0 genP9_1) (@block_merge qF_ 9 79 96 192 genP9_79 (@block_merge qF_ 9 175 96 96 genP9_175 genP9_271))) (@block_merge qF_ 9 367 192 127 (@block_merge qF_ 9 367 96 96 genP9_367 genP9_463) (@block_merge qF_ 9 559 96 31 genP9_559 (@block_merge qF_ 9 655 6 25 genP9_655 genP9_661))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_0 : block qF_ 10 0 2 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_2 : block qF_ 10 2 25 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB10 : block qF_ 10 0 27 = true := (@block_merge qF_ 10 0 2 25 genP10_0 genP10_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP11_0 : block qF_ 11 0 1 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB11 : block qF_ 11 0 1 = true := genP11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genTables : checkedTables qF_ 11 := by
  intro k hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact genB3
  · exact genB4
  · exact genB5
  · exact genB6
  · exact genB7
  · exact genB8
  · exact genB9
  · exact genB10
  · exact genB11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genGeometry : graphValid qF_ (boundsBefore generatedKnown) = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowGenerated : Lower true (varsX 509) (qG_ 509) 12 :=
  lower_forest (g := qF_) (i := 0) (hints := 2)
    (before_sound generatedKnown generatedPrior) genGeometry genTables
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_meta_55733.ForestCore
namespace PEqualNP.Outside.L_meta_55733
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds ForestCore
def graph (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0,2,0,3,1,3,0,4,1,4,2,4,0,5,1,5,2,5,3,5,4,5,0,6,1,6,2,6,3,6,4,6,0,7,1,7,2,7,3,7,4,7,5,7] : List ℕ).length / 2,(List.ofFn x).getD (([0,2,0,3,1,3,0,4,1,4,2,4,0,5,1,5,2,5,3,5,4,5,0,6,1,6,2,6,3,6,4,6,0,7,1,7,2,7,3,7,4,7,5,7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0,2,0,3,1,3,0,4,1,4,2,4,0,5,1,5,2,5,3,5,4,5,0,6,1,6,2,6,3,6,4,6,0,7,1,7,2,7,3,7,4,7,5,7] : List ℕ).getD (2 * i + 1) 0) false = true)
def coding : Fin 8 → Nat := ![0,1,2,3,4,5,6,7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def roots : List Sig := List.ofFn (fun i : Fin 8 => inputs.getD (coding i) zero)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def codedGraph : Sig := 0xfffffffffffffffefffffffffffffffefffffffefffffffefffffffefefeeea0fffffffffffffffefffffffffffffffefffffffefffffffefffffffefefeeea0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem wholeBound : Lower true roots codedGraph 13 := by
  have h := lift_ok (u := true) (ms := fixRows 2 0) (raw := roots) (T := codedGraph)
    (xs := [(inputs.getD 1 zero,8,10)]) (by decide +kernel) (qP_ _ (by decide +kernel))
    (qP_ _ (by decide +kernel)) lowGenerated
  have count : (([(inputs.getD 1 zero,8,10)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [count] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def sampleInput (r : Row) (i : Fin 8) : Bool := bit r (inputs.getD (coding i) zero)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sampledInput (r : Row) : List.ofFn (sampleInput r) = roots.map (bit r) := by
  rw [roots, List.map_ofFn]
  rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sampleCorrect : ∀ r : Row, bit r codedGraph = graph (sampleInput r) := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def signedNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem binaryLower (C : Circuit) (fit : FanInTwo C)
    (comp : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = graph x) :
    13 ≤ C.gates.countP (fun g => !signedNot g) := by
  have goalEq : (execute C.gates roots).getD C.output zero = codedGraph := by
    apply bit_ext
    intro r
    rw [← b_read, execute_bits _ _ _ (fun g hg => (fit g hg).1), ← sampledInput]
    exact (comp (sampleInput r)).trans (sampleCorrect r).symm
  have out := get_rep (u := true) (execute C.gates roots) C.output
  rw [goalEq] at out
  unfold ForestCore.Repr at out
  have pg : bit 0 codedGraph = false := by decide +kernel
  rw [nrm_id pg] at out
  have properGoal : proper codedGraph := by unfold proper; decide +kernel
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := true) C.gates roots fit (by simp) properGoal
    (out.resolve_right (fun h => h properGoal))
  change k ≤ C.gates.countP (fun g => !signedNot g) at hk
  rw [nrm_map (by decide +kernel : roots.all plainWord = true)] at sub
  have step := list_run run S.toList (Finset.nodup_toList _) (by simp)
  have ready : supply true (roots.map observe) (S.toList.map observe) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, bank, reach, hit, paid⟩ := contraction (observe_proper properGoal) step _ Reach.start ready
  have lower := wholeBound q bank reach hit
  omega
def upperGates : List Gate := [⟨.or, [1,0]⟩, ⟨.or, [5,2]⟩, ⟨.or, [7,4]⟩, ⟨.or, [4,3]⟩, ⟨.or, [11,2]⟩, ⟨.or, [7,6]⟩, ⟨.or, [13,5]⟩, ⟨.or, [14,0]⟩, ⟨.or, [14,11]⟩, ⟨.and, [8,16]⟩, ⟨.and, [12,15]⟩, ⟨.and, [9,10]⟩, ⟨.or, [17,18]⟩, ⟨.or, [20,19]⟩]
theorem upper_shape : ∀ g ∈ upperGates,(g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [upperGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem upper_sem : ∀ x : Fin 8 → Bool,
    Circuit.eval ⟨upperGates,21⟩ (List.ofFn x) = graph x := by
  decide +kernel
end PEqualNP.Outside.L_meta_55733
open PEqualNP.Outside.L_meta_55733 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_55733 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gs o legal _ computes
  by_cases neg : ∃ g ∈ gs, g.op = .not
  · obtain ⟨g, hg, eq⟩ := neg
    have fan : FanInTwo ⟨gs, o⟩ := fun t ht => ⟨(legal t ht).1,(legal t ht).2⟩
    have low := binaryLower ⟨gs, o⟩ fan computes
    change 13 ≤ gs.countP (fun g => !signedNot g) at low
    have lt : gs.countP (fun g => !signedNot g) < gs.length := by
      rw [List.countP_eq_length_filter]
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨g, hg, by simp [eq, signedNot]⟩
    refine ⟨upperGates,21, upper_shape, ?_, upper_sem⟩
    change 14 ≤ gs.length
    omega
  · refine ⟨gs, o, ?_, le_rfl, computes⟩
    intro g hg
    obtain ⟨op, cap⟩ := legal g hg
    exact ⟨op.imp_right (fun h => h.resolve_right (fun eq => neg ⟨g, hg, eq⟩)), cap⟩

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
namespace PEqualNP.Outside.L_meta_59879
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
  if m.testBit 8 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 1 &&& x 6) ||| (x 2 &&& x 5) ||| (x 2 &&& x 6) ||| (x 2 &&& x 7) ||| (x 3 &&& x 5) ||| (x 3 &&& x 7) ||| (x 4 &&& x 6) ||| (x 4 &&& x 7) ||| (x 5 &&& x 6) ||| (x 5 &&& x 7)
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
  if m.testBit 8 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 1 &&& x 6) ||| (x 2 &&& x 5) ||| (x 2 &&& x 6) ||| (x 2 &&& x 7) ||| (x 3 &&& x 5) ||| (x 3 &&& x 7) ||| (x 4 &&& x 6) ||| (x 4 &&& x 7) ||| (x 5 &&& x 6) ||| (x 5 &&& x 7)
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
end PEqualNP.Outside.L_meta_59879
namespace PEqualNP.Outside.L_meta_59879.ForestCore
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
def K82 := extendKnown [] 4 [(82,[]),(137,[16,67,118]),(161,[16,84,118]),(164,[33,84,118]),(194,[100,84,117]),(196,[33,100,84,117]),(200,[49,33,100,84,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V82 : Known true K82 := extend_ok (m:=82) baseKnown low82 (by decide +kernel)
def g45Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xe6de3fff03fff1ffe6de3fff03fff1ffe6de3f)),(BitVec.ofNat 152 (0x648490a285024020648490a28502402064849))),(0x0,0x0),((BitVec.ofNat 152 (0x19e9c0fffc07fe3f19e9c0fffc07fe3f19e9c0)),(BitVec.ofNat 152 (0x50e8db2c3161408450e8db2c3161408450e8db))),((BitVec.ofNat 152 (0xece607fffff8003fece607fffff8003fece607)),(BitVec.ofNat 152 (0x8a7b6b04185892808a7b6b04185892808a7b6))),(0x0,0x0),((BitVec.ofNat 152 (0x1b3df8ffffffffc01b3df8ffffffffc01b3df8)),(BitVec.ofNat 152 (0x891524c082060030891524c082060030891524))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g45C : List ColumnInfo := []
def g45A : List (List Nat) := [[],[80,50]]
def g45D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xf
def g45L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g45D3)
  | _ => emptyPacking
def g45I (_ _ : Nat) : Option (Nat × Nat) := none
def g45 : Forest := ⟨45,3,fun i => g45Y[i]?.getD (0,0),g45C,g45A,g45L,g45I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45P3_0 : block g45 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g45B3 : block g45 3 0 1=true := g45P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45T : checkedTables g45 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g45 0 0 0 = true)
  · exact (rfl : block g45 1 0 0 = true)
  · exact (rfl : block g45 2 0 0 = true)
  · exact g45B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45G : graphValid g45 (boundsBefore K82) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low45 : Lower true (varsX 45) (qG_ 45) 4 := lower_forest (g:=g45) (i:=0) (hints:=1283) (before_sound K82 V82) g45G g45T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K45 := extendKnown K82 4 [(45,[]),(75,[96,33,16,49,83]),(77,[96,32,50,83]),(89,[96,32,67,50,83]),(101,[32,99,67]),(102,[32,16,83,67,100]),(105,[48,82,96,66,64]),(108,[32,16,49,81,65,100]),(147,[16,32,67,117,101]),(150,[16,67,117,101]),(209,[96,32,67,50,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V45 : Known true K45 := extend_ok (m:=45) V82 low45 (by decide +kernel)
def g86Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (0xfdf00fff81fc7e3ffbe01fff03f8fc7ff7c03f)),(BitVec.ofNat 152 (0x45c09245142904808b81248a28520901170249))),((BitVec.ofNat 152 (0xe6a8703ffe007fc7cd50e07ffc00ff8f9aa1c0)),(BitVec.ofNat 152 (0x96a9b6d618b228112d536dac316450225aa6db))),(0x0,0x0),((BitVec.ofNat 152 (0xfbb781ffffff8007f76f03ffffff000feede07)),(BitVec.ofNat 152 (0x235249820c03122046a49304180624408d492))),(0x0,0x0),((BitVec.ofNat 152 (0x64ffe3ffffffff80c9ffc7ffffffff0193ff8)),(BitVec.ofNat 152 (0x24920410040040004924082008008000924))),(0x0,0x0),(0x0,0x0)]
def g86C : List ColumnInfo := [(4,0,82,0,4)]
def g86A : List (List Nat) := [[],[65]]
def g86D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g86L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g86D4)
  | _ => emptyPacking
def g86I (_ _ : Nat) : Option (Nat × Nat) := none
def g86 : Forest := ⟨86,4,fun i => g86Y[i]?.getD (0,0),g86C,g86A,g86L,g86I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g86P4_0 : block g86 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g86B4 : block g86 4 0 1=true := g86P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g86T : checkedTables g86 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g86 0 0 0 = true)
  · exact (rfl : block g86 1 0 0 = true)
  · exact (rfl : block g86 2 0 0 = true)
  · exact (rfl : block g86 3 0 0 = true)
  · exact g86B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g86G : graphValid g86 (boundsBefore K45) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low86 : Lower true (varsX 86) (qG_ 86) 5 := lower_forest (g:=g86) (i:=0) (hints:=16844352) (before_sound K45 V45) g86G g86T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K86 := extendKnown K45 5 [(86,[]),(90,[50]),(139,[32,16,67,118]),(141,[16,67,118]),(163,[32,16,84,118]),(166,[33,84,118]),(172,[33,49,84,118]),(195,[32,100,84,117]),(197,[16,32,100,84,117]),(212,[33,65,49,115,83]),(216,[49,66,114,82]),(225,[16,98,50,84,67,116]),(226,[82,50,100,116]),(232,[49,82,100,116])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V86 : Known true K86 := extend_ok (m:=86) V45 low86 (by decide +kernel)
def g165Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xfe7d01c7fc0fc7cfe7d01c7fc0fc7cfe7d01c7)),(BitVec.ofNat 152 (0x51d124928a290a051d124928a290a051d1249))),(0x0,0x0),((BitVec.ofNat 152 (0x3f8b8e38fff007f3f8b8e38fff007f3f8b8e38)),(BitVec.ofNat 152 (0x884b924930c3210884b924930c3210884b9249))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0x3fe7703ffffff803fe7703ffffff803fe7703f)),(BitVec.ofNat 152 (0x10002492410402010002492410402010002492))),(0x0,0x0),((BitVec.ofNat 152 (0xc018ffc0fffffffc018ffc0fffffffc018ffc0)),(BitVec.ofNat 152 (0x20004924820804020004924820804020004924))),(0x0,0x0)]
def g165C : List ColumnInfo := [(1,0,164,0,4)]
def g165A : List (List Nat) := [[],[117],[32],[32,117]]
def g165D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g165L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g165D4)
  | _ => emptyPacking
def g165I (_ _ : Nat) : Option (Nat × Nat) := none
def g165 : Forest := ⟨165,4,fun i => g165Y[i]?.getD (0,0),g165C,g165A,g165L,g165I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g165P4_0 : block g165 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g165B4 : block g165 4 0 1=true := g165P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g165T : checkedTables g165 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g165 0 0 0 = true)
  · exact (rfl : block g165 1 0 0 = true)
  · exact (rfl : block g165 2 0 0 = true)
  · exact (rfl : block g165 3 0 0 = true)
  · exact g165B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g165G : graphValid g165 (boundsBefore K86) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low165 : Lower true (varsX 165) (qG_ 165) 5 := lower_forest (g:=g165) (i:=0) (hints:=1285) (before_sound K86 V86) g165G g165T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K165 := extendKnown K86 5 [(165,[]),(169,[48,82,32]),(198,[16,101]),(201,[98,50,83]),(202,[16,50,101]),(204,[32,16,49,101]),(210,[64,16,114,50,49,81,101]),(228,[80,16,98,49,67,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V165 : Known true K165 := extend_ok (m:=165) V86 low165 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low55 : Lower true (varsX 55) (qG_ 55) 4 := by
  have q := @lower_count true (vars 55) (qG_ 55) (qP_ _ (by decide +kernel)) (graphPairs 55 66885) (by decide +kernel)
  exact q
def K55 := extendKnown K165 4 [(59,[48,82,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V55 : Known true K55 := extend_ok (m:=55) V165 low55 (by decide +kernel)
def g79Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0x1fff0007ff803ffc01fffffffffff245f3f007)),(BitVec.ofNat 152 (0x502a8350250681482d0550950a414040f37b6d))),((BitVec.ofNat 152 (0x1ffffff800003fffffffe001ffe001b15bc038)),(BitVec.ofNat 152 (0x854c2a62b62b1591482986d84c8661a159c6db))),((BitVec.ofNat 152 (0x1fffffffffffc00001fffffe00000ce425d1c0)),(BitVec.ofNat 152 (0x6703383384c19e2704e04e06f0b88a425d6db))),((BitVec.ofNat 152 (0xe00000000000000001fffffffffff22fedae07)),(BitVec.ofNat 152 (0x7803c03c0701e0380700700700c022d0c8492))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0xfffffffffffffffffe00000000000dfa9e5ff8)),(BitVec.ofNat 152 (0x1800c004000020000180180180100452820924))),(0x0,0x0),(0x0,0x0)]
def g79C : List ColumnInfo := [(2,0,77,0,4)]
def g79A : List (List Nat) := [[],[33]]
def g79D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g79L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g79D4)
  | _ => emptyPacking
def g79I (_ _ : Nat) : Option (Nat × Nat) := none
def g79 : Forest := ⟨79,4,fun i => g79Y[i]?.getD (0,0),g79C,g79A,g79L,g79I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P4_0 : block g79 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g79B4 : block g79 4 0 1=true := g79P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79T : checkedTables g79 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g79 0 0 0 = true)
  · exact (rfl : block g79 1 0 0 = true)
  · exact (rfl : block g79 2 0 0 = true)
  · exact (rfl : block g79 3 0 0 = true)
  · exact g79B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79G : graphValid g79 (boundsBefore K55) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low79 : Lower true (varsX 79) (qG_ 79) 5 := lower_forest (g:=g79) (i:=0) (hints:=16778851) (before_sound K55 V55) g79G g79T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K79 := extendKnown K55 5 [(124,[80,49,66,33,16]),(151,[64,16,49,118])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V79 : Known true K79 := extend_ok (m:=79) V55 low79 (by decide +kernel)
def g91Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xffc00ffc3fe1ffc01ffff87ffcd452be00001f)),(BitVec.ofNat 152 (0x22a4a228884522a950a81148805012bf5ad6b5))),((BitVec.ofNat 152 (0xfffff0003fffffffe00fffffc31359e2007fe0)),(BitVec.ofNat 152 (0xb00c0b102800b0182c0a0010a025922318c63))),(0x0,0x0),((BitVec.ofNat 152 (0xffffffffc001fffffff0007ffcefd1140f801f)),(BitVec.ofNat 152 (0x4c0904c013084c020302c21200af4100a5294a))),((BitVec.ofNat 152 (0x1ffffffffff80004d2fe9f003e0)),(BitVec.ofNat 152 (0x700e07021c10700c0403001c104d06c0c6318c))),(0x0,0x0),((BitVec.ofNat 152 (0xfffffffffffe000000000000033aa61bfffc00)),(BitVec.ofNat 152 (0x8030080020018030180c04602110a019084210))),(0x0,0x0),(0x0,0x0)]
def g91C : List ColumnInfo := [(0,1,82,8,5),(1,0,90,0,5),(2,0,89,0,4),(8,1,82,0,4),(16,0,75,0,4)]
def g91A : List (List Nat) := [[],[65]]
def g91D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x57d4d41
def g91D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x20120240d140ff41fd41fd31)
def g91H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xc0
def g91D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x18989f
def g91H6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x2051600028b5
def g91L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g91D4)
  | 5 => (3,1,3,0,0,5,0,g91D5)
  | 6 => (1,0,3,0,0,0,0,g91D6)
  | _ => emptyPacking
def g91I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g91H5
  | 6 => lookupWord 1 11 0 7 2 1 g91H6
  | _ => fun _ => none
def g91 : Forest := ⟨91,6,fun i => g91Y[i]?.getD (0,0),g91C,g91A,g91L,g91I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91P4_0 : block g91 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g91B4 : block g91 4 0 1=true := g91P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91P5_0 : block g91 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g91B5 : block g91 5 0 3=true := g91P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91P6_0 : block g91 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g91B6 : block g91 6 0 1=true := g91P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91T : checkedTables g91 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g91 0 0 0 = true)
  · exact (rfl : block g91 1 0 0 = true)
  · exact (rfl : block g91 2 0 0 = true)
  · exact (rfl : block g91 3 0 0 = true)
  · exact g91B4
  · exact g91B5
  · exact g91B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91G : graphValid g91 (boundsBefore K79) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low91 : Lower true (varsX 91) (qG_ 91) 7 := lower_forest (g:=g91) (i:=0) (hints:=16842819) (before_sound K79 V79) g91G g91T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K91 := extendKnown K79 7 [(91,[]),(118,[80,32,50]),(155,[64,16,49,118]),(179,[64,16,49,83,118]),(182,[64,33,16,49,83,118]),(241,[64,16,33,99,82,115])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V91 : Known true K91 := extend_ok (m:=91) V79 low91 (by decide +kernel)
def g94Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (0x3ffc003ffc01ffe00ffffffffffffeddea003f)),(BitVec.ofNat 152 (0x80a81a8128340a4160a02a094148524c6a1249))),((BitVec.ofNat 152 (0x3fffffc00001fffff007ff001ffc0118f681c0)),(BitVec.ofNat 152 (0x15315315b158ac8a45314c6d89919918f6b6db))),((BitVec.ofNat 152 (0x3ffffffffffe00000007ffffe000031f070e00)),(BitVec.ofNat 152 (0x19c19c19c260cf1389c2704e0de2e31f0736db))),((BitVec.ofNat 152 (0xc0000000000000000007fffffffffcbfdc7007)),(BitVec.ofNat 152 (0x1e01e01e0380f01c0e0380700e0300b3942492))),(0x0,0x0),((BitVec.ofNat 152 (0xfffffffffffffffffff800000000036237fff8)),(BitVec.ofNat 152 (0x20020020000100000004008010000000004924))),(0x0,0x0),(0x0,0x0)]
def g94C : List ColumnInfo := [(4,0,90,0,5)]
def g94A : List (List Nat) := [[],[50],[65],[65,50]]
def g94D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g94L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g94D5)
  | _ => emptyPacking
def g94I (_ _ : Nat) : Option (Nat × Nat) := none
def g94 : Forest := ⟨94,5,fun i => g94Y[i]?.getD (0,0),g94C,g94A,g94L,g94I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94P5_0 : block g94 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g94B5 : block g94 5 0 1=true := g94P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94T : checkedTables g94 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g94 0 0 0 = true)
  · exact (rfl : block g94 1 0 0 = true)
  · exact (rfl : block g94 2 0 0 = true)
  · exact (rfl : block g94 3 0 0 = true)
  · exact (rfl : block g94 4 0 0 = true)
  · exact g94B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94G : graphValid g94 (boundsBefore K91) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low94 : Lower true (varsX 94) (qG_ 94) 6 := lower_forest (g:=g94) (i:=0) (hints:=16868928) (before_sound K91 V91) g94G g94T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K94 := extendKnown K91 6 [(94,[]),(143,[64,16,33,50,118]),(174,[33,84,118])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V94 : Known true K94 := extend_ok (m:=94) V91 low94 (by decide +kernel)
def g103Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xe001ffc07ff01ffe003ffc07ffffd37a12000f)),(BitVec.ofNat 152 (0x48d4128d0522c8549a9128d25229934a125555))),((BitVec.ofNat 152 (0xfffe00007fffffffffc00007ff01a3a9cc0f00)),(BitVec.ofNat 152 (0x82985b16164482981305b160644d2329c83333))),((BitVec.ofNat 152 (0xffffffff80001ffffffffff800003f4479f0f0)),(BitVec.ofNat 152 (0xe01c18078700e01c01c18078701304591111))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0x1ffffffffffffffe663f7600ff)),(BitVec.ofNat 152 (0x1301602058081301202600048000643124aaaa))),((BitVec.ofNat 152 (0xffffffffffffe0000000000000019dd38dff00)),(BitVec.ofNat 152 (0x1c01800060001c01c038020700808cd204cccc))),(0x0,0x0),(0x0,0x0)]
def g103C : List ColumnInfo := []
def g103A : List (List Nat) := [[],[16,101]]
def g103D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g103L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g103D4)
  | _ => emptyPacking
def g103I (_ _ : Nat) : Option (Nat × Nat) := none
def g103 : Forest := ⟨103,4,fun i => g103Y[i]?.getD (0,0),g103C,g103A,g103L,g103I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103P4_0 : block g103 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g103B4 : block g103 4 0 1=true := g103P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103T : checkedTables g103 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g103 0 0 0 = true)
  · exact (rfl : block g103 1 0 0 = true)
  · exact (rfl : block g103 2 0 0 = true)
  · exact (rfl : block g103 3 0 0 = true)
  · exact g103B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103G : graphValid g103 (boundsBefore K94) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low103 : Lower true (varsX 103) (qG_ 103) 5 := lower_forest (g:=g103) (i:=0) (hints:=16778597) (before_sound K94 V94) g103G g103T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K103 := extendKnown K94 5 [(103,[]),(117,[65,49]),(121,[64,81,50,33,32,96])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V103 : Known true K103 := extend_ok (m:=103) V94 low103 (by decide +kernel)
def g109Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xf003ff0ff87ff007ffff87fffcd47c560003ff)),(BitVec.ofNat 152 (0xa4280a201120a4521481102080501c1694a529))),(0x0,0x0),((BitVec.ofNat 152 (0xfffc000ffffffff801fff87fc35353a20ffc00)),(BitVec.ofNat 152 (0xc0302c40a002c060580a01010a425122318c63))),((BitVec.ofNat 152 (0xfffffff0007ffffffe00007ffcafd11df0001f)),(BitVec.ofNat 152 (0x140b002c20b0080602c220a00a741086318c6))),(0x0,0x0),((BitVec.ofNat 152 (0x7fffffffffff80004d2fe8007fe0)),(BitVec.ofNat 152 (0x982c08b044c09048130004c100d22c94a5294))),((BitVec.ofNat 152 (0xffffffffff80000000000000033aa61bff8000)),(BitVec.ofNat 152 (0xe03000c00700e0701c044702118a6118c6318))),(0x0,0x0),(0x0,0x0)]
def g109C : List ColumnInfo := [(1,0,108,0,4),(4,0,105,0,4),(8,0,101,0,4),(32,0,77,0,4),(64,0,45,0,4)]
def g109A : List (List Nat) := [[],[98,83],[32,99],[32,48,80,96],[48,101],[48,82,96,32],[80,50],[80,98,48,50],[96,32,50,83],[96,82]]
def g109D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x57d4d10
def g109D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xc1a0fd20fd10
def g109H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x8
def g109D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x23440bf
def g109H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x25fe0093000000520031000000000000000000200000000026000000bb970000000000000000000000006a0000000000000000)
def g109L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g109D4)
  | 5 => (2,1,3,0,0,4,0,g109D5)
  | 6 => (1,0,3,0,0,0,0,g109D6)
  | _ => emptyPacking
def g109I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g109H5
  | 6 => lookupWord 2 53 0 8 1 3 g109H6
  | _ => fun _ => none
def g109 : Forest := ⟨109,6,fun i => g109Y[i]?.getD (0,0),g109C,g109A,g109L,g109I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109P4_0 : block g109 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g109B4 : block g109 4 0 1=true := g109P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109P5_0 : block g109 5 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g109B5 : block g109 5 0 2=true := g109P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109P6_0 : block g109 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g109B6 : block g109 6 0 1=true := g109P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109T : checkedTables g109 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g109 0 0 0 = true)
  · exact (rfl : block g109 1 0 0 = true)
  · exact (rfl : block g109 2 0 0 = true)
  · exact (rfl : block g109 3 0 0 = true)
  · exact g109B4
  · exact g109B5
  · exact g109B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109G : graphValid g109 (boundsBefore K103) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low109 : Lower true (varsX 109) (qG_ 109) 7 := lower_forest (g:=g109) (i:=0) (hints:=33555715) (before_sound K103 V103) g109G g109T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K109 := extendKnown K103 7 [(109,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V109 : Known true K109 := extend_ok (m:=109) V103 low109 (by decide +kernel)
def g115Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xc003ff0ffc3ffc00ffffffffc02b3e79000fc0)),(BitVec.ofNat 152 (0x90a80a204890a92a4291204088292e194d34d3))),((BitVec.ofNat 152 (0xfffc000fffffffff003ff0fffec8a9d703f03f)),(BitVec.ofNat 152 (0x2304c411002300c13004209020009d3145145))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0xfffffff0003fffffffc000fffd77e88afc003f)),(BitVec.ofNat 152 (0x4c090026104c030040584120172a00828a28a))),((BitVec.ofNat 152 (0x3fffffffffff00012697f4000fc0)),(BitVec.ofNat 152 (0x2702e08b822702409826009c110691e4b2cb2c))),((BitVec.ofNat 152 (0xffffffffffc0000000000000039d530dfff000)),(BitVec.ofNat 152 (0x3803000c00380380e03808e0208d5204c30c30))),(0x0,0x0),(0x0,0x0)]
def g115C : List ColumnInfo := [(0,1,82,32,5)]
def g115A : List (List Nat) := [[],[100],[65],[65,97],[97,65],[97],[80],[80,100],[80,65],[80,65,97],[80,97,65],[80,97]]
def g115D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g115L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g115D5)
  | _ => emptyPacking
def g115I (_ _ : Nat) : Option (Nat × Nat) := none
def g115 : Forest := ⟨115,5,fun i => g115Y[i]?.getD (0,0),g115C,g115A,g115L,g115I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g115P5_0 : block g115 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g115B5 : block g115 5 0 1=true := g115P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g115T : checkedTables g115 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g115 0 0 0 = true)
  · exact (rfl : block g115 1 0 0 = true)
  · exact (rfl : block g115 2 0 0 = true)
  · exact (rfl : block g115 3 0 0 = true)
  · exact (rfl : block g115 4 0 0 = true)
  · exact g115B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g115G : graphValid g115 (boundsBefore K109) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low115 : Lower true (varsX 115) (qG_ 115) 6 := lower_forest (g:=g115) (i:=0) (hints:=16842821) (before_sound K109 V109) g115G g115T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K115 := extendKnown K109 6 [(115,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V115 : Known true K115 := extend_ok (m:=115) V109 low115 (by decide +kernel)
def g167Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xffc00ffc07fe03fffe00ffc0ffff447d401c7)),(BitVec.ofNat 152 (0xa0a86a128d0a458a0546a129a2929043d49249))),((BitVec.ofNat 152 (0xfffff00007fffc07ffff0000ff81386ac0e00)),(BitVec.ofNat 152 (0xc5314c5b162c89132984c5b2c324d386adb6db))),((BitVec.ofNat 152 (0xfffffffff8000007ffffffff0000be8947038)),(BitVec.ofNat 152 (0x1c0701c180f0e1c0e0701c303c709e0949249))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0xf0000000000000007fffffffffffe6fe67803f)),(BitVec.ofNat 152 (0x601806020301020300806000400061c212492))),(0x0,0x0),((BitVec.ofNat 152 (0xffffffffffffffff8000000000001911bbffc0)),(BitVec.ofNat 152 (0x8020080004000004010080008000000024924))),(0x0,0x0)]
def g167C : List ColumnInfo := [(1,0,166,0,5)]
def g167A : List (List Nat) := [[],[32]]
def g167D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g167L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g167D5)
  | _ => emptyPacking
def g167I (_ _ : Nat) : Option (Nat × Nat) := none
def g167 : Forest := ⟨167,5,fun i => g167Y[i]?.getD (0,0),g167C,g167A,g167L,g167I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g167P5_0 : block g167 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g167B5 : block g167 5 0 1=true := g167P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g167T : checkedTables g167 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g167 0 0 0 = true)
  · exact (rfl : block g167 1 0 0 = true)
  · exact (rfl : block g167 2 0 0 = true)
  · exact (rfl : block g167 3 0 0 = true)
  · exact (rfl : block g167 4 0 0 = true)
  · exact g167B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g167G : graphValid g167 (boundsBefore K115) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low167 : Lower true (varsX 167) (qG_ 167) 6 := lower_forest (g:=g167) (i:=0) (hints:=1397) (before_sound K115 V115) g167G g167T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K167 := extendKnown K115 6 [(167,[]),(171,[48,82,32]),(199,[16,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V167 : Known true K167 := extend_ok (m:=167) V115 low167 (by decide +kernel)
def g173Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xfe1ff00ff87f87ffc07fff8fffd8b95000f0ff)),(BitVec.ofNat 152 (0x1440a0a0510110028505012008488941111111))),(0x0,0x0),((BitVec.ofNat 152 (0x1ffff0007ff87fff807ff1fc2b1e600f0f00)),(BitVec.ofNat 152 (0x5882c0c1620a010b06160a0411291e43333333))),((BitVec.ofNat 152 (0x1fffffff80007fffff8001ff941fb0f0000f)),(BitVec.ofNat 152 (0x610b0505802c222c08182c48a01416b6666666))),(0x0,0x0),((BitVec.ofNat 152 (0xffe000000000007ffffffffe000be4bf000ff0)),(BitVec.ofNat 152 (0x800c06060430443010203000c20260b4444444))),(0x0,0x0),((BitVec.ofNat 152 (0xffffffffffffff8000000000006442cffff000)),(BitVec.ofNat 152 (0x100808004000402040400100000008888888))),(0x0,0x0)]
def g173C : List ColumnInfo := [(1,0,172,0,5),(4,0,169,0,5),(8,0,165,0,5),(32,0,141,0,5)]
def g173A : List (List Nat) := [[],[80,50]]
def g173D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x4e09f
def g173L : Nat → Packing
  | 6 => (1,0,2,0,0,0,0,g173D6)
  | _ => emptyPacking
def g173I (_ _ : Nat) : Option (Nat × Nat) := none
def g173 : Forest := ⟨173,6,fun i => g173Y[i]?.getD (0,0),g173C,g173A,g173L,g173I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173P6_0 : block g173 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g173B6 : block g173 6 0 1=true := g173P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173T : checkedTables g173 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g173 0 0 0 = true)
  · exact (rfl : block g173 1 0 0 = true)
  · exact (rfl : block g173 2 0 0 = true)
  · exact (rfl : block g173 3 0 0 = true)
  · exact (rfl : block g173 4 0 0 = true)
  · exact (rfl : block g173 5 0 0 = true)
  · exact g173B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173G : graphValid g173 (boundsBefore K167) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low173 : Lower true (varsX 173) (qG_ 173) 7 := lower_forest (g:=g173) (i:=0) (hints:=1283) (before_sound K167 V167) g173G g173T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K173 := extendKnown K167 7 [(173,[]),(203,[96,33,16,49,83]),(205,[96,32,50,83]),(214,[16,67,117,101]),(218,[16,50,66,117,101]),(229,[32,99,67]),(230,[32,16,83,67,100]),(233,[48,82,96,66,64]),(236,[32,16,49,81,65,100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V173 : Known true K173 := extend_ok (m:=173) V167 low173 (by decide +kernel)
def g211Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xffc01ffff0fffc00ff0ff0ff0c8957c00f000)),(BitVec.ofNat 152 (0x22a9549452202a8aa0a212222288157c777777))),((BitVec.ofNat 152 (0xffffe01fff0fffff000ffffff2c761b0f00ff)),(BitVec.ofNat 152 (0x4030181804020300c0c4040040080613111111))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0xffffffe0000ffffffff000fff33b526000f0f)),(BitVec.ofNat 152 (0x88c0602118448c23090098488032b104aaaaaa))),(0x0,0x0),((BitVec.ofNat 152 (0xf00000000000fffffffffff000134bf8f00ff0)),(BitVec.ofNat 152 (0x30180c06088300c0200200304014868444444))),((BitVec.ofNat 152 (0xffffffffffff00000000000000cea8c5fff000)),(BitVec.ofNat 152 (0xc0201018000c0300c08c08c0846a080888888))),(0x0,0x0)]
def g211C : List ColumnInfo := [(0,1,82,128,5),(1,0,210,0,5),(16,0,195,0,5),(2,0,209,0,4),(64,0,147,0,4),(128,1,82,0,4)]
def g211A : List (List Nat) := [[],[97]]
def g211D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5bd4931
def g211D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xc8404fd31
def g211H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x50
def g211D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x232a8bf
def g211H6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0
def g211L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g211D4)
  | 5 => (1,1,3,0,0,0,0,g211D5)
  | 6 => (1,0,3,0,0,0,0,g211D6)
  | _ => emptyPacking
def g211I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g211H5
  | 6 => lookupWord 1 2 0 4 0 0 g211H6
  | _ => fun _ => none
def g211 : Forest := ⟨211,6,fun i => g211Y[i]?.getD (0,0),g211C,g211A,g211L,g211I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g211P4_0 : block g211 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g211B4 : block g211 4 0 1=true := g211P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g211P5_0 : block g211 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g211B5 : block g211 5 0 1=true := g211P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g211P6_0 : block g211 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g211B6 : block g211 6 0 1=true := g211P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g211T : checkedTables g211 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g211 0 0 0 = true)
  · exact (rfl : block g211 1 0 0 = true)
  · exact (rfl : block g211 2 0 0 = true)
  · exact (rfl : block g211 3 0 0 = true)
  · exact g211B4
  · exact g211B5
  · exact g211B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g211G : graphValid g211 (boundsBefore K173) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low211 : Lower true (varsX 211) (qG_ 211) 7 := lower_forest (g:=g211) (i:=0) (hints:=16842823) (before_sound K173 V173) g211G g211T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K211 := extendKnown K173 7 [(211,[]),(217,[64,49,33,118]),(242,[80,32,50]),(244,[64,33,16,49,83,118])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V211 : Known true K211 := extend_ok (m:=211) V173 low211 (by decide +kernel)
def g213Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0x7ff003ffffe03ffff001ff80ffc0069abc81c0)),(BitVec.ofNat 152 (0x12a5a94a2a458a12a2d4251a148b029aacb6db))),(0x0,0x0),((BitVec.ofNat 152 (0x7ffffc00ffffc07ffffe0000fffff8da038e07)),(BitVec.ofNat 152 (0x4c1306c0c891304c098362c19124892039249))),(0x0,0x0),((BitVec.ofNat 152 (0x7fffffff0000007fffffffff00000ff10e0038)),(BitVec.ofNat 152 (0x4701c0708f0e1c4708e138309e1c0fd10a5b6d))),(0x0,0x0),((BitVec.ofNat 152 (0x800000000000007fffffffffffff99af6d703f)),(BitVec.ofNat 152 (0x1806018030102018030040002000102c242492))),((BitVec.ofNat 152 (0xffffffffffffff800000000000006754f2ffc0)),(BitVec.ofNat 152 (0x60080200c00000600c018040c0202540504924))),(0x0,0x0)]
def g213C : List ColumnInfo := [(1,0,212,0,5)]
def g213A : List (List Nat) := [[],[64,118]]
def g213D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g213L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g213D5)
  | _ => emptyPacking
def g213I (_ _ : Nat) : Option (Nat × Nat) := none
def g213 : Forest := ⟨213,5,fun i => g213Y[i]?.getD (0,0),g213C,g213A,g213L,g213I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P5_0 : block g213 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B5 : block g213 5 0 1=true := g213P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213T : checkedTables g213 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g213 0 0 0 = true)
  · exact (rfl : block g213 1 0 0 = true)
  · exact (rfl : block g213 2 0 0 = true)
  · exact (rfl : block g213 3 0 0 = true)
  · exact (rfl : block g213 4 0 0 = true)
  · exact g213B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213G : graphValid g213 (boundsBefore K211) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low213 : Lower true (varsX 213) (qG_ 213) 6 := lower_forest (g:=g213) (i:=0) (hints:=33949191) (before_sound K211 V211) g213G g213T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K213 := extendKnown K211 6 [(213,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V213 : Known true K213 := extend_ok (m:=213) V211 low213 (by decide +kernel)
def g227Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xffc01ff87fc3fff00ffff1ffed2e680007c1f)),(BitVec.ofNat 152 (0x222894451108808a4a0a02444252268a5294a5))),((BitVec.ofNat 152 (0xffffe0007ffc3ffff00ffffe11773400f83e0)),(BitVec.ofNat 152 (0x40b018162050082c0c2c140089146346318c63))),(0x0,0x0),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0xffffffff80003ffffff001ffce8f541f0001f)),(BitVec.ofNat 152 (0x84c12098026111301030588900a8d154a5294a))),((BitVec.ofNat 152 (0xf0000000000003ffffffffe0005f98fe0003e0)),(BitVec.ofNat 152 (0x701c0e0438221c06040600e104b9898c6318c))),((BitVec.ofNat 152 (0xfffffffffffffc000000000003280bbffffc00)),(BitVec.ofNat 152 (0x8020100040002008080801000000021084210))),(0x0,0x0)]
def g227C : List ColumnInfo := [(1,0,226,0,5),(2,0,225,0,5),(32,0,195,0,5),(64,0,163,0,5),(33,0,194,0,4),(66,0,161,0,4)]
def g227A : List (List Nat) := [[],[97],[16,101],[16,80,96],[80],[80,97],[96,16,81],[96,81]]
def g227D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x31825f63547409bd89544426d6215110)
def g227D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xc110204810001882188201141080d176bcc8d018160c02faa3a07bd4940bfa8a81fb40502fea8885f95110beaa2217c54443f280885bd4940)
def g227H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (189208 * 1000000000000000000 + 253964038873192720)
def g227D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x3140cc503540a0380ff40fd40fd10)
def g227H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xd4f4400e18d31640021400003c7f1000c2000000000034200143f0400a0000585c9002571)
def g227D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1605f
def g227H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xc4005e51200000000000e10307400003c4012a00003a400000010254000020000005)
def g227L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g227D4)
  | 5 => (10,2,3,0,0,7,0,g227D5)
  | 6 => (3,1,3,0,0,6,0,g227D6)
  | 7 => (1,0,3,0,0,0,0,g227D7)
  | _ => emptyPacking
def g227I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 11 0 8 2 2 g227H5
  | 6 => lookupWord 4 29 1 10 4 2 g227H6
  | 7 => lookupWord 3 31 1 9 2 3 g227H7
  | _ => fun _ => none
def g227 : Forest := ⟨227,7,fun i => g227Y[i]?.getD (0,0),g227C,g227A,g227L,g227I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227P4_0 : block g227 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g227B4 : block g227 4 0 3=true := g227P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227P5_0 : block g227 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227P5_1 : block g227 5 1 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g227B5 : block g227 5 0 10=true := (@block_merge g227 5 0 1 9 g227P5_0 g227P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227P6_0 : block g227 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g227B6 : block g227 6 0 3=true := g227P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227P7_0 : block g227 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g227B7 : block g227 7 0 1=true := g227P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227T : checkedTables g227 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g227 0 0 0 = true)
  · exact (rfl : block g227 1 0 0 = true)
  · exact (rfl : block g227 2 0 0 = true)
  · exact (rfl : block g227 3 0 0 = true)
  · exact g227B4
  · exact g227B5
  · exact g227B6
  · exact g227B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227G : graphValid g227 (boundsBefore K213) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low227 : Lower true (varsX 227) (qG_ 227) 8 := lower_forest (g:=g227) (i:=0) (hints:=16777317) (before_sound K213 V213) g227G g227T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K227 := extendKnown K213 8 [(227,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V227 : Known true K227 := extend_ok (m:=227) V213 low227 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xfffffffffffffffffffb944e4fa4fd6803f03f)),(BitVec.ofNat 152 (0x282a00a128028520214b844c0320dc00145145))),((BitVec.ofNat 152 (0xffff000003fffff000076ab5eb70a632000fc0)),(BitVec.ofNat 152 (0x14c280db0a02642066762344a50a4324d34d3))),((BitVec.ofNat 152 (0xfffffffffc000000000067c4351bd4f7fc0000)),(BitVec.ofNat 152 (0xb27002c9c00b37804b8026c43508d4f33cf3cf))),((BitVec.ofNat 152 (0xfffffffffffffffffff58b1674957bf000003f)),(BitVec.ofNat 152 (0xc380b30e02cc38048c040b12749523f0ebaeba))),((21453 * 1000000000000000000 + 254836694424752064),(BitVec.ofNat 152 (0xfc00c3f0030fc008f00088cbb5a9420cb2cb2c))),((68276 * 1000000000000000000 + 774967573781409792),(BitVec.ofNat 152 (0xfc0003f0000f000451028857220cc30c30))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(0,2,45,16,5)]
def g63A : List (List Nat) := [[],[65],[80,50],[80,65,50]]
def g63D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def g63L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g63D5)
  | _ => emptyPacking
def g63I (_ _ : Nat) : Option (Nat × Nat) := none
def g63 : Forest := ⟨63,5,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_0 : block g63 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B5 : block g63 5 0 1=true := g63P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63T : checkedTables g63 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g63 0 0 0 = true)
  · exact (rfl : block g63 1 0 0 = true)
  · exact (rfl : block g63 2 0 0 = true)
  · exact (rfl : block g63 3 0 0 = true)
  · exact (rfl : block g63 4 0 0 = true)
  · exact g63B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63G : graphValid g63 (boundsBefore K227) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low63 : Lower true (varsX 63) (qG_ 63) 6 := lower_forest (g:=g63) (i:=0) (hints:=66883) (before_sound K227 V227) g63G g63T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K63 := extendKnown K227 6 [(63,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V63 : Known true K63 := extend_ok (m:=63) V227 low63 (by decide +kernel)
def g95Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0x1ffffffffffffffffdd22222ff857c000001f)),(BitVec.ofNat 152 (0x2d14154509514290851d222027b017ab5ad6b5))),((BitVec.ofNat 152 (0xffffff80001ffff8003adda05ba07880007fe0)),(BitVec.ofNat 152 (0x4800a6006d80132019ba19a04a007086318c63))),((BitVec.ofNat 152 (0x1ffffffffe0000000033421e54bfc800f8000)),(BitVec.ofNat 152 (0x705938164e059bc12e023421654bfc9ef7bdef))),((BitVec.ofNat 152 (0x1ffffffffffffffffcc58e7684e4f41f0001f)),(BitVec.ofNat 152 (0x8061c01870061c02300058c3484e4854a5294a))),((BitVec.ofNat 152 (0xfe000000000000000004579a17773c3e0003e0)),(BitVec.ofNat 152 (0x7e001f8007e003c004441215770c18c6318c))),(0x0,0x0),((243983 * 1000000000000000000 + 393810807020059648),(BitVec.ofNat 152 (0x1800060001800040001820c80800121084210))),(0x0,0x0),(0x0,0x0)]
def g95C : List ColumnInfo := [(4,0,91,0,7)]
def g95A : List (List Nat) := [[],[65]]
def g95D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def g95L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g95D7)
  | _ => emptyPacking
def g95I (_ _ : Nat) : Option (Nat × Nat) := none
def g95 : Forest := ⟨95,7,fun i => g95Y[i]?.getD (0,0),g95C,g95A,g95L,g95I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P7_0 : block g95 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B7 : block g95 7 0 1=true := g95P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95T : checkedTables g95 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g95 0 0 0 = true)
  · exact (rfl : block g95 1 0 0 = true)
  · exact (rfl : block g95 2 0 0 = true)
  · exact (rfl : block g95 3 0 0 = true)
  · exact (rfl : block g95 4 0 0 = true)
  · exact (rfl : block g95 5 0 0 = true)
  · exact (rfl : block g95 6 0 0 = true)
  · exact g95B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95G : graphValid g95 (boundsBefore K63) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low95 : Lower true (varsX 95) (qG_ 95) 8 := lower_forest (g:=g95) (i:=0) (hints:=16844355) (before_sound K63 V63) g95G g95T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K95 := extendKnown K63 8 [(95,[]),(126,[80,50]),(159,[64,16,49,118]),(190,[64,33,49,80,118])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V95 : Known true K95 := extend_ok (m:=95) V63 low95 (by decide +kernel)
def g111Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xffffffffffffffffffd961ba3aa853c00003ff)),(BitVec.ofNat 152 (0x28802a402520148051921322280139294a529))),((BitVec.ofNat 152 (0x1ffff00007fffc003eda224bb248800f8000)),(BitVec.ofNat 152 (0x54c294c15b60a99099be58224b32488e739ce7))),((BitVec.ofNat 152 (0x1ffffffff8000000073423e149fc81f07c00)),(BitVec.ofNat 152 (0x2700270013800de02e0230236108f486318c63))),((BitVec.ofNat 152 (0x1fffffffffffffffc858e56c4e4f7e00001f)),(BitVec.ofNat 152 (0xb80338019c00ce01300058c14c4a4c4c6318c6))),(0x0,0x0),((BitVec.ofNat 152 (0xffe00000000000000004579a17773c00007fe0)),(BitVec.ofNat 152 (0xc013c009e004f001c0044688147708294a5294))),((243983 * 1000000000000000000 + 393810807020027904),(BitVec.ofNat 152 (0x1c000e000700020001821c808501318c6318))),(0x0,0x0),(0x0,0x0)]
def g111C : List ColumnInfo := [(2,0,109,0,7)]
def g111A : List (List Nat) := [[],[80,50]]
def g111D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def g111L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g111D7)
  | _ => emptyPacking
def g111I (_ _ : Nat) : Option (Nat × Nat) := none
def g111 : Forest := ⟨111,7,fun i => g111Y[i]?.getD (0,0),g111C,g111A,g111L,g111I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7_0 : block g111 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g111B7 : block g111 7 0 1=true := g111P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111T : checkedTables g111 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g111 0 0 0 = true)
  · exact (rfl : block g111 1 0 0 = true)
  · exact (rfl : block g111 2 0 0 = true)
  · exact (rfl : block g111 3 0 0 = true)
  · exact (rfl : block g111 4 0 0 = true)
  · exact (rfl : block g111 5 0 0 = true)
  · exact (rfl : block g111 6 0 0 = true)
  · exact g111B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111G : graphValid g111 (boundsBefore K95) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low111 : Lower true (varsX 111) (qG_ 111) 8 := lower_forest (g:=g111) (i:=0) (hints:=16778595) (before_sound K95 V95) g111G g111T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K111 := extendKnown K95 8 [(111,[]),(125,[65])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V111 : Known true K111 := extend_ok (m:=111) V95 low111 (by decide +kernel)
def g119Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xffffffc0003fffc00ad27ec6ac340000000fc0)),(BitVec.ofNat 152 (0x25104a90da9094856ac27ec2a03404d34d34d3))),((BitVec.ofNat 152 (0x3ffffffffffffff720988afa71b000fc003f)),(BitVec.ofNat 152 (0x98213021302190243209888e801a145145145))),((BitVec.ofNat 152 (0x3fffffffc0000009cd1cb9421e203f03f000)),(BitVec.ofNat 152 (0x4e009c009c00de0b88441cb8421c20c30c30c3))),(0x0,0x0),((BitVec.ofNat 152 (0x3ffffffffffffffa162d5a1393dfc000003f)),(BitVec.ofNat 152 (0x7004e004e004e00c081625121312128a28a28a))),((BitVec.ofNat 152 (0xffc00000000000000915e285ddcf000003ffc0)),(BitVec.ofNat 152 (0x27002700270010011180051dc30b2cb2cb2c))),((BitVec.ofNat 152 (0x4ea977125e06ffffc0000)),(BitVec.ofNat 152 (0x80380038003800200488024104e04c30c30c30))),(0x0,0x0),(0x0,0x0)]
def g119C : List ColumnInfo := [(1,0,118,0,7)]
def g119A : List (List Nat) := [[],[65]]
def g119D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def g119L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g119D7)
  | _ => emptyPacking
def g119I (_ _ : Nat) : Option (Nat × Nat) := none
def g119 : Forest := ⟨119,7,fun i => g119Y[i]?.getD (0,0),g119C,g119A,g119L,g119I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P7_0 : block g119 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g119B7 : block g119 7 0 1=true := g119P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119T : checkedTables g119 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g119 0 0 0 = true)
  · exact (rfl : block g119 1 0 0 = true)
  · exact (rfl : block g119 2 0 0 = true)
  · exact (rfl : block g119 3 0 0 = true)
  · exact (rfl : block g119 4 0 0 = true)
  · exact (rfl : block g119 5 0 0 = true)
  · exact (rfl : block g119 6 0 0 = true)
  · exact g119B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119G : graphValid g119 (boundsBefore K111) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low119 : Lower true (varsX 119) (qG_ 119) 8 := lower_forest (g:=g119) (i:=0) (hints:=16844101) (before_sound K111 V111) g119G g119T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K119 := extendKnown K111 8 [(119,[]),(123,[80,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V119 : Known true K119 := extend_ok (m:=119) V111 low119 (by decide +kernel)
def g175Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xfffffffffffffffffff83ab722001c3fc01d4e)),(BitVec.ofNat 152 (0x29014005401280290298083422492444402948))),((BitVec.ofNat 152 (0xff800fffe0003fff800ee9901800e00020e17f)),(BitVec.ofNat 152 (0xb22a65298adb15324ccee99019fffdddc0617f))),((BitVec.ofNat 152 (0xfffffffc0000004485df40703c0070875)),(BitVec.ofNat 152 (0x3c13804e009c01bc17004855b4db6cccc20a55))),((BitVec.ofNat 152 (0xfffffffffffffe319cb82380003c80fb7)),(BitVec.ofNat 152 (0xc05c06700ce019c0180311cb81b6d9998006b7))),(0x0,0x0),((BitVec.ofNat 152 (0xfffff0000000000000047738edc003fc3000ba)),(BitVec.ofNat 152 (0x6007800f001e0060043708492491112044a2))),(0x0,0x0),((129962 * 1000000000000000000 + 219234010589033153),(BitVec.ofNat 152 (0x8001000200000000000000002221c9000))),(0x0,0x0)]
def g175C : List ColumnInfo := [(2,0,173,0,7),(1,0,174,0,6),(4,0,171,0,6),(8,0,167,0,6),(32,0,143,0,6),(0,2,45,128,5),(3,0,172,0,5),(6,0,169,0,5),(9,0,166,0,5),(12,0,163,0,5),(34,0,141,0,5),(36,0,139,0,5),(11,0,164,0,4),(128,0,45,0,4),(128,2,45,0,4)]
def g175A : List (List Nat) := [[],[80,50]]
def g175D3 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x6304c865085585504826832642ac2a82419818750f5150120)
def g175D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x8e080000000000009820000002684100043820000000000000000401f4f4773a1c4dc6b32184bc5b2c154a44f26114843f1e0e45c2b140843c1b0c054240f060240c0300235e0d70d85528d584dcd60d4635e0d70995218e7825d36154239e0976d45409e180dc5544826961075585209c5831d56148361dd143585209a7845db5148271e0d76d45208e7865d35148278e1170d4520dc3835c3514837050d70d4520b298419550482d260c65541209c88750d50483c25514354120b60855855048398d956154120d8b7550d40483625d54350120f81435c540482e8e116150120f8143585404827861f5150120ba184d4540483e050f51501208b7845db5148235e0d76d45209e3805cb514827860275485208e7825d265442a56126550d109d08750d50443c45514354110)
def g175H4 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x940000d80000000900000)
def g175D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x181000000000000000007021c10000000000e093040040804c10e080d08041da051da04000000cc10002608001304090087a6106a61004c1040001810e0800004c1000000000012000a98200000c040640a004703801800d1054024e1700f1dc5f11c2f05bfef9bcee6b82dab52ceb22c2af2b6ac2aaa9297a2a849fa789ca6c99a59932468e63389a1984dff7add7745cb715bf6c9ac6999964d8d6017a5b5595153f4ad2547d12414ff3e4f3398e0368d4338c8308bc2a09b2548f2247c1d8691704f108350a01b0026fb9ac1a94f570d85529eee0b16a33ddd160d476bb9ac1a8cf77258351baee6b06a33d5c265486f3b82a490cef72593509bae9b1aa1b5dc7635427aba6c2a84f572d8550daec7b0aa1b5d8f515436bb1a42a84ef72595409eaeda8a817c5c3515039caa2a0a05e571d9520b5ee8b2a4173dcd65482f3b8aca905ad7419520b9ae632a41795c465482f2b8ec8905e970d51209deecaa2413b1d954482f3b8aa8907cb7050d20bc8eab0a41b9d956148372b2ac2905e77458520f8a86b0a4179ddb51482f2bb6a2905e574d4520f8a87a8a41f85c351483b5b2aa0907686554120bd6e8a8241dad5150483b4aa2a0907cb7354120f9286a8241f8dc550483f0b0aa0907e35154120bd6eaa02417a5d540483d5b2280907a95450120fc2e2a0241f858540483f1a8a80904bf74595209bee6b2a417a5c352482f3b8aa4905eb70549209eaeda8a41795cb51482f8b86a2905e67548520dceca90a41b959521483f090aa0904f574995109eae532a2179dc9544436abb286886d66550d10f2aa8a1a21f4dc143443b8aa2a0887d37354110fa286a822135dcd60d46f0b86a2907894350120)
def g175H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xf3781c00680609e780000063000000381dbe00085d8d023e2b8ca90000e300481292800000000943c5400000ab344fc72a3000880cd00693855ac79c1b0a32f8b5a24c1d28006977800000048200087c0009d001724c1c08e4994c0004253692011d20)
def g175D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x608070868010a08018a09a38498a10401c1807042860067020821e010a0046d000668d18719c38628010a18400850c10a09c0840a01a00a89a01a89840a02848281a0584a028060a010a08018a20600880212070430e10b10472780420c91c18c7054802d621acb619ac0549b5867163870e01002d01a14561a7160a422e83d01c4850185810185810a0858f40741a13741c1a6dcc1d0d9c19031c1cc29612624647a8d11421f426835039fe3ea7a4ee9d13906e4d81aa348660c91862e85a0af9532944f89792623a450858fc1e039c6c0cc1862dc558a212c2283c06c0c0150228390600900c00c000bf58352fdd8552bfd8152fd58b51fd54b51fd58351bf59350bf58b50bfd9150dfd5150df55150f7d8d50bfd8950fdd8550fdd4550fd48550bfd9540bf59540fd58540fdd4540fe54140fbd9520fb99520fb59520fb19520fbd9120fb59120fbd5120fb55120bfd9520bf59520fbd4920fb54920fd58520fdd4520fe54120fd55110fd54910bdd8552bd58b51bd58351bd99521f954921b7d8d50bdd8550f9d4720f350d20f958520f9d4520fa54120fa50120f948520bd99510bd59110f550d10bd58910fc54110)
def g175H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xe9f30bc4eb3c04600000000000000084900000000000000084d000000000000000353000000a13000000c36000d2864a93bf09a0482bf0ac2083933d340719199db5548000000286000000000000000d520000000000001342266b8585db711600028a00022c227000000000000000bc2000000000000000000883a1e00000049e00000000000000013e24c000c06937000000000000e87000000000000047000000418000000000fc400051200000054b00800000000000000000052d000000000f3a000454a38000000000000000000000000000e32000000a2a0001b4b9b000c2211b00001da4f030000a2500000000000042f0000004a500031a8210003410000000000000000006510000000000007a300000000000000061ce45000000000000000000000000e8900000f000505d23f31000000000f3f00069c000000e00000207000000000aaca0df2ee15000601000210942e4400000000013300000041100050c0007af000803000000000000602000000000000000000155b5000000000000024300000071700010e51f429f24514388235304180019010015150700008200)
def g175D7 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x14c16e15c14c162905043857105040ae82d023a0858990377815d14ace2c10b0c54820476d061230f96d2ed428734124681a007fd4bfaa5ff50fea87f503fa41f751fa90fbc83da41f510)
def g175H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x31a46508f91336000518002ab00e4a808ee4000002b57ef5320000000033600000000a2a31000000b282bc0000011629348156f1c0018c3b19005d3ea00000000000000b6eab0000000015cc00000000a1400000000000002cb0006c0007340124495065db708340040345c074000009a1e4c00128000003e7d0881521b935810000028b800000858007a7aeb0300060425bca42400000169400000000000ce05c26b14710c9f105879e160f001ccc3302c80027a2100283040a)
def g175D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x9b8013f
def g175H8 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xa1014008a0034b0e31eb80001307302400ba9a803303300000400064003c7e10066609100401)
def g175L : Nat → Packing
  | 3 => (3,5,4,0,0,4,0,g175D3)
  | 4 => (37,4,4,0,0,9,0,g175D4)
  | 5 => (86,3,4,0,0,10,0,g175D5)
  | 6 => (57,2,4,0,0,11,0,g175D6)
  | 7 => (11,1,4,0,0,9,0,g175D7)
  | 8 => (1,0,4,0,0,0,0,g175D8)
  | _ => emptyPacking
def g175I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 17 0 6 2 0 g175H4
  | 5 => lookupWord 11 67 5 11 6 1 g175H5
  | 6 => lookupWord 27 271 4 12 7 1 g175H6
  | 7 => lookupWord 18 127 5 11 6 1 g175H7
  | 8 => lookupWord 5 31 5 9 4 1 g175H8
  | _ => fun _ => none
def g175 : Forest := ⟨175,8,fun i => g175Y[i]?.getD (0,0),g175C,g175A,g175L,g175I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P3_0 : block g175 3 0 3=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B3 : block g175 3 0 3=true := g175P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P4_0 : block g175 4 0 37=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B4 : block g175 4 0 37=true := g175P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P5_0 : block g175 5 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P5_3 : block g175 5 3 83=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B5 : block g175 5 0 86=true := (@block_merge g175 5 0 3 83 g175P5_0 g175P5_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P6_0 : block g175 6 0 19=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P6_19 : block g175 6 19 38=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B6 : block g175 6 0 57=true := (@block_merge g175 6 0 19 38 g175P6_0 g175P6_19)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P7_0 : block g175 7 0 5=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P7_5 : block g175 7 5 6=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B7 : block g175 7 0 11=true := (@block_merge g175 7 0 5 6 g175P7_0 g175P7_5)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P8_0 : block g175 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B8 : block g175 8 0 1=true := g175P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175T : checkedTables g175 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g175 0 0 0 = true)
  · exact (rfl : block g175 1 0 0 = true)
  · exact (rfl : block g175 2 0 0 = true)
  · exact g175B3
  · exact g175B4
  · exact g175B5
  · exact g175B6
  · exact g175B7
  · exact g175B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175G : graphValid g175 (boundsBefore K119) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low175 : Lower true (varsX 175) (qG_ 175) 9 := lower_forest (g:=g175) (i:=0) (hints:=1395) (before_sound K119 V119) g175G g175T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K175 := extendKnown K119 9 [(175,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V175 : Known true K175 := extend_ok (m:=175) V119 low175 (by decide +kernel)
def g183Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xfffffffe0003fff801d61939a64a20000f83e0)),(BitVec.ofNat 152 (0x489402540da81290ad541930a24a20c6318c63))),((BitVec.ofNat 152 (0xfc00fffffffffffffe600516ffc95801f0001f)),(BitVec.ofNat 152 (0x902610982130432048600412fe40514a5294a5))),((BitVec.ofNat 152 (0xfffffffc00000139c4f2134e803e007c00)),(BitVec.ofNat 152 (0xe13804e009c01bc1711184b2134e00c6318c63))),(0x0,0x0),((BitVec.ofNat 152 (0xffffffffffffff428bea0b99e80000001f)),(BitVec.ofNat 152 (0x1c0a7014e029c0181028be80199aeb5ad6b5a))),((BitVec.ofNat 152 (0xffff0000000000000122fa117cb687c0007fe0)),(BitVec.ofNat 152 (0x38007000e002002260014c908318c6318c))),(0x0,0x0),((742129 * 1000000000000000000 + 573845209073025024),(BitVec.ofNat 152 (0x200c001800300040088024c00210421084210))),(0x0,0x0)]
def g183C : List ColumnInfo := [(1,0,182,0,7)]
def g183A : List (List Nat) := [[],[32]]
def g183D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def g183L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g183D7)
  | _ => emptyPacking
def g183I (_ _ : Nat) : Option (Nat × Nat) := none
def g183 : Forest := ⟨183,7,fun i => g183Y[i]?.getD (0,0),g183C,g183A,g183L,g183I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P7_0 : block g183 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B7 : block g183 7 0 1=true := g183P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183T : checkedTables g183 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g183 0 0 0 = true)
  · exact (rfl : block g183 1 0 0 = true)
  · exact (rfl : block g183 2 0 0 = true)
  · exact (rfl : block g183 3 0 0 = true)
  · exact (rfl : block g183 4 0 0 = true)
  · exact (rfl : block g183 5 0 0 = true)
  · exact (rfl : block g183 6 0 0 = true)
  · exact g183B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183G : graphValid g183 (boundsBefore K175) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low183 : Lower true (varsX 183) (qG_ 183) 8 := lower_forest (g:=g183) (i:=0) (hints:=66885) (before_sound K175 V175) g183G g183T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K183 := extendKnown K175 8 [(183,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V183 : Known true K183 := extend_ok (m:=183) V175 low183 (by decide +kernel)
def g207Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0x7ffc01ffffffffffffc035677a50000f000f)),(BitVec.ofNat 152 (0xd01482c82a425214829c035454a5555555555))),((BitVec.ofNat 152 (0x7ffffffff0007ffc00f354385e8000f000f0)),(BitVec.ofNat 152 (0x5615914814c1b60990ccf304385e8333333333))),((BitVec.ofNat 152 (0xff800001ffffff80000026278cbf400f000f00)),(BitVec.ofNat 152 (0x9819e2702701380de17026078c3f4333333333))),((BitVec.ofNat 152 (0x1fffffffffffe580f6a35b0f000f00f)),(BitVec.ofNat 152 (0xe01e03803801c00e0180180a2a358222222222))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0xfffffffe00000000000024f859c3ef0000fff0)),(BitVec.ofNat 152 (0x200000c0060030020000f041802444444444))),((7591 * 1000000000000000000 + 16750954317807616),(BitVec.ofNat 152 (0x400001000800400000000000000888888888))),(0x0,0x0)]
def g207C : List ColumnInfo := [(2,0,205,0,7)]
def g207A : List (List Nat) := [[],[33]]
def g207D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def g207L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g207D7)
  | _ => emptyPacking
def g207I (_ _ : Nat) : Option (Nat × Nat) := none
def g207 : Forest := ⟨207,7,fun i => g207Y[i]?.getD (0,0),g207C,g207A,g207L,g207I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g207P7_0 : block g207 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g207B7 : block g207 7 0 1=true := g207P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g207T : checkedTables g207 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g207 0 0 0 = true)
  · exact (rfl : block g207 1 0 0 = true)
  · exact (rfl : block g207 2 0 0 = true)
  · exact (rfl : block g207 3 0 0 = true)
  · exact (rfl : block g207 4 0 0 = true)
  · exact (rfl : block g207 5 0 0 = true)
  · exact (rfl : block g207 6 0 0 = true)
  · exact g207B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g207G : graphValid g207 (boundsBefore K183) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low207 : Lower true (varsX 207) (qG_ 207) 8 := lower_forest (g:=g207) (i:=0) (hints:=16778851) (before_sound K183 V183) g207G g207T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K207 := extendKnown K183 8 [(207,[]),(222,[64,33,49,118]),(238,[80,50,64])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V207 : Known true K207 := extend_ok (m:=207) V183 low207 (by decide +kernel)
def g215Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xfe007ffe0007ffe00a64598b000700004cc0fd)),(BitVec.ofNat 152 (0xa44b12545b514a456a44598b3bbb777700c0fd))),((BitVec.ofNat 152 (0xfffffffffffffffff783e1e0807800ff11023d)),(BitVec.ofNat 152 (0xc812009802600c82478281808889111100401c))),((BitVec.ofNat 152 (0x7ffffff8000001dc843307800f00220c5f)),(BitVec.ofNat 152 (0xf09c04e013806f0381d48433199b3333000a1f))),(0x0,0x0),((BitVec.ofNat 152 (0x7ffffffffffff214f06d8000f00fbc3287)),(BitVec.ofNat 152 (0xe047011c047004001470655556aaaaac0a83))),(0x0,0x0),((BitVec.ofNat 152 (0xffff800000000000011b0b1f7800fff0c03de8)),(BitVec.ofNat 152 (0x180060018008000908082220444440a160))),((BitVec.ofNat 152 (0xce43e807fff0000ffc112)),(BitVec.ofNat 152 (0x1006001800600100020220044448888bb0000))),(0x0,0x0)]
def g215C : List ColumnInfo := [(1,0,214,0,7),(4,0,211,0,7),(0,1,86,128,6),(2,0,213,0,6),(16,0,199,0,6),(3,0,212,0,5),(4,1,82,128,5),(5,0,210,0,5),(17,0,198,0,5),(18,0,197,0,5),(64,0,151,0,5),(128,0,86,0,5),(128,1,86,0,5),(6,0,209,0,4),(65,0,150,0,4),(68,0,147,0,4),(132,0,82,0,4)]
def g215A : List (List Nat) := [[]]
def g215D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x120224040000000000000000d99b05184f1b305490f182430300b0d821915454ec56046455153d477454d514867121d5350521d457554d41487c15515350521da374505604863a60772593508eb825db43d423ae0976d07508eb825d941d423661b73507508eb8759121d42b8e116148750ae18650521d43a85914148750)
def g215D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x62058818c040000000000620400308100000000101040708103c20b08108049010090100b01240402c0490124010800d04901022414207048010d64070c0000000000000001810190100181640490b38038b052c1b0abcadab0aaaa4a5a889ea749ba6898a5c95a5090a3c8da2888a1c85a10829fc7b9e0729bc6b9a06698c619785a964559484c92c47910428f4398d82e8b42b8a82889c25890228841f8701a85c158480e81c038009bee6b0ca93b5c762552e7b92c8a9dd77159153b9ae4322a7755c46454f8fb22a8a9f1c6455153e9ee4aa2a757dc55454e77b92cba1e5d6554f439dee4b2a873ddc56550f2fb2aa6a1e5f6454d51eaee2a9aa33bdc965d072eb2aa7a0f1d5454f419bee6b2a833bdc9655066ebaec6a0ed970d8d419bceca9a83371d9535072eb2aa6a0f1d5454d41e6aa8a8a83d554d515076db1ac0a0de57199121b9ee6b2243795c65448677bb2a890f4d5454d21f8ee2a9a4379dd151487b2aa2a290de77550521bcaeaa0a43e995141487d2aa28290fc77350521f8aa6a0a43f85c141486f5ba2c090eea6458121fc282b0243badc964d427db8ac9a84f976d0f509f6e8b0ea13e5db41d435cb2683a84f97650750d72c8a0ea176dcd41d4378b0a83a86e97648750dd2c890ea1f850521d42edb9a82a06ea7648540fc28290a81d154d5148675b92c9a86e16148750)
def g215H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xf8fa5200914f0000950070270000930600de8c346df97b78)
def g215D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x202001800704c0c1010018b0889008890048d1214020b088d121403044689008890090c5820018c0810404040090a00b0c2020018304040082c104002063020404007081170a006101000c2020200407082840c2090f0062e1c2802421410e921432081606890043c6a4448050681606806ac0c102002052020801c9200782604130e018204c380643170c3c01a483821ac146e012b041b804861e48d582611616116a4342a65868f08e1822180a6609606b3560a8b4aa844f49a528a404658950da0a3f97bcef1d7b9b70edb1afb44652c1d79adf588a89472734b09110da003ca760e91c53626acc817c2b44c48b0ed1962c04707a0be11011000bf58e54bf58654bfd8d54fbd8954bfd8554f7d9153f799153f759153f719153f7d8553f758553bfd9153df55153bf59743f754f43bfd9543bf59543f754d43bfd9151df55151bf59741ef55341f754f41bfd9541bf59541ef95141ef55141f7d8d41f754d41fd54541fe58141fb59521fb99121fb59121fb95121fb55121fed0f50fe50f50fed0750fe50750fe50d40fe50540bbd8954d755153d754d51b7d8d41f354d21f954521f950521fa58121be59350be58750fa48750bed8540fa48540)
def g215H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x618361cffd1000f78e5000209f65cbc00000750000006a7000002c90000006b35d80037d6d08ba1f000003900c2f2be0ba0d2551b05800083000000c2a1d25420194cb79166400272d0000015c00018000000000000884d1b01000000038000358d80058ca10cd54980071f8f74c89ee860015999145c002120000018380010a34c0015c8000000029893ac360199580000147000000cad0621011a000150)
def g215D7 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x40e084a3062840e084c18a82130914b0a180a2462ca8602452a08493052c286024a1822ca86024682130910482384c14136c80916984b0c02a984c145849304ea6ab0d5c9c451d4c0511f8b4420f003fca9fd54fea9ffd0ffa87fd51ffa0ff507bca7dd53f690fed43f281f910)
def g215H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x20d298000000000000000000019d1d000c8800003d23d40000000003540031100000000f100132000000000000000000000000004000000000000000000000000000000000000000000000000971af7a000000000000000125001230001300000000000000000000002200034200000002f03a40000000e140060c000000000157000000000000000000000000000344207d60038e73c000000007dd86a800a2de45224a000000000000000000000000000000000000011e00000003550020c0016d7cc87000000000000309003da000000000000000000000000000000f002b000000000051800000002b0b6c64003bb5b00167000e10000000000000000000000000003208420)
def g215D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x6242013f
def g215H8 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x99a8000005d03006c2b804e1100fcd5804680000052004900)
def g215L : Nat → Packing
  | 4 => (16,4,5,0,0,7,0,g215D4)
  | 5 => (68,3,5,0,0,10,0,g215D5)
  | 6 => (55,2,5,0,0,11,0,g215D6)
  | 7 => (14,1,5,0,0,9,0,g215D7)
  | 8 => (1,0,5,0,0,0,0,g215D8)
  | _ => emptyPacking
def g215I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 4 23 2 8 4 0 g215H5
  | 6 => lookupWord 17 109 4 11 7 0 g215H6
  | 7 => lookupWord 13 211 2 10 6 0 g215H7
  | 8 => lookupWord 3 23 5 8 4 0 g215H8
  | _ => fun _ => none
def g215 : Forest := ⟨215,8,fun i => g215Y[i]?.getD (0,0),g215C,g215A,g215L,g215I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P4_0 : block g215 4 0 16=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B4 : block g215 4 0 16=true := g215P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P5_0 : block g215 5 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P5_3 : block g215 5 3 65=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B5 : block g215 5 0 68=true := (@block_merge g215 5 0 3 65 g215P5_0 g215P5_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P6_0 : block g215 6 0 13=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P6_13 : block g215 6 13 42=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B6 : block g215 6 0 55=true := (@block_merge g215 6 0 13 42 g215P6_0 g215P6_13)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P7_0 : block g215 7 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P7_6 : block g215 7 6 8=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B7 : block g215 7 0 14=true := (@block_merge g215 7 0 6 8 g215P7_0 g215P7_6)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P8_0 : block g215 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B8 : block g215 8 0 1=true := g215P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215T : checkedTables g215 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g215 0 0 0 = true)
  · exact (rfl : block g215 1 0 0 = true)
  · exact (rfl : block g215 2 0 0 = true)
  · exact (rfl : block g215 3 0 0 = true)
  · exact g215B4
  · exact g215B5
  · exact g215B6
  · exact g215B7
  · exact g215B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215G : graphValid g215 (boundsBefore K207) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low215 : Lower true (varsX 215) (qG_ 215) 9 := lower_forest (g:=g215) (i:=0) (hints:=16844359) (before_sound K207 V207) g215G g215T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K215 := extendKnown K207 9 [(215,[]),(250,[80,50,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V215 : Known true K215 := extend_ok (m:=215) V207 low215 (by decide +kernel)
def g219Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xc007ffffe0ffff4214900003f000000fd4759f)),(BitVec.ofNat 152 (0x8a510a20422440400492ad555555555554558e))),((BitVec.ofNat 152 (0xfff800ffffffe014ce8000fc0000fff00a49f8)),(BitVec.ofNat 152 (0x602c02800082048600630c30c30c30c248b8))),(0x0,0x0),((BitVec.ofNat 152 (0xffffff0000ffffa110381f00003f000fc38e7b)),(BitVec.ofNat 152 (0x80300b040900a010094228a28a28a2828a71))),((BitVec.ofNat 152 (0xffffffffff0000860de800000fc003f02c1067)),(BitVec.ofNat 152 (0x2304408c008e048208ed94b2cb2cb2cb2c9043))),(0x0,0x0),((BitVec.ofNat 152 (0x992347e0000ffffc00301f84)),(BitVec.ofNat 152 (0xc018030083008190102084104104104100504))),((BitVec.ofNat 152 (0x6ae02ffffff00000003fe000)),(BitVec.ofNat 152 (0x300600c010c010026024108208208208292000))),(0x0,0x0)]
def g219C : List ColumnInfo := [(1,0,218,0,7),(2,0,217,0,7),(8,0,211,0,7),(16,0,203,0,7),(64,0,155,0,7),(128,0,91,0,7),(0,1,82,136,6),(0,16,137,66,6),(2,16,137,64,5),(3,0,216,0,5),(8,1,82,128,5),(9,0,210,0,5),(17,0,202,0,5),(64,16,137,2,5),(80,0,139,0,5),(128,1,82,8,5),(129,0,90,0,5),(10,0,209,0,4),(19,0,200,0,4),(25,0,194,0,4),(66,0,137,0,4),(66,16,137,0,4),(72,0,147,0,4),(82,0,137,0,4),(130,0,89,0,4),(136,0,82,0,4),(136,1,82,0,4),(137,0,82,0,4)]
def g219A : List (List Nat) := [[],[64,49,118]]
def g219D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x101000b6785b3060336d8f7054941d3554dc9515078d5915454521f2554509514878d5955450521f255454941487cce055454540)
def g219D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x1800206000860542050401a04000605c54315040c30400600081c0c2001c180c0041505085411504541421a04685421523020c101040454442a36008015058c542140d636110007c40b181454304a7a11a1058546831a150aaea62829d26e9825a952368a2228520e7e1e2771b6681926116e5814a4b11e440fa390de340ba2508e1e05a0d0160027eb96c2aa4fd72d9151beee2b22a3dddc5545467eba6c4a8e7d54d8951e7aa8a12a33fdc9655077bb8acaa0fb77155141e7aa8a92837edc152506fbb92a2a0cfd75d91219feeab22433fdd9544867ebb2a890ebd6455121beee8a8a43bdd91514877ab22a290f755454521fca84a8a437d5d5414877bb2a8290ef56550521f6aa8a0a43f954941486efb9a82a87bb7155140f72e2aa281ee5c542502efb9a82904dd75d8d41e6aa8a8a83ce55151503d4a1242a07195454d40)
def g219H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x940000d6a1730000000072fac54000ac000d)
def g219D7 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x52a11846543308ca8664c111e8110c68c152c2434064a0858a11108d20c68a910c7070c1a320183462c30714302005450c080182a2988e9c7c14831b0e1019a303180c080172a3464a543311929510b860a00a9118b1184182802e54836608a3106862e45323c108a8e6ca8454d848d40a883c5345422a6820e0e20a803c6cb8b0410f1064b109078718d342173411a2a116c38c69a1650c868d70ee0cbf778eeb1c8b766b6cc984ad95529e52f23c418738cf1672a64fc8b1021dc2f8470730a20f414800ffd8554ff58554ff59151ff58951ff50951ff54941ff59121ff55121ff50d50ff50550ff50520bfd8554bfd9151df55151bfd8951bf59541ef55141fd54541bfd9121bf59121fd54521fd50521fe54640fe48640fed8540fe54540fe48540bfd8540b7d8d41f694e40ee55140f694d40f654d40ee50940)
def g219H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x65400000aa20000000093580400000c49e7c000000000000000000000390023001684c49cd0018000000000064b468460000000000080fb2c00690000000000000000000000091c000000000000004c9d40000000000000000000000000f30000007220280000000028800000000e0dc9800d282088b69d61776800000c8200000000000c33cf41800000182000b3600000000000a3f4b8000000000000000082342d86000002e80a50000028e14e1c004005c)
def g219D8 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x228603e33451086019238a03c81495c60e58a05474429648c880a04991240a10d8e100428f1cc34a2049213d31088ca24f14d8e10046c600d8e111a1b556e9f409c8b44b1e0a82a007f553faa3fd41fe90ff543fa81fd30fe907f443f481f940)
def g219H8 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x145400000000000a7491294e70007c0e8e0000064d00026c00000b3eb6e2b7510000000000000000000000c86000000000000000000092f080000000000000061d001a0c007600000000000013c0020b68200000240800000002c7800208002a7f420000014481800000000000000000000003a40004a00003400000261001c200071300000000000d24000c5e54f0b867c700020fb3206000001a3603000000e28002100000000070000000000221108000001900802)
def g219D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xa4188201bf
def g219H9 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x2460048000000083ba800000055913e50000001f50000066000000000008c00242c00001800000000000007c9200000288000000000004400320000000007c8000000000000000000000008)
def g219L : Nat → Packing
  | 5 => (7,4,5,0,0,6,0,g219D5)
  | 6 => (38,3,5,0,0,10,0,g219D6)
  | 7 => (34,2,5,0,0,11,0,g219D7)
  | 8 => (11,1,5,0,0,9,0,g219D8)
  | 9 => (1,0,5,0,0,0,0,g219D9)
  | _ => emptyPacking
def g219I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 2 17 4 8 3 1 g219H6
  | 7 => lookupWord 12 127 3 11 6 1 g219H7
  | 8 => lookupWord 12 127 5 11 6 1 g219H8
  | 9 => lookupWord 4 71 2 9 4 1 g219H9
  | _ => fun _ => none
def g219 : Forest := ⟨219,9,fun i => g219Y[i]?.getD (0,0),g219C,g219A,g219L,g219I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P5_0 : block g219 5 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g219B5 : block g219 5 0 7=true := g219P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P6_0 : block g219 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P6_1 : block g219 6 1 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P6_5 : block g219 6 5 33=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g219B6 : block g219 6 0 38=true := (@block_merge g219 6 0 1 37 g219P6_0 (@block_merge g219 6 1 4 33 g219P6_1 g219P6_5))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P7_0 : block g219 7 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P7_6 : block g219 7 6 17=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P7_23 : block g219 7 23 11=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g219B7 : block g219 7 0 34=true := (@block_merge g219 7 0 6 28 g219P7_0 (@block_merge g219 7 6 17 11 g219P7_6 g219P7_23))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P8_0 : block g219 8 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P8_2 : block g219 8 2 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g219B8 : block g219 8 0 11=true := (@block_merge g219 8 0 2 9 g219P8_0 g219P8_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P9_0 : block g219 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g219B9 : block g219 9 0 1=true := g219P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219T : checkedTables g219 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g219 0 0 0 = true)
  · exact (rfl : block g219 1 0 0 = true)
  · exact (rfl : block g219 2 0 0 = true)
  · exact (rfl : block g219 3 0 0 = true)
  · exact (rfl : block g219 4 0 0 = true)
  · exact g219B5
  · exact g219B6
  · exact g219B7
  · exact g219B8
  · exact g219B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219G : graphValid g219 (boundsBefore K215) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low219 : Lower true (varsX 219) (qG_ 219) 10 := lower_forest (g:=g219) (i:=0) (hints:=16842819) (before_sound K215 V215) g219G g219T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K219 := extendKnown K215 10 [(219,[]),(246,[64,33,16,49,83,118])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V219 : Known true K219 := extend_ok (m:=219) V215 low219 (by decide +kernel)
def g231Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xff000fff80ffffedec100070001c6184c3f237)),(BitVec.ofNat 152 (0x2a26a2251a25228de81b559294a42004413207))),((BitVec.ofNat 152 (0xfffff00000fff01992c003807c0002071c03a3)),(BitVec.ofNat 152 (0x4c04c0b62c0644d992c6ccb18c6c02050800a3))),((BitVec.ofNat 152 (0xffffffffff00000559c03c0f83e00008201ccb)),(BitVec.ofNat 152 (0x700700383007870558c244908424000000044b))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0xffffffffffffffea0d91c00003ff83f03fe0f5)),(BitVec.ofNat 152 (0x804804c0004800020504aa65294a8aa13e40b0))),((BitVec.ofNat 152 (0x4922e000ffc03fc003fff02)),(BitVec.ofNat 152 (0x700700407008000029334631832820739b14))),((BitVec.ofNat 152 (0x13606ffff00003ffffc00008)),(BitVec.ofNat 152 (0x80080000800000000000084210514a800000))),(0x0,0x0)]
def g231C : List ColumnInfo := [(4,0,227,0,8),(1,0,230,0,7),(2,0,229,0,7),(32,0,199,0,6),(64,0,167,0,6),(3,0,228,0,5),(33,0,198,0,5),(34,0,197,0,5),(36,0,195,0,5),(65,0,166,0,5),(66,0,165,0,5),(128,0,103,0,5),(35,0,196,0,4),(37,0,194,0,4),(67,0,164,0,4),(129,0,102,0,4),(130,0,101,0,4)]
def g231A : List (List Nat) := [[],[16,101]]
def g231D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xf624c3021d730b22e4302a74e3915917218153873c930db8aa921e38e0780dc96550f1c302c02e432a8798b746087054d43)
def g231D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x1860b88c01000000000000000000000000000000000000000904000000000000000000000001020800000000000000907a9cee470b79b6d86ab499ecc64b1986c05c6b353a6d1e833b9acbe53238ec5e230b82bfdf2f376b9dc2db6ab3d92c35a2b950a24e259208a421f8f07236198c05a2a1147e39198b44e210d8541e00ae5821c564d4e75e0574d4e538bf875906454e75e0574d4d53aeb825d36054ebce0574d8153ad9831d36054ebce0554d81538ef825d36054e3de0574d8153aeb825936054ebce0564d81538fb875906054ebae096418153af3815906054f3ad917218153ce9645c86054f36e037654c53cdb76dc15314fa65937054c53ae7815516214fb2e0153588538f7875516114fb4e015358453af3815516014f36e1d53580538f586dc55490eb560f5458643ed38054d6190f3ae037259543ce880dc96550f3adcb7059543cf371dc16550f3adc87059543cf3711c16550f3a601721954387f875946550f1b5957219543b4d821955350ed66006554d43cd876dc15350f66dd07054d43bc9821c15350e3be097654d43a6d821955350e9e6006554d438ef825d943d423de057650f50d5953dc143d423de0574d8d509f3815d350542b6e017558f40acd821d563d02b56047558f40ad9801d563d03a5e055458f40c9d7458f53d02a7e195350f408f7815db53503c654d43541408f7815d265cc23be0976553308f7815d954cc27ce0574d43308f7815d2654c23ee0176d51308ef825d9544c23de0576551308fb805d9544c3965915354130)
def g231H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x7c620000074011806a000000003c00)
def g231D6 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (0xf7dba6c0a9efa74d8153df2e9b02a7be1d36054f7daa6c0a9efa54d8153df2a9b02a7bedcf6054f7db8ec0a9ef971d81539fae9b02a7bed936054f7d326c0a9ef964d8153df0c9b02a7f6dcf6054f7db1ec0a9fdb53d8153df6c3b02a7be5876054efd3b0c0a9efb6418153df2c8302a73f5da5414f5eb24a829cff7655053beee2aa0a7b7dd95314f6eb22a629fdb7054c53ddca8b10a7bb5516214f7b2a2c229ef55458453df4a8b00a7be5516014f3eb2ea921ddd73d5243cfccaaa4879f5955490eefb9aa921df77155243dbeeca9c87f6dc15390f7baa2c321ef554586439fae1b2a873f5ce6550f3fb2ccaa1cff7359543dbee6b2a87bbdc96550e7fb82caa1efb7059543df0e0b2a879fd956550ef7b92caa1dfb70595439fcec32a879f5946550ef6b90caa1df97019543cfecba9a876f5d35350eef3b4a6a1ddd7594d43f3ca929a87b71d95350fafb2aa6a1f5c6554d43f3ee8a9a87e71d15350fcf2a2a6a1f9d5454d43bbee2a9a87f6dc15350fec382a6a1cfd7654d43cfecaa9a879f1955350edfba2a6a1dfb7054d439faebb0287af5536050f6ea9ec0a1cff7359350deee2b26a17ddc564d42fbb8aa9a84ff7458f50df6e0b1ea1dedc153d427fbb287a84fd7650f50d7ac8a1ea1b758d43d43aea9a87a85fb7050f509fae7b22a17ddc564542fbb8aa8a85fb70551509fae9b1aa1dedc153542fdb82a6a84ff7650d50dbec6a1aa1d754d43542fcba6a0a85f973d4150ef2a7a82a13f5ce65d027fb9acba05bf7355340f6ee2aa681b7dd563d036f3aac7a06dd7558f40db8eab1e813fdd563d035eaa2c7a04fd76d4f40b7ae9a9e81b758f53d027fbb2a7a04fd7654f40dbac6a9e817edc153d02dfbaa87a05bd7550f40d7acaa1e81e754d43d027eb9ccaa04ff7359540deee2b2a81bedc165502dfb9aa8a07b77155140f76e0aa2813f5db53502deba6a6a05f970d4d409feeca9a817edc153502dfbaa86a05bd7550d40d7acaa1a81e754d43503ddb8286a07b95454140ef6a6a8281de54d50503dca1aa0a04fd74997309fee8b2e61bedc165cc27fbaac9984fd76d5330bbae7aa6613fdd954cc27ebb2a9986bd6455330beee2aa6617edc154cc36eb22a7987db7054f30df2eda8661be59750cc2fcba6a1987d973d4330fb2a7a86617e9d540cc37cb2a81987b95450330fb2a6a06613f5d2654c27fba2ca986fb70595309feeab2261bedc1644c27ebb6a8985dd73d5130bf2e1aa2613fdd9544c27ebb2a8986bd6455130beee2aa261b7591534c3edb82a6986f96454130fb2a6a8261fc545504427bb8ac9a9de972181539beeca98a7a75915314f66a9ac429ed55358453db2a6b00a7b554d6190e77b92caa1cfb70595439dae432a873e5c06550e7bb8ac9a869d5458f409eee2b2a81d654f50cc27db82ca987595354130) else (0x408006080000001820108200042080060820008001082000c4c012182000c4083020000400100004b130060219084860a18200282c00a182c4c01018200181050885838020302000031020110203102010820000204202010820608382000820000008002000f0040bc0100020000001608001102420821084004820000000942131508586080908212081008006000800008005082420808204081820800030200100040685821820282080020800000204085a0850608202080a082005a184168610082000000820a08208c4c00c20202001820020206021008209021418200082060a0820000408002020e082001020208202002020208082068412082820848212084821e4610102000000020800400101d10400102087a08400302040820c080002008412081020030200002000820608004001058200482068210582160810085c0087848606880dc010370040c1010370040dc0103700407002201e170058583c01057005c0087837007c0085f0060773971d7116f56e96dd6d16c56a969d68167566964d6416356195fd5f15e55c95bd5b158556955d55153551950d5014d54c94bd48147544942d4114053e93cd3b138536935d3312e52c92bd2b12a528927d26125523922d2112051e91dd1c11b519917d16115513912d1211050e90dd0b108506905d05104503901d011004fe8fccfa0f94f78f6cf60f54f48f1cee0ec4ea8e8ce50e34e28e0ce00df4dd8dbcda0d84d78d5cd50d44d28d1ccf0cb4c98c7cc70c54c48c3cc20c04bd8bbcba0b84b68b5cb30b04ae8adcad0ac4ab8a9ca80a34a18a0c9f09e49c899c98095493892c9108f48d88cc8c08a488886c85084482880c7f07e47c87ac79076474872c7106f46d86ac69068467866c66064463860c5e05d45c85ac58057455854c5305145084fc4d04b449848c47046444843c4204043f83cc3b03a438835c3403242f82dc29026423820c1e01b418817c1601341080dc0b009405803c0013fdc564d4f7bb8ac9a9ef471593539fee0b26a77ddc564d4eeeb9ca929ddd74d4e539fae3b22a73f5c36454f5fb24c8a9df97099153bdee4b22a77ddc56454efdb82c8a9ebd6419153d7ec92a2a7775ce5454eefb9aa8a9ddd74d4d539fae9b0aa77edc16154))
def g231H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x83d92163fc0c4101229300004a8b1600000073a000000e0d000334505804000c12000a2600050f402b19000000000000f1a3a2d2f642fa7ba3000a00000000b45433d2b808899e1c03943c000000000000000820217000e9f42402500000032900a000000b41000000000118000000c3e00033500000022a000206000915d0e000e3658100010700062700002da38000a84809a23d1122ef1fd0ba1b6a4a9d000000f1de43932f1423b00044482c740713501ba600300051ef37000a3122814000228951846b204041a480)
def g231D7 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (0x406042c1a10c78608242830040909141802c2160c30909103105840618b045a24280416890a0080c6161021684203101a108309085a21218b442431618216182080c5c1107a21218445047883c3043c304101c11e2101e14382407862c1840c1810818b121031210b020c3088808310586082220c18104105e01426020304098078c105840f8030a103600e2070d805880808b07805200f00f1026018184c0303c4861e010789c0304081c36016284161f00614587c0184081f006162840f803082c207c018516103e00c28202101e0148601e182038032004104078078e10587c0185c42d08309806162700c10384c01840e1300610583c0384161300c105e00c18bc03031d8080c1018ec03c4083f00c107e01818fc03031e3300e100c3c0404070700a162838380509047e01420bc028309805060c1e01c2c41e0f00e105e01c1e012303463f00e102410f8058a130410e20bc0243883f0410e201c11c3c0263861300c1620f09806082c4e01820bc03031f806063b00b182101e3b00c1478ec0304431f0061c2600c20b0f803082c3861020b0f803082c3e00c2440f80309042600e241c0283e5be40e33e1fe04df0dcedbada6d8bd69d55d41d2dd12cfecdccb3c98c76c5bc4ec2cbfcbe8bc6bb2b9eb83b68b54b40b1eb03ae1acdab9a97a7ca61a46a2ba17a039e89c69b299796e94c92a9018df8bd89487285783c81a7f87cf7a678475b7397106e76be6a36886516285f85d65b459257054e5335184f64d44b249747c45a43840f3ed3cb3a938e36c34a32f3142f22c92a728526324822d20b1e91c71ac19116f1461241090e70c50a308105f03d01b000ff99353ff59353ffd5253ff95253ffd9153ff99153ff59153ff19153ffd5153ff95153ff55153ffd4d53ffd8553ff58553ffd8153ff58153ff95053ff55053ffd5243ff55243ffd9543ff99543ff59543ff19543ffd4d43ff54d43ffd8143ff58143ff59350ff55350ff58f50ff54f50ff50f50ff59150ff55150ff58d50ff54d50ff50d50ff58550ff54550ffd4f40ff54f40ffd4d40ff54d40ffd5330ff55330ffd5130ff55130bf59353bf58753bf58353bf59653bf59253f7d4e53bfd9153f7d4d53bfd8553bfd8153fed8153fe18153bf99453bf59053f754c53bf99643bf59643bf59243f754e43bfd9543bf99543bf59543bf19543f794d43f754d43bfd8143bf99443bf59443bf59350bf58f50dfd4f50df54f50bf58750bfd9150bfd8d50dfd4d50df54d50bfd8550fed4150bf99740bf59740ef55340bf58f40ef50f40bf99540bf59540ef55140ef50d40fe54140bf99730bf59730bf59330f754f30fed4330fe50330bf99530bf59530bf59130f754d30fe54130bf99510bf59510fe54110bed8153af99053af59053bb58853bd58453be58053bd58643b798f40b758f40) else (0x16084442c3160840610b080c34224208890a0101890a08b0a084061a28210189041842c604))
def g231H7 (j : Nat) : Nat := if 3 ≤ j then 0 else (if j<1 then (0x3a802727960000004a0c000000000323000000000000000000000005ccd58a0000000000001259c10800312600000000015960000000000b740000440000000000d4e8000000000000000318eee5856800000000000056b1c491e171379f400000053980000000a00000000c04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002565ad0000000000000000000000000023400000000000000000a340000000000d0cf3840000000000001b260000000002b700000002094000000d6ccaac000000000701400000000000000000000570001d640000000000000000000000000000073c000000000000065b4000000000000000179b00000000000000000000001e1500000000000000000000000000000000000000000000000000000000001e320000000000000000537f1a800040c000000000000000000025020000000000000000000000000184200000000000000004d800000000000000000e3e000000000000000000000000000000000001ea90000002d74000000000000000000000000000000000000000000933000000021894ffd0400000000000038a400000000000000000000de40016b1000000249c00000072600000000000000000000000000000000000051adc9e0000000000000000a6980000000000000003988000000000000148e0000003410a130000000000000000000000102d3640000000000000000000000000000000000000000000000000000000000121b0000000000000b6f000000000000000000000000000000000000000000000000000000000000000000000494000000000000000000000000000000000000000000000000000000001f800000000000056499aa0000004b380000000000000000000000000000000000000000000000005290000000000000000000000000000000000000000000000000000000000000000000000000000000000a55b5e80000010be000490511e000e5d800000000000000000000000000000c73262a3e0b28001cc1000000000000000000000010cfb3680000000000000000000000f648000000000000000000000004680000000000000000000000b28c90c000000648000000000039f800000000000000013ac00000022d400000000000000000000003194000000000000288bce0000000043c00000023180000000000000001e0400000000000000007a2df02000000000000000000000000000000006c6318600000043372be00000000000000000000000000c4dac13a28cd800000053930ae0000000000000000000000206800000000008fe000c40000000042700000000006310620400000802012010c0600000000200200005800040031680201) else (if j<2 then (0x8a8b9580000000000000000000000000000042300000000000000001258000000231b85c000000000001c000000000000000000000028cc00101d64d80000000000000000000000c238000000000000000000000000000000000000000000001340000000000069e9490b40f54000fc48000000000d08cd1c00000000000030d2000000000000000032d8000000000468800050c00000000000000000000650000000000000000000000071ebf3941a00000000018a5000000000000000000000000000000000000000d3a80000000000000003e0c00000009b8001e7400000000000000002aa800000000000000000000007a0800000093c80012340000000000001830000000000000000000018ee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000021460000000002599b17000036c0000000000000000000000000000088900000000000000000000000783000000000000071a89c8001816000000050a291000000000000000063680000000004a5081a640000582c0014b83b6000000000000000000000000000000000000f73000000000026e8000000000000000000000031d000200c0002eab871e368dc0000003e920000000000000000210000000000000000014a0000000735000084661d8000000000000000000000000000030c800000000000000000005acc001a2800022bc00098d000000000000000058f40000000000000001590d978000000000000000000000000000000000008c70000000000000000000029900000000000000000000000000000000000000000042d800000000066a184400000000000880000000000000000f3080000000000048000001b980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000492000c840000b476670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010140000000000000000000000000033000000000000000000000000000000095000000000000000000000000000000000000000000000000000000000000000000000c4d0000000000315000000000032a5c72f6ea0a242000000000000000e0000ed20000000cf6000000000000000000060f00000000007d2800000000000000000000001a8800000000000000000000001df800100f00000000640000005e7c00000000000000000000000000001a2c0000003e3a0000000000000000000000000000000000000000000000000db0000f2d00000000000000002c56000000000000000000000000000000000000000000ece80001420000000000000000000000000054800000000) else (0x18ba0000000000000000a00ca9945e0004970000001a1f0000000000000000000000000000000000000000001b8c000000307193000000066b80000000000000000000ea70000000001cdf0000000000000000584000000062c1af0000029ac60000001e0300000020b80000000000001c3600000000000000000003d7e00000000000000000000000000000000000000081200000000000000000000001cd6c3b3a5c000000c5c80000000000000000001a2e33f0000000000000000000000000032c00000000000002c6e0002b4000000000000000001c4000000521c00000000000010bc00000000000000000000000000000000792c000000000000000000000039c40000000000000000848000000000000035b8000000000000000000000000000000006c08d13308000000000000000000093800000000000000000000000000214c00000000000000000000000002752000000000000000014a80018be0000)))
def g231D8 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x4043e030510780610112030410204b1e01870841e018528980c1071201840503a030504f3a030518180a10680e0c90601c42603033a0303cc5eab92c843a998a8421989c300c003fea7fe53fea9ff14ffc87fd43fe21ffd43faa1ff40fea07fcc3fa61fd10)
def g231H8 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x92766bc0d6f53c8e53a65d7400024d56e000eae107ee425b00080e0426441b0704b2a789828503d181670006751cb071915b11c9b0e54735c954b8df82bc3c11dd3145d61a755133668930377b994490004d7a5ad47000840e6d01e659a45226c25d05a01000000000698e565d2d2d10b020909b12450b62d1793e40254eb2ed2115813209e15f21c724edcc38f54200a61c08bd55e683bb37a22b6470fe101361630ca54867099a25ce6f58e543952335d4600083fa1f000d16bafa29051ada7ee372a6623905e9de14c64a62c76064180a71483486912f0ef8dd64fde7c19e13b3a523000f1b80c86ad76d06b3d000b5776cb9c1802a1043e18140212701374004767640f0301218f2b00230f61023706002d000010310000)
def g231D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x8200ff
def g231H9 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x71c56000000000895b58c00008a000016d000000000a0002503b6d003820032000000019002b20019800003d0000001d1000030a00000000000cad080000004f0012c750008c00000000000204)
def g231L : Nat → Packing
  | 4 => (6,5,5,0,0,5,0,g231D4)
  | 5 => (70,4,5,0,0,9,0,g231D5)
  | 6 => (231,3,5,0,0,12,0,g231D6)
  | 7 => (120,2,5,0,0,12,0,g231D7)
  | 8 => (14,1,5,0,0,9,0,g231D8)
  | 9 => (1,0,5,0,0,0,0,g231D9)
  | _ => emptyPacking
def g231I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 17 0 7 3 0 g231H5
  | 6 => lookupWord 20 127 5 12 7 1 g231H6
  | 7 => lookupWord 72 1481 3 13 8 1 g231H7
  | 8 => lookupWord 37 163 8 12 7 1 g231H8
  | 9 => lookupWord 6 67 2 9 4 1 g231H9
  | _ => fun _ => none
def g231 : Forest := ⟨231,9,fun i => g231Y[i]?.getD (0,0),g231C,g231A,g231L,g231I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P4_0 : block g231 4 0 6=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B4 : block g231 4 0 6=true := g231P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P5_0 : block g231 5 0 70=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B5 : block g231 5 0 70=true := g231P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P6_0 : block g231 6 0 18=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P6_18 : block g231 6 18 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P6_114 : block g231 6 114 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P6_210 : block g231 6 210 21=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B6 : block g231 6 0 231=true := (@block_merge g231 6 0 114 117 (@block_merge g231 6 0 18 96 g231P6_0 g231P6_18) (@block_merge g231 6 114 96 21 g231P6_114 g231P6_210))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P7_0 : block g231 7 0 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P7_9 : block g231 7 9 63=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P7_72 : block g231 7 72 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B7 : block g231 7 0 120=true := (@block_merge g231 7 0 9 111 g231P7_0 (@block_merge g231 7 9 63 48 g231P7_9 g231P7_72))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P8_0 : block g231 8 0 14=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B8 : block g231 8 0 14=true := g231P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P9_0 : block g231 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B9 : block g231 9 0 1=true := g231P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231T : checkedTables g231 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g231 0 0 0 = true)
  · exact (rfl : block g231 1 0 0 = true)
  · exact (rfl : block g231 2 0 0 = true)
  · exact (rfl : block g231 3 0 0 = true)
  · exact g231B4
  · exact g231B5
  · exact g231B6
  · exact g231B7
  · exact g231B8
  · exact g231B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231G : graphValid g231 (boundsBefore K219) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low231 : Lower true (varsX 231) (qG_ 231) 10 := lower_forest (g:=g231) (i:=0) (hints:=16778597) (before_sound K219 V219) g231G g231T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior510 : Lower true (varsX 510) (qG_ 510) 11 := by
  have h := lift_ok (u := true) (ms := ([48,49,117,118]).map swapRows ++ fixRows 16 0)
    (raw := varsX 510) (T := qG_ 510) (xs := [(inputs.getD 4 zero,2,18)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low231
  have card : (([(inputs.getD 4 zero,2,18)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior509 : Lower true (varsX 509) (qG_ 509) 11 := by
  have h := lift_ok (u := true) (ms := ([80,49,50,84,101]).map swapRows ++ fixRows 64 0)
    (raw := varsX 509) (T := qG_ 509) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low231
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior507 : Lower true (varsX 507) (qG_ 507) 11 := by
  have h := lift_ok (u := true) (ms := ([96,97,67,116,118]).map swapRows ++ fixRows 32 0)
    (raw := varsX 507) (T := qG_ 507) (xs := [(inputs.getD 5 zero,2,34)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low219
  have card : (([(inputs.getD 5 zero,2,34)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior503 : Lower true (varsX 503) (qG_ 503) 11 := by
  have h := lift_ok (u := true) (ms := ([33,84,101,118]).map swapRows ++ fixRows 128 0)
    (raw := varsX 503) (T := qG_ 503) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low231
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior495 : Lower true (varsX 495) (qG_ 495) 11 := by
  have h := lift_ok (u := true) (ms := ([48,49,117,118]).map swapRows ++ fixRows 1 0)
    (raw := varsX 495) (T := qG_ 495) (xs := [(inputs.getD 0 zero,8,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low231
  have card : (([(inputs.getD 0 zero,8,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior494 : Lower true (varsX 494) (qG_ 494) 10 := by
  have h := lift_ok (u := true) (ms := ([48,49,117,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 494) (T := qG_ 494) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low231
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior479 : Lower true (varsX 479) (qG_ 479) 11 := by
  have h := lift_ok (u := true) (ms := ([96,97,67,116,118]).map swapRows ++ fixRows 4 0)
    (raw := varsX 479) (T := qG_ 479) (xs := [(inputs.getD 2 zero,64,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low219
  have card : (([(inputs.getD 2 zero,64,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior475 : Lower true (varsX 475) (qG_ 475) 10 := by
  have h := lift_ok (u := true) (ms := ([96,97,67,116,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 475) (T := qG_ 475) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low219
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior447 : Lower true (varsX 447) (qG_ 447) 11 := by
  have h := lift_ok (u := true) (ms := ([80,49,50,84,101]).map swapRows ++ fixRows 2 0)
    (raw := varsX 447) (T := qG_ 447) (xs := [(inputs.getD 1 zero,16,18)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low231
  have card : (([(inputs.getD 1 zero,16,18)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior445 : Lower true (varsX 445) (qG_ 445) 10 := by
  have h := lift_ok (u := true) (ms := ([80,49,50,84,101]).map swapRows ++ fixRows 0 0)
    (raw := varsX 445) (T := qG_ 445) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low231
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior383 : Lower true (varsX 383) (qG_ 383) 11 := by
  have h := lift_ok (u := true) (ms := ([33,84,101,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 383) (T := qG_ 383) (xs := [(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low231
  have card : (([(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior375 : Lower true (varsX 375) (qG_ 375) 10 := by
  have h := lift_ok (u := true) (ms := ([33,84,101,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 375) (T := qG_ 375) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low231
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior506 : Lower true (varsX 506) (qG_ 506) 9 := by
  have h := lift_ok (u := true) (ms := ([32,33,50,117,118]).map swapRows ++ fixRows 16 0)
    (raw := varsX 506) (T := qG_ 506) (xs := [(inputs.getD 4 zero,2,18)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low227
  have card : (([(inputs.getD 4 zero,2,18)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior501 : Lower true (varsX 501) (qG_ 501) 9 := by
  have h := lift_ok (u := true) (ms := ([33,84,101,118]).map swapRows ++ fixRows 128 0)
    (raw := varsX 501) (T := qG_ 501) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low227
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior491 : Lower true (varsX 491) (qG_ 491) 9 := by
  have h := lift_ok (u := true) (ms := ([32,33,50,117,118]).map swapRows ++ fixRows 1 0)
    (raw := varsX 491) (T := qG_ 491) (xs := [(inputs.getD 0 zero,8,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low227
  have card : (([(inputs.getD 0 zero,8,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior439 : Lower true (varsX 439) (qG_ 439) 9 := by
  have h := lift_ok (u := true) (ms := ([33,84,101]).map swapRows ++ fixRows 2 0)
    (raw := varsX 439) (T := qG_ 439) (xs := [(inputs.getD 1 zero,16,18)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low227
  have card : (([(inputs.getD 1 zero,16,18)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior431 : Lower true (varsX 431) (qG_ 431) 9 := by
  have h := lift_ok (u := true) (ms := ([64,65,67,117,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 431) (T := qG_ 431) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low215
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior382 : Lower true (varsX 382) (qG_ 382) 9 := by
  have h := lift_ok (u := true) (ms := ([48,117]).map swapRows ++ fixRows 0 0)
    (raw := varsX 382) (T := qG_ 382) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low215
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior381 : Lower true (varsX 381) (qG_ 381) 9 := by
  have h := lift_ok (u := true) (ms := ([33,84,101,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 381) (T := qG_ 381) (xs := [(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low227
  have card : (([(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior373 : Lower true (varsX 373) (qG_ 373) 8 := by
  have h := lift_ok (u := true) (ms := ([33,84,101,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 373) (T := qG_ 373) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low227
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior508 : Lower true (varsX 508) (qG_ 508) 8 := by
  have h := lift_ok (u := true) (ms := ([16,65,66,67,100,117]).map swapRows ++ fixRows 16 0)
    (raw := varsX 508) (T := qG_ 508) (xs := [(inputs.getD 4 zero,64,80)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 4 zero,64,80)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior505 : Lower true (varsX 505) (qG_ 505) 8 := by
  have h := lift_ok (u := true) (ms := ([66,83,84]).map swapRows ++ fixRows 64 0)
    (raw := varsX 505) (T := qG_ 505) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior502 : Lower true (varsX 502) (qG_ 502) 8 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 128 0)
    (raw := varsX 502) (T := qG_ 502) (xs := [(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior499 : Lower true (varsX 499) (qG_ 499) 8 := by
  have h := lift_ok (u := true) (ms := ([32,33,67,84,118]).map swapRows ++ fixRows 128 0)
    (raw := varsX 499) (T := qG_ 499) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior493 : Lower true (varsX 493) (qG_ 493) 8 := by
  have h := lift_ok (u := true) (ms := ([48]).map swapRows ++ fixRows 64 0)
    (raw := varsX 493) (T := qG_ 493) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior478 : Lower true (varsX 478) (qG_ 478) 8 := by
  have h := lift_ok (u := true) (ms := ([32,82,83,100,117]).map swapRows ++ fixRows 4 0)
    (raw := varsX 478) (T := qG_ 478) (xs := [(inputs.getD 2 zero,64,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low91
  have card : (([(inputs.getD 2 zero,64,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior477 : Lower true (varsX 477) (qG_ 477) 8 := by
  have h := lift_ok (u := true) (ms := ([112,66,67,116,101,118]).map swapRows ++ fixRows 4 0)
    (raw := varsX 477) (T := qG_ 477) (xs := [(inputs.getD 2 zero,64,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 2 zero,64,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior471 : Lower true (varsX 471) (qG_ 471) 8 := by
  have h := lift_ok (u := true) (ms := ([33,67,116,101]).map swapRows ++ fixRows 4 0)
    (raw := varsX 471) (T := qG_ 471) (xs := [(inputs.getD 2 zero,64,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 2 zero,64,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior463 : Lower true (varsX 463) (qG_ 463) 8 := by
  have h := lift_ok (u := true) (ms := ([96,97,99,84,117]).map swapRows ++ fixRows 4 0)
    (raw := varsX 463) (T := qG_ 463) (xs := [(inputs.getD 2 zero,64,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low91
  have card : (([(inputs.getD 2 zero,64,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior443 : Lower true (varsX 443) (qG_ 443) 8 := by
  have h := lift_ok (u := true) (ms := ([33,84,101]).map swapRows ++ fixRows 128 0)
    (raw := varsX 443) (T := qG_ 443) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low109
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior427 : Lower true (varsX 427) (qG_ 427) 7 := by
  have h := lift_ok (u := true) (ms := ([64,65,67,117,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 427) (T := qG_ 427) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low211
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior415 : Lower true (varsX 415) (qG_ 415) 8 := by
  have h := lift_ok (u := true) (ms := ([16,67,116,117,118]).map swapRows ++ fixRows 4 0)
    (raw := varsX 415) (T := qG_ 415) (xs := [(inputs.getD 2 zero,128,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low211
  have card : (([(inputs.getD 2 zero,128,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior379 : Lower true (varsX 379) (qG_ 379) 8 := by
  have h := lift_ok (u := true) (ms := ([33,84,101]).map swapRows ++ fixRows 64 0)
    (raw := varsX 379) (T := qG_ 379) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low109
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior378 : Lower true (varsX 378) (qG_ 378) 7 := by
  have h := lift_ok (u := true) (ms := ([32,50,117]).map swapRows ++ fixRows 0 0)
    (raw := varsX 378) (T := qG_ 378) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low211
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior351 : Lower true (varsX 351) (qG_ 351) 8 := by
  have h := lift_ok (u := true) (ms := ([112,65,115,117]).map swapRows ++ fixRows 4 0)
    (raw := varsX 351) (T := qG_ 351) (xs := [(inputs.getD 2 zero,64,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low211
  have card : (([(inputs.getD 2 zero,64,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior319 : Lower true (varsX 319) (qG_ 319) 8 := by
  have h := lift_ok (u := true) (ms := ([33,84,101]).map swapRows ++ fixRows 4 0)
    (raw := varsX 319) (T := qG_ 319) (xs := [(inputs.getD 2 zero,32,36)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low109
  have card : (([(inputs.getD 2 zero,32,36)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior315 : Lower true (varsX 315) (qG_ 315) 7 := by
  have h := lift_ok (u := true) (ms := ([33,84,101]).map swapRows ++ fixRows 0 0)
    (raw := varsX 315) (T := qG_ 315) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low109
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior504 : Lower true (varsX 504) (qG_ 504) 6 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,118]).map swapRows ++ fixRows 80 0)
    (raw := varsX 504) (T := qG_ 504) (xs := [(inputs.getD 4 zero,64,80),(inputs.getD 6 zero,16,80)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,64,80),(inputs.getD 6 zero,16,80)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior500 : Lower true (varsX 500) (qG_ 500) 6 := by
  have h := lift_ok (u := true) (ms := ([33,84]).map swapRows ++ fixRows 144 0)
    (raw := varsX 500) (T := qG_ 500) (xs := [(inputs.getD 4 zero,64,80),(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,64,80),(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior498 : Lower true (varsX 498) (qG_ 498) 6 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 160 0)
    (raw := varsX 498) (T := qG_ 498) (xs := [(inputs.getD 5 zero,2,34),(inputs.getD 7 zero,16,144)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,2,34),(inputs.getD 7 zero,16,144)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior497 : Lower true (varsX 497) (qG_ 497) 6 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 160 0)
    (raw := varsX 497) (T := qG_ 497) (xs := [(inputs.getD 5 zero,64,96),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,64,96),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior489 : Lower true (varsX 489) (qG_ 489) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 96 0)
    (raw := varsX 489) (T := qG_ 489) (xs := [(inputs.getD 5 zero,8,40),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,8,40),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior470 : Lower true (varsX 470) (qG_ 470) 6 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 132 0)
    (raw := varsX 470) (T := qG_ 470) (xs := [(inputs.getD 2 zero,64,68),(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,64,68),(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior469 : Lower true (varsX 469) (qG_ 469) 6 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 132 0)
    (raw := varsX 469) (T := qG_ 469) (xs := [(inputs.getD 2 zero,64,68),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,64,68),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior466 : Lower true (varsX 466) (qG_ 466) 5 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 128 0)
    (raw := varsX 466) (T := qG_ 466) (xs := [(inputs.getD 7 zero,16,144)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,16,144)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior461 : Lower true (varsX 461) (qG_ 461) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 68 0)
    (raw := varsX 461) (T := qG_ 461) (xs := [(inputs.getD 2 zero,64,68),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,64,68),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior446 : Lower true (varsX 446) (qG_ 446) 7 := by
  have h := lift_ok (u := true) (ms := ([33,84,118]).map swapRows ++ fixRows 26 0)
    (raw := varsX 446) (T := qG_ 446) (xs := [(inputs.getD 1 zero,16,18),(inputs.getD 3 zero,32,40),(inputs.getD 4 zero,2,18)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18),(inputs.getD 3 zero,32,40),(inputs.getD 4 zero,2,18)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior442 : Lower true (varsX 442) (qG_ 442) 6 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,118]).map swapRows ++ fixRows 18 0)
    (raw := varsX 442) (T := qG_ 442) (xs := [(inputs.getD 1 zero,16,18),(inputs.getD 4 zero,2,18)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18),(inputs.getD 4 zero,2,18)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior438 : Lower true (varsX 438) (qG_ 438) 6 := by
  have h := lift_ok (u := true) (ms := ([33,84,118]).map swapRows ++ fixRows 18 0)
    (raw := varsX 438) (T := qG_ 438) (xs := [(inputs.getD 1 zero,16,18),(inputs.getD 4 zero,2,18)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18),(inputs.getD 4 zero,2,18)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior435 : Lower true (varsX 435) (qG_ 435) 6 := by
  have h := lift_ok (u := true) (ms := ([16,118]).map swapRows ++ fixRows 34 0)
    (raw := varsX 435) (T := qG_ 435) (xs := [(inputs.getD 1 zero,16,18),(inputs.getD 5 zero,2,34)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18),(inputs.getD 5 zero,2,34)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior407 : Lower true (varsX 407) (qG_ 407) 6 := by
  have h := lift_ok (u := true) (ms := ([16,118]).map swapRows ++ fixRows 6 0)
    (raw := varsX 407) (T := qG_ 407) (xs := [(inputs.getD 1 zero,16,18),(inputs.getD 2 zero,128,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18),(inputs.getD 2 zero,128,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior397 : Lower true (varsX 397) (qG_ 397) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 4 0)
    (raw := varsX 397) (T := qG_ 397) (xs := [(inputs.getD 2 zero,128,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,128,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior380 : Lower true (varsX 380) (qG_ 380) 6 := by
  have h := lift_ok (u := true) (ms := ([33,84]).map swapRows ++ fixRows 24 0)
    (raw := varsX 380) (T := qG_ 380) (xs := [(inputs.getD 3 zero,32,40),(inputs.getD 4 zero,64,80)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,32,40),(inputs.getD 4 zero,64,80)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior377 : Lower true (varsX 377) (qG_ 377) 6 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 40 0)
    (raw := varsX 377) (T := qG_ 377) (xs := [(inputs.getD 3 zero,1,9),(inputs.getD 5 zero,8,40)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9),(inputs.getD 5 zero,8,40)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior367 : Lower true (varsX 367) (qG_ 367) 7 := by
  have h := lift_ok (u := true) (ms := ([84]).map swapRows ++ fixRows 13 0)
    (raw := varsX 367) (T := qG_ 367) (xs := [(inputs.getD 0 zero,8,9),(inputs.getD 2 zero,32,36),(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 0 zero,8,9),(inputs.getD 2 zero,32,36),(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior365 : Lower true (varsX 365) (qG_ 365) 6 := by
  have h := lift_ok (u := true) (ms := ([33,84]).map swapRows ++ fixRows 9 0)
    (raw := varsX 365) (T := qG_ 365) (xs := [(inputs.getD 0 zero,8,9),(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 0 zero,8,9),(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior363 : Lower true (varsX 363) (qG_ 363) 6 := by
  have h := lift_ok (u := true) (ms := ([84]).map swapRows ++ fixRows 9 0)
    (raw := varsX 363) (T := qG_ 363) (xs := [(inputs.getD 0 zero,8,9),(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 0 zero,8,9),(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior349 : Lower true (varsX 349) (qG_ 349) 6 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 12 0)
    (raw := varsX 349) (T := qG_ 349) (xs := [(inputs.getD 2 zero,64,68),(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,64,68),(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior345 : Lower true (varsX 345) (qG_ 345) 5 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 8 0)
    (raw := varsX 345) (T := qG_ 345) (xs := [(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior342 : Lower true (varsX 342) (qG_ 342) 5 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 4 0)
    (raw := varsX 342) (T := qG_ 342) (xs := [(inputs.getD 2 zero,64,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,64,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior338 : Lower true (varsX 338) (qG_ 338) 4 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 0 0)
    (raw := varsX 338) (T := qG_ 338) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior476 : Lower true (varsX 476) (qG_ 476) 5 := by
  have h := lift_ok (u := true) (ms := ([16,65,66,67,100,117]).map swapRows ++ fixRows 16 0)
    (raw := varsX 476) (T := qG_ 476) (xs := [(inputs.getD 4 zero,64,80)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([(inputs.getD 4 zero,64,80)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior414 : Lower true (varsX 414) (qG_ 414) 5 := by
  have h := lift_ok (u := true) (ms := ([16,49,67,101,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 414) (T := qG_ 414) (xs := [(inputs.getD 3 zero,128,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([(inputs.getD 3 zero,128,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior406 : Lower true (varsX 406) (qG_ 406) 4 := by
  have h := lift_ok (u := true) (ms := ([16,49,67,101,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 406) (T := qG_ 406) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior335 : Lower true (varsX 335) (qG_ 335) 5 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 4 0)
    (raw := varsX 335) (T := qG_ 335) (xs := [(inputs.getD 2 zero,64,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([(inputs.getD 2 zero,64,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior333 : Lower true (varsX 333) (qG_ 333) 4 := by
  have h := lift_ok (u := true) (ms := ([101]).map swapRows ++ fixRows 0 0)
    (raw := varsX 333) (T := qG_ 333) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior318 : Lower true (varsX 318) (qG_ 318) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 8 0)
    (raw := varsX 318) (T := qG_ 318) (xs := [(inputs.getD 3 zero,32,40)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([(inputs.getD 3 zero,32,40)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior314 : Lower true (varsX 314) (qG_ 314) 4 := by
  have h := lift_ok (u := true) (ms := ([16,66,67]).map swapRows ++ fixRows 0 0)
    (raw := varsX 314) (T := qG_ 314) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior303 : Lower true (varsX 303) (qG_ 303) 5 := by
  have h := lift_ok (u := true) (ms := ([48,33]).map swapRows ++ fixRows 4 0)
    (raw := varsX 303) (T := qG_ 303) (xs := [(inputs.getD 2 zero,32,36)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([(inputs.getD 2 zero,32,36)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior283 : Lower true (varsX 283) (qG_ 283) 4 := by
  have h := lift_ok (u := true) (ms := ([33,84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 283) (T := qG_ 283) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
def generatedKnown : List (Nat × Nat) := [(510,11),(509,11),(507,11),(503,11),(495,11),(494,10),(479,11),(475,10),(447,11),(445,10),(383,11),(375,10),(506,9),(501,9),(491,9),(439,9),(431,9),(382,9),(381,9),(373,8),(508,8),(505,8),(502,8),(499,8),(493,8),(478,8),(477,8),(471,8),(463,8),(443,8),(427,7),(415,8),(379,8),(378,7),(351,8),(319,8),(315,7),(504,6),(500,6),(498,6),(497,6),(489,6),(470,6),(469,6),(466,5),(461,6),(446,7),(442,6),(438,6),(435,6),(407,6),(397,5),(380,6),(377,6),(367,7),(365,6),(363,6),(349,6),(345,5),(342,5),(338,4),(476,5),(414,5),(406,4),(335,5),(333,4),(318,5),(314,4),(303,5),(283,4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem generatedPrior : Known true generatedKnown := by
  intro e h
  simp only [generatedKnown, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prior510
  · exact prior509
  · exact prior507
  · exact prior503
  · exact prior495
  · exact prior494
  · exact prior479
  · exact prior475
  · exact prior447
  · exact prior445
  · exact prior383
  · exact prior375
  · exact prior506
  · exact prior501
  · exact prior491
  · exact prior439
  · exact prior431
  · exact prior382
  · exact prior381
  · exact prior373
  · exact prior508
  · exact prior505
  · exact prior502
  · exact prior499
  · exact prior493
  · exact prior478
  · exact prior477
  · exact prior471
  · exact prior463
  · exact prior443
  · exact prior427
  · exact prior415
  · exact prior379
  · exact prior378
  · exact prior351
  · exact prior319
  · exact prior315
  · exact prior504
  · exact prior500
  · exact prior498
  · exact prior497
  · exact prior489
  · exact prior470
  · exact prior469
  · exact prior466
  · exact prior461
  · exact prior446
  · exact prior442
  · exact prior438
  · exact prior435
  · exact prior407
  · exact prior397
  · exact prior380
  · exact prior377
  · exact prior367
  · exact prior365
  · exact prior363
  · exact prior349
  · exact prior345
  · exact prior342
  · exact prior338
  · exact prior476
  · exact prior414
  · exact prior406
  · exact prior335
  · exact prior333
  · exact prior318
  · exact prior314
  · exact prior303
  · exact prior283
def generatedSamples : Array (Bits × Bits) := #[(BitVec.ofNat 152 (0x38007003c0480012790006930312cc2673ff), BitVec.ofNat 152 (0x400880129140080012290002910112cc023155)),(BitVec.ofNat 152 (0x3807c0190259c60009b1c04a30fdb9ccc), BitVec.ofNat 152 (0x12500100480090259c60008b1400a3054a94cc)),(BitVec.ofNat 152 (0xc00c01800201461f8024e3e098c3f0e3e0f0), BitVec.ofNat 152 (0x146168024a3a088c350e3e0f0)),(BitVec.ofNat 152 (0x700000e00cc0187e00238fc00e0fc00fc00ff), BitVec.ofNat 152 (0x10224a800840186a00238fc00a0e400fc00aa)),(BitVec.ofNat 152 (0x380070000f1021f800043f0000ff0000ffff00), BitVec.ofNat 152 (0x88011005260021c800042d0000fe0000b54a00)),(BitVec.ofNat 152 (0xc007800ff0203e000007c00000ffffff000000), BitVec.ofNat 152 (0xc8099017b7402a0000054000005718aa000000)),(BitVec.ofNat 152 (0x7fff0003fc0000007ffffff000000000000), BitVec.ofNat 152 (0x25a66ee800bf4000000292544a000000000000)),(BitVec.ofNat 152 (0xfff80000003ffffffff8000000000000000000), BitVec.ofNat 152 (0x36f44b40483bd4314950000000000000000000)),(BitVec.ofNat 152 0, BitVec.ofNat 152 0)]
def generatedColumns : List ColumnInfo := [(1,0,510,0,11),(2,0,509,0,11),(4,0,507,0,11),(8,0,503,0,11),(16,0,495,0,11),(17,0,494,0,10),(32,0,479,0,11),(36,0,475,0,10),(64,0,447,0,11),(66,0,445,0,10),(128,0,383,0,11),(136,0,375,0,10),(5,0,506,0,9),(10,0,501,0,9),(20,0,491,0,9),(72,0,439,0,9),(80,0,431,0,9),(129,0,382,0,9),(130,0,381,0,9),(138,0,373,0,8),(3,0,508,0,8),(6,0,505,0,8),(9,0,502,0,8),(12,0,499,0,8),(18,0,493,0,8),(33,0,478,0,8),(34,0,477,0,8),(40,0,471,0,8),(48,0,463,0,8),(68,0,443,0,8),(84,0,427,0,7),(96,0,415,0,8),(132,0,379,0,8),(133,0,378,0,7),(160,0,351,0,8),(192,0,319,0,8),(196,0,315,0,7),(7,0,504,0,6),(11,0,500,0,6),(13,0,498,0,6),(14,0,497,0,6),(22,0,489,0,6),(41,0,470,0,6),(42,0,469,0,6),(45,0,466,0,5),(50,0,461,0,6),(65,0,446,0,7),(69,0,442,0,6),(73,0,438,0,6),(76,0,435,0,6),(104,0,407,0,6),(114,0,397,0,5),(131,0,380,0,6),(134,0,377,0,6),(144,0,367,0,7),(146,0,365,0,6),(148,0,363,0,6),(162,0,349,0,6),(166,0,345,0,5),(169,0,342,0,5),(173,0,338,0,4),(35,0,476,0,5),(97,0,414,0,5),(105,0,406,0,4),(176,0,335,0,5),(178,0,333,0,4),(193,0,318,0,5),(197,0,314,0,4),(208,0,303,0,5),(228,0,283,0,4)]
def genData7 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x1e396ccd82d549d2213c6cc15243c6090c0c038dae97a0e89985d950e35ba5e83a36617654387ae9fa0e89985d950e1dba7e83a36617654385ee9fa5e81985d950e16fa7e97a26617654385be9fa5e499061d65e15fa7e97a3661765434d6ed7b065b9361d50d1dbb7ec196e4d87543457edfb565b9361d50c9dbb7ec3a36598754325bedfb5e89985d560c96fb7ed7a26418759725b6ddb568a985d510c95fb7ed7a366175583257edfb5e8d9661d50c3cfb3ec9a9a6176542f1af09985d5605d950bc5bc366175581765428f3f0db968a985d510)
def genData8 (j : Nat) : Nat := if 3 ≤ j then 0 else (if j<1 then (0x35b7d2f44c830eb2eb6fa5e499061d65d6df2bd132ec32a1adbe57a261d805975b6dab454c2ea886b5fb5e8d985d560d6bf6bd1b2cc3aa1ad7e97a3661755835afd2f46cc2cab86b5fa5e8d9761950d6bf4bd1b2cc3aa1ad7e97a3641875975afcaf46cbb0ca86b5f95e8d8761950d3f74fd032cc3aa1a7ee9fa0655875834fdcbf40cab0eb069efb7e89985d950d3df6fd1330baac1a7bedfa2641875974f7d3f44cc2eca869efa7e89985d560d3df4fd132cc3aa1a7be9fa2655875834f7d3f44c830eb2e9ef97e899561d60d3df2fd130ac02eda7b6dda2a61754434efdbf46cc2eab069dfb7e8d985d510d3bf6fd1b2cc3aa1a77edfa3645875434efd3f46cc2eca869dfa7e8d985d560d3bf4fd1b30baa21a77e9fa3659875434efd3f46cab0eb069dfa7e8d9561d10d3bf4fd1b22c3aa1a77e9fa3641875974efd3f46c830ea8e9df97e8d9561d60d3bb6fd1b30bb2a1a5fe9fa5661755834bfd3f4acb30ea8697fa7e959061d65d2fb4ed2d30baac19faec3a2661765433f5d8744cc2eab067eba0e89985d950cfd741d1330baac19f6ec3a3661765433edd0746cc2eca867dba0e8d985d560cf9f47d1330bb2a19f3e8fa2661755833e7d1f24c830eb2e7cfa3e499061576cef74bd0330bb2a19dee57a065d865433b7d934bcc2eca8676fa5e89985d950cedf4bc9320c3acb9dbe57a265d865433b7caf44cbb00b2e75fb5e8d985d950cebf4bd1b30bb2a19d7e57a365d865433afcaf46cbb00b2e5efa7e499061576cbdf2fd132ac02ed977e5fa3655805db1f7dcf44cc2eab063efb26a6985d950c7df53d1330baac18fb6e5a2a61754431efdcf46cc2eab063dfb36a6985d950c7bf66d4d30baa218f7ea7a366175582fb5d9352aba0ca85f5bb36a55741950bdd764cc2c0bb2a17b6ecd9858176542ef5d9330b82eca85ddbb3661705d950bbaf66cc2e2baa2175e6dea955d06542eb7d9330baaeca85d5fb3661755d950b9df64cc2ecbaac1737ecd985d975582e3edad30bb2eab05bcfb36839261d65b6df6ad0724c3acb67bedda0e4987596bf3d8b49c930eb2d7e7b16539261d65af9f66d0724c3acb5f3ecda0e49855dabb7dab49c930eb2d76fb56839261d65aedf6aca724c3acb5bbed9a4e4987596b77db329c930eb2d5efb76839261576a7df70d2724c3acb4fbee194e498759673edaf50ca2ceb2c7efb26a6985d5608fbf66d4d30baac1b1ee9d65641765431e7d1f44cc2eca863cfa3e499061d65c6f74bd0330bb2a187ee9fa0661765430bfd3f4acc2eca8617da7696985d560b8f76ab42e0bb2a171eae97558176542e3c5d2eab02eca853e7b261f9161165a79f66d0724c3acb4f3ec9a6e4d875429e7d932dc9b0ea843efb26a6985d95087bf66d4d30bb2a10f7ecda9a61754428ecd9930b82eca851b9b4261705d950) else (if j<2 then (0xa20787f608204562261f5071011741c2e22040d07d820b87c16225070988941c2b8407c181b840721c1b840400000028e87da2ea26c1f4174007000e8be8809a2fa22c14368be88b07f0011a2fc22a1fc004119c11c8ba89a88707d051c88aa2ec1f414442e222b07d05100e8af09d07b8513c1bc142000000c1168fe89e88f07f06d05f84f82f81d002f045a4322fa27a23c1fc19417e0fe0be07400c9fc4f3a7493929b44d5a6112ea9604a2a4d9242912481a3e91d68e2469a31116a8a644ba2210f286442aa1010628224069ff8fd27da3e59ef0f427863b89db8ed67683af9d58e9a74439a9cb0e4671a3859c08dfe6fc37c9bd8dce6e436a9b30d866ae34f9a58d0e6783379998cba64e32298d8c4260c30197e8be25e82ef9758b8e5be2d49650afe5762b39578aaa54c2a194e8a5652228c94109de4e626e933898a4b0253927891e48023b91a08b245021d909883a41a2028fd87e63ea1f08f6079e3c61de8ed07623ae1d58ea074a39c1c98e287023721b18d686a23421998ca863630c1848be85ee2e216f8b4058e2c41608af85762b81548a6851628213f89f04f2276136897848623411588a043221010087c83d21e00eb873838a1c20df86f037218c0c486182ee1620a384b01fe0e4064831815609c04c82581260900258001f9aec99558176543eb5d932ab82eca87c7bb55a1705d950f8f74ecaac0bb2a1f1ee9d6564176543e3d5d2eab02eca87c79985d5605d950f8f2f1d2ac0bb2a1f1e5e19558176543e3cbc2cac82eca87c79685d5905d950f0fb0fd2ad0bb2a1ddaec99564176543abdd3b2ac82eca873ebb0e89985d950e7d741d1330bb2a1cf9ec987e45845979edd832dc9b0ea873dba0e8d985d950e79f66d0724c3acbcf3ec9a6e4d875439e7d932dc9b0ea873cfa3e89985d950e79f47c9320c3acbcdee97a0661765439b7d2f44cc2eca8736fa5e499061d65e6bf6acb726c3aa1cd7e97a3661765438fdd3f40cc2eca871efa7e89985d950e3df4fc9320c3acbc7b9e7a261d805978efdbb2dc9b0ea871dfa7e8d985d950e3bf4fd1b30baa21c77e9f93645875438bfd3f4acc2eca86f5b95e8d8741950d9f4f1d032ab3ac1b3b9e3a2655675835f5d8744cbb0ca86bebb0e899661d50d7d761d132ac3ac1afae83a265d865435f5d0744cb30ea86beba0e899561d60d7b761d1b2cc3aa1af6e83a365d865435edd0746cb30ea86bdba0e8d9561d60d79f47d1330bb2a1af3e8fa2661755835e7d1f44cc2cab86bcfa3e899761950d79f47d132cc3aa1af3e8fa2655875835e7d1f44c830eb2ebcfa3e499061d65d6f74bd032ec32a1adee97a0659875435bdcaf40cbb0ca86b6fb5e89985d560d6df6bd1330b2ae1adbed7a2641875975b7d2f44cc2eab06b6fa5e899859570d6df4bd132ec32a1adbe97a26598754) else (0x228e07f40038a3822d000c87c4672283d000428d046c183222050b828c888466a2ec1c668bc8809a2f223400311968ba88b0612a2ac18281f68bc880ec1b4002411d000ac1c143b70009e08103b700080edc002783b800ae21e08298f78209e0ee08298c783080efa2dc1c343bf00081150ef600303bf00080efc00203b68bf070d0efc00204543bd800c117a00203bf00080efc00203b439434f00100ed0e50d3c00403b68bb070c0000b0706c1c198705c00143b70009c001a8b05c00103b70009c001000000d88783080b82d800ae081d8a040efa2f6203219b0008a1c143b287090ecc1c2f0007c001f00050efc002d8004117600261f619f000d07d867a00328707a281a8b07c001f0007c00103bf000b600161f619f000d87d067c00303b68bd880f6181211b000ac1c1e8606c1c1f0007c00143bf000bc001d800588d847c003423611e800fa181e86050d3a18228b050e50d0a2c3f0007c0014a2f00080efc002f00050d3c00203bf000b6001439622d800d88d847c00338304003b68bd880ec1f600203c181a8705c00170007c18170005c001000000008641f0007c001d8005867c00261fe800bc001f0005867c00261fe800b6001623e800988fa00203a2de082000f00eba2c303c1de0c2783040000000919c110a4670442c12d01084881000000)))
def genIndex8 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x1cff02490de0c6f80a3e0e3da3c0c4f030fc1e0f033803a9d618b0193f06abe86bf869562b8000)
def genData9 (j : Nat) : Nat := if 9 ≤ j then 0 else (if j<4 then (if j<2 then (if j<1 then (0x9655d50bdeaa55741950bde69f9541950bde2a55741950bdbe899755950bdbe899655d50bd7e8d8755950bd7e8d8654d50bbee819559d60bbbe899559d60bb7e8d8558d60bb76963858d60b9fe959459d65b9fe959059d65b9fe95685d950b7ee9d905d950b7ee81955d970b7de85945d571b7be89955d970b77e8d905d571b3fe9d9059d65b3f6967859d60afee819761950afee819661d50afee819561d60afde859461d51afde858460d65afd6869854530afd6869848530afbe89985d950afbe89985d560afbe899859570afbe899761950afbe899761920afbe899661d50afbe899561d60afbe899061d65afbe898761165afbe898760165afbe898560176afb68a985d510afb68a9859530afb68a9858930afb68a984c960afb68a984c910afb68a9848530af7e8d985d950af7e8d985d560af7e8d985d510af7e8d9859570af7e8d9854d60af7e8d9854d10af7e8d9854570af7e8d9761950af7e8d9761510af7e8d9661d50af7e8d9661530af7e8d9561d60af7e8d9561d10af7e8d9561930af7e8d9560d10af7e8d9161d50af7e8d9161530af7e8d9061d65af7e8d9061d51af7e8d9061531af7e8d8761950af7e8d8760550af768e9854d60af768e9854d10af768e984c960af768e984c910adfe95985d560adfe959859570adfe959761950adfe959661d50adfe959061d65adf696985d560adf696985d510adf6969859530adf6969854d60adf6969854d10adf6969854530abfea19459d65abf69a985d950abf69a9859530abf69a9858930a7fe9d985d950a7fe9d985d560a7fe9d985d510a7f69e985d950a7f69e985d560a7f69e985d5109fee81985d9509fee81985d5609fe683985d9509fe683985d5609fe683985d5109fe68398595309fe68398589309fe6839854d609fe6839854d109fe68398545309fe683984c9609fe683984c9109fe68398485309fd687985d5109fd6879854d109fd687984c9109fbe89985d9509fbe89985d5609f7e8d985d9509f7e8d985d5609f7e8d985d5109f7e8d985c5509f7e8d98595309f7e8d98545309f768f98595309f768f98589309f768f98545309f768f98485309dfe95985d9509dfaa557619509df69f95619509df697985d9509bf69b985d5609bf69b9854d609bf69b984c96097f69797601768ffaa0985d5608ff6a6985d9508ff6a6985d5108ff6a698595308ff6a698589308ff6a69854d108ff6a6984c910fd44c55054d10fb24c96058d20f9658d5059530f964d56058d50f5c5c5505d510f3a5c9605d920f3a589705d920f1e5d5605d950f1e595705d950c7e261705d9508fd684985d9508fbe89985d9508fbe8995e01768fb68a985d5108fb68a98595308fb688985d9508f7e8d985d9508f7e8d985d5108f7e8d97e19508f768f98485708f768c985d9508ef690985d950) else (0xe7fe9d9061d65e7fe9d9061d51e7fe5d9561d60e7fe5d8560176e7f69e985d560dfee81985d950dfee81985d560dfbe89985d950dfbe89985d560dfbe499061d65dfbe499061576dfb6939261d65dfb6839261d65dfb6839261576dfb6539261d65df7e8d985d950df7e8d985d560df7e8d985d510df7e8d985c550df7e8d9854530ddfe95985d950ddfe559761950ddfe559760165d7fe5d9560176cffea5985d560bfee819761950bfee819761560bfee819561d60bfde859461d65bfbe89985d950bfbe89985d560bfbe899761950bfbe899761560bfbe899760165bfbe899561d60bfbe899560176bfbe899461d65bfbe899061d65bfbe899061576bf7e8d985d950bf7e8d985d560bf7e8d985d510bf7e8d9761950bf7e8d9761560bf7e8d9761510bf7e8d9760550bf7e8d9760165bf7e8d9760151bf7e8d9561d60bf7e8d9560176bf7e8d9061d65bf7e8d9061576bdfe959761950bdfe959760165bdfe959461d65bdfe959061d65bdf69f9561950bdf696985d560bbfea19459d65bbfe999461d65b7fe9d9560176b7fe9d9061576b7f69e985d560b7f6979760176affea19461d659ff6a6985d560fd5461354c550fbae89605d920fb6e8d6058d50fb65a53641530fb64e16058d50f9ee95605d950f9e655605d950f9e595905d950f975a13558d50f974e16558d50f5e655705d950f5e5d5905d950f5d461755c550f3ee9d605d950f3e5e1605d950f3e5a1705d950f1f5e1655d950f1f5a1755d950ef6e8d8641530ef5e8d8544d10ebbe89685d920eb7e8d6858d50eb7e0d8558d60eb76193858d50e9fe95685d950e7d9e51761510e77e8d785d950e3fe9d685d950e3f9e16761560e3f61d685d950dfae89905d920dfae499741920ddee95905d950ddee81955d950ddee559741950ddee550761950dde655905d950ddbe89955d950dd78e55360550dbd59f9161165d9fe556760165d7ee9d905d950d7e9e50761950d7e9e50760550d7d9e51761510d7d9e51760151d5f9e55761950d5f9e55760550d3fa61765d560d3f9e56761560d3f9e56760165d3f261765d560cfee81985d950cfd61f9161165cfbe89985d950cfbe89985d920cfbe8995e0176cfbe839261d65cfbe4b9061d65cfbe499061d65cfb6839261d65cf7e8d985d950cf7e8d985d510cf7e8d9859530cf7e8d9854d10cf7e4d9161d50cf769b9361d50cf76879361d50cf765b9361d50cdfe95985d950cdf696985d560c7fe9d985d950c7fe9d985d510c7f9e58761950c7f9e58761560c7f9e58761510c7f9e58760550c7f9e58760165c7f9e58760151c7f69e985d560bfae899741920bfa69f9241920bf6e8d9741510bf6e8d9641530bf6e8d9141530bf6e8d8741950bf6e8d8641530bf5e8d9045531bf5e8d8544d10bdee959741950bdee819755950bdee81)) else (if j<3 then (0x548851684e484bd84808459843283f583b88365831d82d5828d82508234820281ba817d8135811980f280c080837fe37f597eda7e457da57d1b7c867be67b467a9b79fb795078a5781b777b76e6763075857511749d7413739f7315727571eb716c70d7704d6fb86f0d6e8e6df96d7a6cfb6c666be76b526ab26a33699369096895682c67b8674466d0665165d2653d64be643f63c0636262b7622d61ae6124608f60055f705edb5e515db15d3d5cbe5c1e5b945b0a5a805a2d59da5987591358aa584157cd575956e55671561e55aa552b548b542253ae532452a5523c51d3515f50eb50774fed4f6e4ee44e394d834cee4c6f4bfb4b5b4ae74a6849e9496a48d5484b47d7476346b84623458e45044490441c43b34329427e422041ac410c40823fe23f423eb83e023d6d3cb73c013b613ac13a3739a2393938db387237fe375e36d436343594352b34b73417337732cc322c31ad310d30622fe32f592ea32e242d792cce2c4f2baf2b042aa62a3d29df2976291828ba283b27c7275326f5268c262e25d025672509248a242123c3236522f12293222a21ab214d20e4207b201d1fb41f561ef81e9a1e3c1dde1d801d221cb91c451be71b891b2b1ab71a22198d18f8185817b8170d16af164615e8157f152114b8144f13db136712fe12a0124211d9115a10c510250f850ee50e450da50d050c4f0b990ae30a2d097708b608000755069f05ff058004f6047703ed036302ef027001f1017200f3007f0000ff9661214c910ff94a1914c910ff56613154d10fdee558741950fdee550761950fdeaa55741950fde6a55741950fdbe899755950fdbe899655d50fdbe89955d950fbe661605d950fbe5a1905d950fbbe899559d60f9fe95685d950f9fe556760165f7ee9d905d950f7e661705d950f7e5e1905d950f7d661715d510f7be89955d970f5f661755d950f5f5e1955d950f3fe9d9059d65f3fa61765d560f3f9e19559d60f3f661765d560efee819761950efee819661d50efee819561d60efbe89985d950efbe89985d560efbe899859570efbe899761950efbe899661d50efbe899561d60efbe899061d65efbe898761165efbe898760165efbe898560176efbe499061d65efb6839261d65ef7e8d985d950ef7e8d985d560ef7e8d985d510ef7e8d9859570ef7e8d9854d10ef7e8d9854570ef7e8d9761950ef7e8d9761510ef7e8d9661d50ef7e8d9561d60ef7e8d9561d10ef7e8d9560d10ef7e8d9161d50ef7e8d9161530ef7e8d9061d65ef7e8d9061d51ef7e8d9061531edfe95985d560edfe959859570edfe959761950edfe959661d50edfe959061d65edfe559761950edfe558761950edfe558760165edf696985d560e7fe9d985d950e7fe9d985d560e7fe9d985d510e7fe9d9661d50e7fe9d9561d60e7fe9d9561d10e7fe9d9161d5) else (0xe86e0be11c1f82f03c00e07728945e8ae13e2343e86e0be11c1f82e03c00e8730d24928bd15a27c4707e0dc17c2383f05a07801ec2fc5688d0fa1b82b03e00430bf15a2743e86e0ac0f40f002585e89d11a1f43705607c008617e2b44e88d0fc1581e82e004b0bd13a1f43705607a078010c2fc5689d0fc1581e82d03c009d17a2b44e8860ec1b82f84e004a2eb1762b44e88a0f41b82f84e00502e716e2b44e88a0f41b82f84e00568bd15a274430760dc17c27002745e8a612c2343e86e0bc008d16c2584687d0dc1741f00209768b612c2343f05d07a0b80120ba85d0ae13c21c3b86d0be0fc0e802c9768bd15c2784687d0dc17c2783f05e07801a1142168bd15a2744707e0dc17c2783f05e07801c0ec1ce8bd15c27c4687d0dc17c2783f05c07801c0f81970bf15a2744687d0dc17c2703f05e07801c0c417f0bf15a2744687f0dc17c2703d05e07801c0ac1568bf15c27c4687d0dc17c2683f05c07801c0a013e8bf15c27c4687f0dc17c2683d05c07801c26e0c91441aa2fc5309f1121e43505f08a0fc1301a00802f42e23c8628bf1522644307f0d417c2283605e06802027e0c91641ec2fc528951121e43505f08c0fc1781a00803043646447a8bf152264430760d417c2283f05e06802028a0c914424a2d45309f1121e43505f09e0fc1301a00802f1460851010c516a2a44c8860fe1a82f84f06c0bc0d004451a1d82243245c8a512a2183f86a0be13c1b02f0340101468888ca8b5152264430760d417c2783f05e06801e28d0f91982322e45289510c1d83505f09e0fc1781a00811982322e45689d11c1f83505f09e0fc1781a00768bd14a2744707e0dc17c2783f05c00bd17a2b44e8860fc1b82f84f06e0bc0f003385f0ae13c22c3685f09e0dc1781d005e8bd15c27c4287d0dc17c2783705c078019c2fc5689d10a1f43705f09c0dc1781e00668bd15a2744706e0be13c1f81e00568ad13a2383f06e0be11c1f82f03c00bd15c27c4687d0dc17c2383f05c07801762b44e88e0fc1b82f84707e0bc0f002f85689f11a1fc3705f08e0f41681e005e8ad13a2383f06e0be13c1781e00568bd15a2744707e0cc17c1f82f03c00ba0bba094a041a0049fbc9fab9f589f109ec89e8b9e389e069dc99d819d399cf19c939c569bf89bbb9b689b369af99ae89ab69a639a1b99de999699649948991698e498b29880984e980697d497a2975a96f196bf96a39666963495ec95ba9588954b951994e794aa946d943093f393c19379933c92ff92b7926f923291f591a2914f9112910190b9907c90298fec8fa48f5c8f148ed78e8f8e3c8dff8dee8db18d698d428d108cde8cac8c648c068b9d8b818b5a8b288af68ac48a928a558a0d89ba8967892a88ed88b08873883687e387d287ab8784875d8736870f86c7867f863785e485d38596856f8))) else (if j<6 then (if j<5 then (0x5d06a0b80f002785f8ad12a1f82f84e06a0b40f00281dd19517a2b44e88e0fc1b82f84707e0bc0f003945e8ae13c2343e86e0be11c1f82f03c00c86945145e8ae13e2343e86e0be11c1f82e03c00e07744585f0ad13a2343e86e0be11c1f82f03c00e517e2b84f08d0fa1b82a83e00489b517e2b84e87d0dc1541f01e00503ba22c2f85689f11a1f43705f08e0fc1681e00703bc3f866c5689d11c1f83705f08e0fc1781e00703bc358670a58ae13e2343e86e0be11c1f82e03c00fc4586708e8ab1362383f06e0be11c1f82f03c00e05486d0b30bf1562343e86e0ac0f80160ef11e11d15c2784587b0dc17c2383f05e07801c0ef0a612c23a2b84f88b0f61b82f84707e0b80f003c1821641ec2fc5688b0f61b82b03e00582642c83545f8ae1361ec3705507c0780190e61a622c3384745589f11c1f83705f08e0fc1581e00802a43685985f8ab13a1f43705b03c00b07788f1161fd15c2784707e0d617c2383f05e06c01e0ef1161ac25a2b84f88e0fc1ac2f84707e0b80d803c15a1b41ac2fc5709d0fa1ac2f01b00583bc3f06547d8ad13a2383f06e0be13c1781e00703bc350670a28db15a27c4707e0dc17c2782d03c00f517c2784687d0dc1541f00204da8be13a1f43705507c078012a2f84f08d0fc1541e82e00428be13e2343f05507a0b80f002745e8ae13c2143a86e0bc008e17c2b44e8850ea1b82f00201f21f43362ec5689d10c1d83705e00583b44486745e8ab10c1d83705e00504544487f45e8ae13c2183d85b00568bd15c278428750dc17801028b45e8ae12a1d43705e03c009e17a274428750dc1781f002345f09e10a1d43705d07c008137a2f84a8750dc1741f01e004f0bd12a1d43705e07a0780102db45e8ac1382383f06b0b613c1f812f45a89511c1f83705f07e078013c2d44a88d0fa1b82f03e00470b512a2343f05e07a0b8010a2d45689d11c1f83705f07e078014a2d45709e11a1f43705e0040a2516a2b84e87d0dc1780f00241da8b515a2744707e0dc17c1f81e005a8b515c2784687d0dc17801028945a8ae13a1f43705e03c009d17a2b44e88e0fc1982f846004e8bd15c2784687d0cc158011a2f45689d11c1f83305f08c009d17a2b84f08d0fa1982b002345e8ae13a1f43305e02c008e17a2744687d0cc1781b002385e89d11a1d82f03d04c008d17c2784687d0cc1741b002345f09d0fa1982e83e02c008e17a2743e8660bc0f40b00209768be13c2343b05d07a09801245345f09d0fe1982e83d05c058015c2f44e8760bc0f41681600468bd14c2743e86e0ac078011a2d84e87d0dc1741b01e004114d16c2743f86e0ba0f41301e0054a3d17a2b44e8860fc1b82f84f06e0bc0f00365168bd15c2784287d0dc17c2783705e07801b28d45e8ad13a2383f06e0be11c1f82f03c00d07728945e8ae13c2343) else (0x42112322262f84687d0dc1780120d089111317c2743e86e0bc0780140ec91111317a2783f06e0ba07801411491922317c2784707e0da1740140e491112317c2783f06d0bc0740144b945f08d0fa1b82f001d0658bb15a2744307f0d81581600281740c716e2b44e88a0fe1b02d02c00583b9450670a11382362b84e87d0d817c2701c00703042cc2ec4687d0d81581e00250b41461762743e86c0ac0ec0e00281dd22833046c5689d11c1f83605f09800c05c86f0c81661762343e86c0ac0f001683585e09d0fa1ac2b03c03600941aa2f04d87b0dc1541e01e004a19b1762b44e8860ec1b02f84c005219b1762b44e88c0f81982f846005219d17a2ac4d88c0f81982f84600522e245066c5d8ad13a2283d06c0be1300180ba0cb8b715a2744507a0d817c26002d1712283362ec5689d1141e83605f09800c08b28e1141fc3362ec5689d1081f03705f08e0b801e1161dca384507f0ce8bd15626c4207c0dc17c2382e00803b84587e0cd11b15a2744607c0dc17c2700360fa1b517626c4607c0dc17c2283e005c1fd17a2b04e08b0f61982f83600504584728a0fe8bd1582704187b0dc17c1f81e00720f517e2b04e08b0f61b82a83e00502e81f22fc5609c10e1dc3705907c00b43f04345e8ac1382183b06b0b613c1961090fe8bd158270430760d617c1d802c2102e233a2f45489910c1d83705f09e0f801a0f8170a3516a2b44e88e0fc1a82f81a00642242382f05688b0f61982f816005212c1782984f88d0fa1ac2d84602504584708a4fe11c1782b44e8830f61b82f83f03c00f07708a4ce1282382b84f88d0fa1ac2f01b00682344587d45a8ac1382383f06b0be0fc0d80341742391722b04e0870ee1b82f83f03c00c07c866c5d8ad13a2383f0660ac00a07686508e8bd1562383f0660ac00a08484745e8ae1161ec3305600483943484b45e8a613e2383f06b0b61180980ce0fe1bc1ea3745f8ae11c1f83585b09a0fc17803f85a89d0fa1b82f03503c008e17e2944e87e0be1381e82503c00a87746745e8ad13a2183f06e0be13c1b82f03c00ed17a2b84f0850fa1b82f84f06e0bc0f00321dd11e17c2b44e8850fa1b82f84f06e0bc0f003b0fe19b1762b44e8860fc1b82f84f06e0bc0f003817a1d41962ec5689d10c1fc3705605c00c87788b0ce11d17a2ac4d8860fc1b82f84f06e0bc0f004311e11d17a2b84f08b0dc17c2783705e07801b0ef11e22c3fa2f45709e10c1f83585f09e0dc1781b00804586707f0e61051d62ec5709e11c1b42e84f07e07c0201160fe1951962ec5709e11c1b42f84f07e07401c11611e11519c2f85709e1161b42f84f07e07401da2f45709f10a1f43705f09e0dc1701e00602ce17e2b44e8850fa1b82f84e06e0bc0f003785e89d10a1fc3705e06a0b8013a2f84f0850fc1741a82e00468be13e2143f)) else (if j<7 then (0x1e0b851a8b51522644707e0d417c1f81a00603b1468888c811516a2a44c88e0fc1a82f83a0070a343e46608c8b914a2544707e0d417c0d00341d8a304507c8ca11516a2a44c88a0f41b82f84f07c01007c28e1101f23322e4528951141e83705f09e07801e0c01701621ec2ec4687d0d817001506a0a28bc1361ec370550780780140bc1701d219a2f45489910c1f82f83e00603083ea2fc5489e0fc1b82a83e00502e83e26d07a8bf15826c3d86e0aa0f80180c10fc1b23305a45f8a512a2383f06e0b20f801c0f81701f233a2f45489910c1f82f83e00641a82862cc5509f11a1f43705a03c00b07708a8cc11915a2744707e0dc15c1f81e00683e83ea2d45489911c1f83705f07e0780180b8918a283e62cc5509d0fa1b82f83f03c00d07688a0f919422a2d45489911c1f83705f07e07801e0be08e8bd15a2744307f0d415815002c17120822832c5d8ad13a2183f86c0ac0b001a10a08e8bd15a274430760d417c25002c22c2283fa2f45689d1141d82f84600582e24486608d8bb15a274430760d817c2600340cd11b1762b44e8860ec1a82f84a0058a344487e08e8bd15a274430760d417c25003422ca384507f45e8ad13a2083d06e0be11c1700388dc1a317a2683d06e0be10c1e81e00583364687f0e210716e2984707e0da1742783b02702e24407ec5d8aa1342183b06d0be0f4018108170a3022a2f44707e0d41680140f88898b315a2383f06a0b4009828444c598ad13c1f83505d03400a22462cc5509f11a1f43705a03c00a22462cc5509f11c1f83685a03a00a24507cc598ad13a2283d06e0be13801648a0d18b315a2683d06e0be1340f002c9742314522e45509a11a1f43705f07e07801a48cc598aa1342343e86e0be0fc0f002c9198b31542684707e0da17c1f81d00592e84628a45509a11a1f43705f07c00b077a2f45688e0fc1982b002019b2364487cc938b715c2383f06d0ba13c1f82f007c3bd17a2b44e88e0dc17c2783705e0780180bc12021d17a2b44e8860fe1b82f002e11f0be15c2784586d0be13c1b82f03a00c08ba2f45709e1141f83385f09e0ec17817006845d17a2b84f08e0d617c2783705e06c0181161d98cd17a2b84f08e0d617c2783f03600d08ba2f45709e1141f83385f09e0ec1781700683bd15a2744707e0dc17c2383f05e0780180ee1cc34d15c27c4687d0dc17c2383f05c07801c0c81802a617e2b44687d0dc1780140ac15026517e2b84e87d0dc1780f002c1dc3986863745589f11c1f83705f09e0ac0f00381de8a712e2383f06e0be12c1f82f03c00c077a29c4f88e0fc1b82f84b07e09c0f00301d98fd14e25c4707e0dc17c2782f03c00c077a2f4568860fc17800e4bb45e8ae10a1f82f001c1da8bd11c1f83705e00383b0720d145f09d0fa1b82f01e00503b244444c5e88e0fc1b82f002) else (if j<8 then (0xde8bb0ce084877a2dc15801022c33b15c27423821822d8a705a00408b619c16801022c3b319a2dc15801822a3bc4587f45d07e0d609c0120ee8cf0770626877061434945451c1f01141dd11d0ee0c40560a81309be03c0060770d288b83101dd8ae0ee0c40770e61a58a706283bb11c1dc1880eec3d86706203b8730d2c3383141582a04d61b800a0ee1cc3470760450560a813581e00283be0ee0ec0080ee1cc34c44e0ec00c0ac15026437600508a0ef45a87e00284507c0ef85a87e00303e07762ec5307e00303bd1762183f00142283bd16c1ec00a0ed0fa19b1762983f001c1da1f03362ec5688e00381f43362983e801780021142103b517c1f800c1141da8bd0fc0050760e41a0a2517c07800e0ed45d88e0fc0050840ed45d87b0dc0060760e41a28bb0dc0060760e41a28bb03c00608a0ed45f07b00283b0720d11128bb00303b44684545d87b0dc007046846c3d86d002f00041f03bd17c1d800a1081f03bd17a1d800d28f45b820e1dca2d16e084877244c668b121dc99319c2c4c45c2683f06709608647788948e8ba0fc1ac1380211de22c3ea6785c87d0d609c01263b848528f83b830c1dca2d0ee0c40770e651383121cc34924e0c40560a813700101f03bd16c1f800a0ed0cd8bb14c1f800c1141da1fb1762983e801c2283b446c2ec3d86d003845077a2f43f00141f219b15a21800a0f90cd8ad0cc005084847455866002e23c4587f457071651d19c23a2b44706e003ca2070fe19d101e1fc33a183c3f867400788f08e8a0f11e11d001e23c4587f455847043623c4587f45382b003623c4587f43382b0034a3a3384745688e0dc0079440ca2a2984b80f00170fe19d101e1fc33a183c358670a686130d619c29a044c3f867400786b0ce14e0da005c47847450788f08e800f11e22c3fa2b838b88f1161fd0fa18507c87d0cd8ad10c1b800e0f90fa19b14c1b400c1151121fd14c1ec20c1151121fd14c1ec00c0fa0fb8ad114185145c00243fa2b835841022a2343fa2b83d84182122342361b400a11511a22d0fa1ac00c28b800410a08b860c22e8ae0f610408a0ec5168bd0e2c1b0344650a08d916a2683d06e0be1241a81e00702e219a2f45489910c1fc3505f06c0a80180b847a8bf1522644707e0d41541d002c1809f43305887d0b31262343e86c0b40f001a0c10d91902c23d45f8a91322383f06a0aa0e801c0b88ce8bd152264430760d417c2783a0060a344407c8ce8bd152264430760d417c1d003451a1f23304745e8a512a2183b06a0be13c1d00381801f83646447c8b512a2283d06e0be1241f003a0f81b23285847a8bf1522644507a0dc17c2283e0078a304487c8cc1191722b44e8860ec1a82f81a0070421468888c811516a2b44e8860ec1a82f84f03400f8440688ca1412522e45289f1141e83705f08a0780) else (0x500944ba162282815d07c0030560984da19229036808e0ec9158bb15a20507c87c0cd8a60d4006244083e0768b851922b1741c708b28e1141f705c00608b28e1141f705c00694708a0fd06e00284207c28d11119d17c1c70840fb457061022ca283ee0b800a0f81701f233a2b800c0f80fa19b14c1b400c108170a3023c1a800c1081d8a343e46608c8be0e4119022a2f44706141c8341448648a412917404808b08a4fb82e0028450768b85191991741c7044a2f447001021023123c1ac00a288114561ec3700102284225c2890cc8bd0e383e07762ec5707600303bd1762383b00142103bd1761ec33001a1dd19d16e084d16e08287744785b82121dd8bb14e084877a2ec4382121)))))
def genIndex9 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xf00f00f3c700eb129380769b88a40af004ba40e19fa94f00483f2ff00f00f00f0038ff00f00326f00f0009784ffc5f00f00c6c345f57f00c01f00d33749f00f00f00f00d21a7df00fb2b72524f0036dbb8e0df00f00e29f00fb4d58ca246ba76331447f00413f00703f00c66f007c6387f00f4bf00f007bc315f00606f32b91c4ef00f00298e80b3db2720ce2016791ce8b8b51bd609f3e9aaf64b5499c0a9d95522d36c19f006c1f00f005bb990f00f7af00f00839f00f00f00f00f0011ef00f00f0017cf00dacf007b7f3af005682812ab61042af00f00f00c14265aa1777762b25056f12975552f04e7373794d97bf00f00f0002cf00f00f00808334f00742f0ff0074ac1da5f1ad62b9a378549ed7e118a635995b9a11f00f9d3be38c274a5d6c2341b16f00ac085545333f396abff00a1f05af7925bf00f00f00f00f00f00f00a6ef00f0054073b5b6f71f0018e30517ff822afbc4fa4f86343150d0278d4a6f00f00f00f0082df00b38d7882ef00f00f00d17f00f00f00f00d51523d5cf00f00f00f0014c560f00f48baec356b081af6f26a859f00b0b3a7b44b9a8a5146c618698c3a897a0f00f00488784c92f00728670c30f00f00d5e1b3f0061bf006a8f000d52860c43458c02003871402401800020060030001010400450863c0105042082101042042)
def genData10 (j : Nat) : Nat := if 14 ≤ j then 0 else (if j<7 then (if j<3 then (if j<1 then (0xf1c264b06f78e1324437ba70b1a41bdd36e1530dee9b704986f74d9854c36ff2ac32a1aff8558d60d7eb42eca86bf5a1764835fad0b1aa1afd67e1560d7eb3f08b2ebf59f825835facfc02cb9ff9761d60cfebc2eca867f5e176482ff72e832a17fb9741920bfdc9a0ca85fe64176542ff320bb2417f79744910bfbc9a24885fde4584596fef22baa217f79154d10bfbc822a98dfd64572442feb22992217ef9749920bf7cba42905fbe5923482fdf26932417ef9348520bf7c930eb2dfbe49855dafdf24c02c57ef9148d20bf7c824690dfb64976482fdb24b8a417ed9258d20bf6c9262905f7e4d87542fbf26c326177f9755950bbfcb2aea85dfe5953542eff2ac32a177f9560165bbfc9aaca85df65576542efb2ab1aa15ff9760176affca2eab8cffe61765427ff30baac13ff985d5109ffcc2cab84ffe61654c27ff30b12613ff9854d609ffcc2a6884ffe61515c27ff30a8a613ff984c9609ffcc264884ffe61215c27ff3090a613ff97619509ffcbb0c904ffe5d854427ff2ec12213ff9661d509ffcb30a984ffe59834827ff2ac3ac13ff9561d109ffcab0c984ffe55834427ff28c3aa33ff9461d219ffc9b0ca84ffe4d864827ff26c2a213ff93609109ffc930eb04ffe49874427ff24c32613ff9260d109ffc8b0ea84ffe45854c27ff22c1a413ff9061d659ffc830ea8cffe41874867ff20c2a633ff9060d219ff4c2eca84ffa61755827fd30baa213fe985c9609ff4c2e4884ffa61715427fd30b2a613fe9858d509ff4c2c4984ffa61535827fd30a9a213fe98545309ff4c264b04ffa61324427fd3098aa13fe98485309fecc2eca84ff661764827fb30baa213fd985c9109fecc2ca984ff661634827fb30a9a213fd984c9109fecbf0ca84ff65f855827fb2fc2a213fd97e11659fecbf08a8cff65f844867fb2fc12c13fd97e09109fecbf02a84ff65f805967fb2fc02a33fd97e01219fecb70ea84ff65b854c27fb2dc1aa13fd96e09309fecaf0eb04ff657874427fb2bc32613fd95e0d609fecaf06884ff657814c27fb2bc02ed3fd94e1d659feca70ea8cff653874867fb29c1acb3fd94e0d519feca70690cff64f865427fb27c2ac13fd93e15109fec9f08b2cff64f8458a7fb27c22a33fd93e11219fec9f04b04ff64f824427fb27c0aa13fd93e01659fec9f00b14ff64f805467fb27c02433fd92e1d609fec970e884ff64b864c27fb25c1ac13fd92e0d109fec9702984ff647875427fb23c2a613fd91e0d509fec8f04984ff643875967fb21c3ac53fd90e1d519fec870e90cff643855da7fb21c1acb3fd90e0d629fec8706a8cff643834867fb21c12ed3fc985d9509fe4c2eab04ff261754427f930b2a613fc98589309fe4c2a6b04ff261534427f930a8a613fc984c9609fe4c264884ff261214c27df24c3acb3df9361d50) else (if j<2 then (0xc2eab06ff661754437fb30b2ae1bfd9859530dfecc2c4986ff661535837fb30a9a21bfd9854570dfecc2a2986ff661325837fb3099221bfd9848570dfecc242986ff65f855837fb2fc12c1bfd9761950dfecbb0c906ff65d854437fb2ec1221bfd9661d50dfecb30a986ff659834837fb2bc3ac1bfd95e0d60dfecab0eb06ff655874437fb2ac3261bfd9560d10dfeca30ea8eff651874877fb26c32a1bfd9361920dfec9b0a886ff64d824437fb24c3ac1bfd9261d10dfec930c986ff649834437fb22c3aa1bfd9161530dfec8b06906ff641875977fb20c3aa3bfd9061d21dfec830a98eff641834877fb0fc2ac1bfd87e0960dfec3b0ca86ff61d855837fb0ec2a21bfd8761165dfec3b08a8eff61d844877fb0ec12c1bfd8760910dfec3b02a86ff61d805977fb0ec02a3bfd8760121dfec330a986ff619835437fb0cc1261bfd85e0d60dfec2b06b06ff615834437fb0ac0a61bfd8560176dfec2306b2eff611835477fb08c1a43bfd8360960dfec1b04886ff60d815437fb06c02cbbfd8360162dfec1b00a8eff60d804877fb04c0a617ff985d950bffcc2eab05ffe6175442fff30b2a617ff9858930bffcc2a6b05ffe6153442fff30a8a617ff984c960bffcc264885ffe61214c2fff2ec32a17ff9761560bffcbb0a885ffe5d81542fff2ec02cb7ff9760151bffcab0eb05ffe55805dafff28c3acb7ff9361950bffc9b0ab05ffe4d85442fff26c0aa17ff9360165bffc9b00a8dffe4987582fff20c3acb7ff9061576bff4c2eab05ff66176542ffb30baac17fd985d510bfecc2e4b05ff66172442ffb30b8aa17fd9859530bfecc2c6a85ff661624c2ffb30a9ac17fd9854d10bfecc2a2985ff66132582ffb30992217fd984c550bfecc242985ff65f85582ffb2fc12c17fd95e1d60bfecaf06b05ff26175583fe22e82a21ff10544d10ff5c920c907fa49d06483fd20e93241fe90748520ff483246907f948532443fca24b8a41fd93641530fea98aa6887f34c963483ef72a832a1f795741950fbca82ea887de541654c3ef2a0a9a21f790755950fbc832a6a87d74d563543eba6a98aa1ef9605d950f7cb02ec907be58163543df2c0b1a41eed625d920f6f1c2c6b07b758d654c3dba6ca9ac1edd364c960f3eb2aeca879f59563543bf2e0bb2a1df9705d920efab8aea8877b5c976483afaeabb2a1d7d755c550e7f3c2ceb073f5d9755839faecb92c1cfd6759570e7eb3ac4b86fee1d054437f70c82a61bf98741510dfcc320a986fe417834437f20bc0a61bf90560d10dfbc3a24886fde15134437eb0e89221bf58544d10dfa8bf0a886fd45f845477ea2fc2243bf517e0910dfa8bf00a8efd45f804877ea2ec2a21bf51760910df7c930eb2efbe49864837dc50992c1bed8348520df694264886fb48f804877bf26c3aa1bdf9361930de) else (0x2e7f17160b7505b162d42167c8b2c058ce2c1415e08adb8564a2adc15420a8b053a8297c14970a380512e284e140289edc4ed227201369099fc4c6225e812d2095804a3824d8124a09140481823c811c208d0045f822b8113a088c043e221ad10b7084a841cc20a2102f0807c3fb61f970fa987c3c3d961e8c0f24078243b8a1d860ea1073f839741c760e1906fb8375e1b6b0d9386b8c353e1a5b0d0e06760332819500c8606320310818400bfe05ee02ee817300b7605aa02cc816200ae9056102a6214e30a480510827de13a609b384c8c25be129b092b8484c239e118b08a38440c217e107b081b83fcc1f5e0f70079603ba01d480e60070e037601b280d5006860332019080c4005fe02ee016e80b30057602aa014c80a2004ee0266012a809100466022201088080003de01de00e6806f00356019a00c4805e002ce015600a2804d0024601120080803c001be00ce005e802b5013b008dc03f001b900bd004ec01f800bd003f000fc0000fff4c2eab07ff66176543ffb30baac1ffd985d510ffecc2c4987ff66153443ffb30a8a61ffd984c960ffecc264887ff661214c3ffb2ec32a1ffd9761560ffecbb0a887ff65d81543ffb2ec02cbffd9760151ffecab0eb07ff655805dbffb28c3acbffd9361510ffec9b02a87ff64d80547ffb20c3acbffd9061576ffec3b0ab07fee5d06543ff726832a1ff99741950ffccba0c907fe65d05443ff32c82a61ff99341950ffcc9a0c907fe64d05443ff32282a61ff9905d950ffcc3a0ca87fe61d05443ff30c82a61ff90761950ffc83b02a87fe41983543ff20ac1a21ff90560530ffacba24887fd651154c7feb2689221ff5914c910ffac822a98ffd61d12443feb0a89a21ff58344910ffa8c2e2a87fd46131543fea2ec2a21ff51761151ffa8bb0890ffd45d82443fea2ec02a3ff51760121ffa89b04887fbe4987597fdf24c2aedfed9748520ff6cb246907fb64d26483fdb2690a41fed9148d20ff6c824690ffb4a132443fda5090a61fed2360121fee9c2c6a87f74d9854c3fba6cc1261f7f9561950fbfcab00b2fdf65d56543efb2cabaa1f7d9654d50fbecaaeca87df64d56543efb22abaa1f7d9154d50fbec3aaca87df61953543efaaec32a1f7d5760550fbeab306a87df54d81543dfb2ab3ac1efd9459d65f7ec82ceb2fbf61563583dfad0bb2a1efd6858d50f7eb3f0ab07bf59f82583dfacec2ac1efd6761165f7eb3b04b07bf59d80597dfac6c12c1dff9760176efecaaecb877f651755c7bfb20baae3dfd785d950dffcbb0ca86ffe5d854437ff2ac3ac1bff9361950dffc9b0a886ffe49875837ff20c3acbbff8761560dff4c2eca86ffa61755837fd30baa21bfe9859530dff4c2c4986ffa61535837fd30a9a21bfe9854530dff4c264b06ffa61324437fd3090a61bfd985d950dfec))) else (if j<5 then (if j<4 then (0x307e1985e1283c0b81600d06a8be2b09e2307c1985e1283e0b01600d0568be2b09e2307e1985e1283c0b01600d08f0bc2b09c2287e1985e1383a0b81600d4668ba2a89a2307c1b05e1383e0b81c00da2e8ac2708a1e86c1784e0f82e0700328ba2b09e2287a1b05e1383e0b01c00cc2f8aa2688a1e86c1784c0f82e0700330be2a89a2287e1b05e1303a0b81c00ca2f8ac2708a1e86c1784a0f82e0700328be2b09e2287a1b05e1283e0b01c00cc2f8aa2788a1e86c1784c0f82a0700328be2b09c2287e1b05e1283a0b81c00ca2f8ac2788a1f86c1784a0e82c0700330be2a89e2287e1b05e1303a0a81c00ca2e8ac270841f06e1784e0d82e0780303ba2b89e2307c1b05e1183e0b81c00ca0384ffa27f253f329f784fa6a7cb13dee9ec24f4ba799d3c649df84edf276253a949d154e70272c138f69c464e0626f4937309b5e4d8aa6b3134e89a174cdfa659d321e98b74c2fa601d2f6897614b84a5ad92cc6960b4ad9a556d2a0694ab4a29a4fed2746934b4979a4a6d248691eb48c9a44ed21c6908b4819a3f6d1f068f2b476ea3a3d1c6e8ddf46c3a34bd19ae8c7f4613a2f3d16ee8b1f4563a29bd143889ce44bb22479118c88694408a1ee50ec287094356219510bf885a442a6213e5094c845341fb20e79068c82f841552094903f481a240a7a03dd0148804c3ffa1fe70fe887ef63f519f954fc047daf3eae1f424f96c7c6d3e149ef80f72e7b4e3d829eaf0f4e67a2a3cf09e660f28a78f73c4f9e130efe8779c3ba21dbb0ed28763c3af21d630ea6874d73a499d13ce7f8739f399e9cb6ce510722638e21c600e27870e938461c0bcdfa46f7037871bac4dca86df236c81b4ccd9a26c7436091aed4d6b06af6354f1a904d3be698234901a334d0f4681d33dd99d64cdee6695331999744cade650d325819138c7d8638f319698b2cc4f0621630da18548c1ea6093301897f3cbeda5f0b2f549791cbbca5d832e90972fcb8ec5c322df496e80b6ae5b0e2d62969f0b45259e02ccb96524b20058b22c2f96044af86577a2b9615b78ad16563d2af795670aa9c55002a5915190a82253c829ba94c88a58a526d2908146e0a2b651032853141389fe24f99279e13b7c9d0e4e2f26f3136749aa84d0b2661131d0984c4bd825c292cdc95d24a962524127e89358495e24881230890f2482623e991e008e6446df23489190c8bf445a722ac9141889664465220910efc86ce43142163109e0844a41d720c2104d881d0409520260ffd07f4c3f531f850fb047cdc3e201eeb8f6387a763ced1e520f14477fc3bb51db60ec8c75b43a911d240e7d47344394f1c7b8e2cc70c0380d1be20ddd86e3c36da1b4b0d90c6bf435b11aac8d4046966346a1a0e0cf246700333719770ca9464a431ff18d60c58c622a30cc18418c0c05fce2f9e17a80bc305d9) else (0x5a2f8ac2788a1f86c1784a0e82c0700403b0658b62a89a2307c1b05e1383e0b81c00e62d8ac2708a1e86c1784e0f82e0700301462d8ac2788a1e86c1784e0f82c0700341f62d8ac2708c1f06a1684e0f82e0780341a62d8ac2788c1f06a1684e0f82c0780341562d8ac2788c1f86a1684e0f02c0780342e62d8ac2708a1f86c1784e0e82e0700341462d8ac2788a1f86c1784e0e82c0700341962d8aa2788c1f06c1784e0f82a0700341f62d8ac2708c1f06a1784e0f82e0680341a62d8ac2788c1f06a1784e0f82c0680341562d8ac2788c1f86a1784e0f02c06803419a2e8a62588c1f06c1784e0f82e07003416c2f8a62588a1e86c1784c0f82e07003419a2f8a62588c1f06c1784a0f82e07003416c2f8a62588a1f86c1784c0e82e0700368ba2b09c218761b05e1383e0b81c00c0528ba2b09e218761b05e1383e0b01c00d05b0be2a89a218761b05e1303e0b81c00d0ba8be2b09c218761b05e1283e0b81c00d0528be2b09e218761b05e1283e0b01c00d05b0be2a89e218761b05e1303e0a81c00d08f0bc2b09c218761a85e1383e0b81a00d07e8ba2b09c2307c198561383e0b81e00d06a8ba2b09e2307c198561383e0b01e00d0568ba2b09e2307e198561383c0b01e00d07e8be2b09c2307c198561283e0b81e00d06a8be2b09e2307c198561283e0b01e00d0568be2b09e2307e198561283c0b01e00d0658be2a89a2307c1b05e1183e0b81c00d0b98be2b09c2287a1b05e1183e0b81c00d0518be2b09e2287a1b05e1183e0b01c00d07d8be2b09c2307c1a85a1183e0b81e00d0758be2b09c2307e1a85a1183c0b81e00d0698be2b09e2307c1a85a1183e0b01e00d0558be2b09e2307e1a85a1183c0b01e00d0b98be2b09c2287e1b05e1183a0b81c00d0518be2b09e2287e1b05e1183a0b01c00d0658be2a89e2307c1b05e1183e0a81c00d07d8be2b09c2307c1a85e1183e0b81a00d0758be2b09c2307e1a85e1183c0b81a00d0698be2b09e2307c1a85e1183e0b01a00d0558be2b09e2307e1a85e1183c0b01a00d0ba8ba2b09c2187e1b05e138360b81c00d0528ba2b09e2187e1b05e138360b01c00d05b0be2a89a2187e1b05e130360b81c00d0ba8be2b09c2187e1b05e128360b81c00d0528be2b09e2187e1b05e128360b01c00d05b0be2a89e2187e1b05e130360a81c00d0668ba2989e2307c1b05e1383e0981c00d05b0be2989e2287a1b05e1303e0981c00d0668be2989e2307c1b05e1283e0981c00d05b0be2989e2287e1b05e1303a0981c00d07e8ba2b09c2307c1985e1383e0b81600d0768ba2b09c2307e1985e1383c0b81600d06a8ba2b09e2307c1985e1383e0b01600d0568ba2b09e2307e1985e1383c0b01600d08f0bc2b09c2287a1985e1383e0b81600d07e8be2b09c2307c1985e1283e0b81600d0768be2b09c2)) else (if j<6 then (0x1b05e1283e0b81c00d26e8be2b09e2287a1b05e1283e0b01c00d26b0bc2a89e2287a1b05e1383e0a81c00d26b0be2a89e2287a1b05e1303e0a81c00d25e8be2b09c2287e1b05e1283a0b81c00d25e8be2b09e2287e1b05e1283a0b01c00d2570bc2a89e2287e1b05e1383a0a81c00d2570be2a89e2287e1b05e1303a0a81c00d62d8aa2688c1f06c1784e0f82e0700302f62d8aa2688c1f86c1784e0f02e0700358b62b09e2287a1b05e1383e0b01c00c0958b62b09e2287e1b05e1383a0b01c00d0ee8ba298962307c1b05e1383e0b81c00d0ab0be298962287a1b05e1303e0b81c00d09e8be298962307e1b05e1283c0b81c00da2e8ac270861d86c1784e0f82e07003034a2e8ac278861d86c1784e0f82c07003430c2f8aa268861d86c1784c0f82e07003426a2f8ac278861d86c1784a0f82c07003439a2e8ac2788c1f0661584e0f82c07803435a2e8ac2788c1f8661584e0f02c0780358be2a89a2307c1b05e1183e0b81c00c0bd8be2a89a2307e1b05e1183c0b81c00d62f8ac2788a1e86c178460f82c0700302562f8ac2788a1f86c178460e82c0700368ba2b09c2187e1b05e138360b81c00c0d28ba2b09e2187e1b05e138360b01c00d0c30be2a89a2187e1b05e130360b81c00d09a8be2b09e2187e1b05e128360b01c00d0ee8ba2989e2307c1b05e1383e0981c00d0ab0be2989e2287a1b05e1303e0981c00d09e8be2989e2307e1b05e1283c0981c00da2e8ac2708c1f0661784e0f82e05803039a2e8ac2788c1f0661784e0f82c05803435a2e8ac2788c1f8661784e0f02c0580342bc2f8ac2788a1e8661784c0f82c05803428a2f8ac2788c1f8661784a0f02c05803519a2e8aa2688c1f06c1784e0f82e0700368ba2b09c2287a1b05e1383e0b81c00c4528ba2b09e2287a1b05e1383e0b01c00d0be8ba2b09c2287e1b05e1383a0b81c00d4528ba2b09e2287e1b05e1383a0b01c00d4668ba2a89e2307c1b05e1383e0a81c00d45b0be2a89a2287a1b05e1303e0b81c00d4668be2a89a2307c1b05e1283e0b81c00d45b0be2a89a2287e1b05e1303a0b81c00d0c28be2b09c2287a1b05e1283e0b81c00d4528be2b09e2287a1b05e1283e0b01c00d45b0be2a89e2287a1b05e1303e0a81c00d0be8be2b09c2287e1b05e1283a0b81c00d4528be2b09e2287e1b05e1283a0b01c00d4668be2a89e2307c1b05e1283e0a81c00d45b0be2a89e2287e1b05e1303a0a81c00d0ee8ba2a89a2307c1b05e1383e0b81c00d0bc240868ba2a89a2307e1b05e1383c0b81c00f0ec390d28ba2b09e2287a1b05e1383e0b01c00f0d43409421a2e8ac2788a1f86c1784e0e82c070040320c02ac2f8aa2688a1e86c1784c0f82e07003c310c02f09e8be2a89a2307e1b05e1283c0b81c0100ac2a09a8be2b09e2287a1b05e1283e0b01c00f0a0270982) else (0x3c0b81c00f0c01f4648fa2f8a22488c1f06c1784a0f82e0700402e2898b6290942287a1b05e1383e0b81c00e48c1f62d8a42508c1f06a1684e0f82e0780382e2818b6290942287e1b05e1383a0b81c00e07c9162d8a42508c1f06a1784e0f82e068038420bc2e08c1122f09c2387e1b05e1383e0b81c0100ec224641122c8aa2688c1f06c1784e0f82e07004021080114308b22a89a2307e1b05e1383c0b81c0100ba1962d8aa2688c1f0681784e0f82e0600382f0ba0c62d8aa2688c1f8681784e0f02e06003c2e8658be2a89a2307c1a05e1183e0b81800e28c11a2e8aa2688c1f0641784e0f82e0500382f28c114328ba2a89a2307e1905e1383c0b8140100551162d8a82788a1f86c1784e0e828070038158518be2a09e2287e1b05e1183a0a01c00e0ce1f87210e2f8ac2307c1a85a1383e0981e00f28a8ba2909e2287a1b05e1383e0901c00d26e8be2909e2287a1b05e1283e0901c00d06a0dc2f8a82788a1e8661784c0f828058038352801504a8ba2909e2287e1b05e1383a0901c0100a097055140368be2909e2287e1b05e1283a0901c0110760c62d8aa268881f86c1784e0e02e070038158318b62a89e2207e1b05e138380a81c00e05e0ca2f8a6258881f86c1784a0e02e0700381d8318be2a89a2207e1b05e118380b81c00e0560c62f8aa278881f86c178460e02a0700384588e2287e8ba2b09c2107c1b85e138360b81e0101162388a1fc2f0ac270821e86e1784e0d82e078040300b8240778be2b09c2107e1a85e138340b81a01005e0ca2f8a6278881f86c1784a0e026070038174528be2b09e2207e1985e128380b01600e090a30801d4328ba2a89a2107e1b05e138340b81c0110d420054924328ba2a89e2107e1b05e138340a81c0110c41d05c8f4328be2a89a2107e1b05e128340b81c0110a0170548d4328be2a89e2107e1b05e128340a81c0110ee2286611a2b89e2307c1b05e1183e0b81c00f0bc2e0590be2a89a2387e1b05e1103e0b81c00f07d1162d8aa268881e06c1784e0f82e070038228668ba29896220781b05e1383e0b81c00e06e19a2f8a6258881e06c1784a0f82e070038300b819e2f8aa268841d06c1784e0f82e07003c300b81fe2f8ac270841d06a1784e0f82e06803c1f4598be2a89a220781b05e1183e0b81c00e28c2207e8ba2a89a210741b05e1383e0b81c00f0c81f06c8fa2f8aa268841d06c1784a0f82e0700402e0902342d0ac2708e1f86a1784e0f82e06803c2284a0b82b09e2287a198561383e0b01e00e28e8ba2a89a2307c1b05e1383e0b81c00d28a8ba2b09c2287a1b05e1383e0b81c00d28a8ba2b09e2287a1b05e1383e0b01c00d27f0bc2a89a2287a1b05e1383e0b81c00d27f0be2a89a2287a1b05e1303e0b81c00d2770be2a89a2287e1b05e1303a0b81c00d26e8be2b09c2287a)))) else (if j<10 then (if j<8 then (0x5e1103e0b81c0100fc3026c0f22f8a42508a1e86c178420f82e070040300bc9703e0c22f8a42508a1f86c178420e82e070044a307d198468ba28892210741b05e1383e0b81c01007d1923e8be28892210741b05e1283e0b81c00f28d190448b22a89a2307c1905e1383e0b81400f090a30450c22c8aa2688c1f8641784e0f02e050040a24501222c8a42788a1e86c1784e0f82407003c2428c204308b22a89a2107e1b05e138340b81c01028c224648b22a89a210741b05e1383e0b81c00f089192488b22a89e210741b05e1383e0a81c00f0bc2e0902322c8a82608e1f86c1784e0f82e070040232888b2290942287a1b05e1383e0b81c00e0bc23084a08308b2290942287e1b05e1383a0b81c01108c9f4450b4288922287a1b05e1383e0b81c00f08c9d4460c42d0a22488a1f86c1784e0e82e070042190518b62b09e2287a1a05e1383e0b01800e86416c2f8a62588a1e8681784c0f82e06003834051120458b62b09e2287a1a05e1383e0b0180100c01643f0be298962287a1a05e1303e0b81800f46414a2f8ac278861d8641784a0f82c0500391905b0be2a89e218761905e1303e0a81400e098160520da2f8ac278861d8641784a0f82c050042150511162d8a82788a1f86c1784e0e82807003c148368be2a09e218761b05e1283e0a01c00e0d0140491162d8a82788a1f86c1784e0e8280700401a464148368be2a09e218761b05e1283e0a01c0100511262d8a42788a1e86c1784e0f8240700381a4498b62909e2307c1a85a1383e0901e00e0551262d8a42788c1f86a1684e0f024078038144498b62909e2287e1b05e1383a0901c00e0689162d8a42788c1f06a1784e0f824068038152458b62909e2307e1a85e1383c0901a00e06a190511262d8a42788a1e86c1784e0f82407004025054148318b62909e2287e1b05e1383a0901c0101162388a1fa2e8ac270841f06e1784e0d82e078040300bc2e0740ce2f8aa268841f86c1784e0d02e07004430a2f8ac270821f86c1784a0c82e0700342705d160318be2a89e2207e1b05e118380a81c010094154500ca2f8ac278821f86c1784a0c82c070040960558be2b09e2107e1a85e118340b01a00e0ee2286611a2b89e2307c1b05e1183e0b81c00f0c02f0b81603d0be2a89a2387e1b05e1103e0b81c0110bc8be2b09c2287e1b05e1083a0b81c00d4508be2b09e2287e1b05e1083a0b01c00d09c170590c22f8aa2688c1f86c178420f02e0700401643d0be298962287a1b05e1103e0b81c00e0590f42f8a62588a1f86c178440e82e0700382a06e190590f42f8a62588a1e86c178440f82e0700443e0c02e07c19e2f8aa268841d06c1784e0f82e070044300ba0fa2f8a8260861d86c1784a0f82e07003c1f4668ba288922307c1b05e1383e0b81c00e0bc1d4328ba288922307e1b05e138) else (if j<9 then (0x1784e0f82e0580412e28a8ba2b09c2287a1b05e1383e0b81c00e0f83b28d19a2e8aa2688c1f06c1784e0f82e070040420f83b28a8ba2b09c2287a1b05e1383e0b81c0100f43b0e43428914a2e8ac2788a1e86c1784e0f82c070048420bc24084a0a2e8ac2708a1f86c1784e0e82e070044350d025084a04528ba2b09e2287e1b05e1383a0b01c0120f43b0e43424a8ba2a89e2307c1b05e1383e0a81c0110fc320c02a27d16c2f8aa2688a1e86c1784c0f82e0700483e0c8300a88fa2f8aa2688c1f06c1784a0f82e070044310c02f09c9d45b0be2a89a2287e1b05e1303a0b81c0120f8320c02a26e8be2b09c2287a1b05e1283e0b81c0110f42b0a82626d14a2f8ac2788a1e86c1784a0f82c0700482b0a82626916c2f8aa2788a1e86c1784c0f82a070044310c02f4b82725e8be2b09c2287e1b05e1283a0b81c0120a0270982525d14a2f8ac2788a1f86c1784a0e82c0700483d0ac2a0988da2f8aa2788c1f06c1784a0f82a0700442809c2609495c2f8aa2788a1f86c1784c0e82a0700442e48d8b62b09c2287a1b05e1383e0b81c00e0b92362d8ac2708a1f86c1784e0e82e0700382e4668ba2b09c218761b05e1383e0b81c00e0b919a2f8ac270861d86c1784a0f82e0700392e28a8ba2b09c2287a1b05e1383e0b81c00e864144498b62909e2287a1a05e1383e0901800f464148368be2a09e218761905e1283e0a01400f0c02e0338be2a89a2107e1a05e138340b81800f0bc214800c62d8aa268841f8681784e0d02e0600421d4440c62d8aa268881f8641784e0e02e05003e154440c62d8aa278881f8641784e0e02a05003c2f85c8f0328be298962207e1905e128380b81401025c154528be2909e2087e1b05e128320901c00f054924328ba2889e2107e1b05e138340881c00f8641643d0be298962287a1a05e1103e0b81800f26d140348be2909e2287a1b05e1083e0901c00f05c8f4308be2a89a2107e1b05e108340b81c00f0c02e0678be2a89a210741a05e1383e0b81800f4881962d8aa268841d0681784e0f82e060038a20651484a8ba2b09e208721905e1383e0b01401027c1945a0fc2f8aa268821c8641784c0f82e0500409b065148368be2b09e208721905e1283e0b01401087c194458b62a89a220781905e1383e0b81400f0c21b0648fa2f8a6258881e0641784a0f82e0500401b4648f22f8aa268841d06c178420f82e07003c1b4648d22f8aa278841d06c178420f82a07003ca34668ba288922307c1905e1383e0b81400e0bc2428d0ca2e8a22488c1f8641784e0f02e050040304648fa2f8a22488c1f0641784a0f82e05003c300bc8f4328be288922307e1905e1283c0b814010090a30750ca2e8a2248841f86c1784e0d02e0700402f0b80f22f8a82608e1f86c178420f82e07003c3f27d1603d0be288922287a1b0) else (0x8318b62b09e2307e1a85e1383c0b01a0130c02a86e190590fc2f8a62588a1e86c1784c0f82e0700483e0c02a47e1b06616a2f8a62588c1f06c1784a0f82e07004c300bc2785c1643e0cc2f8a62588a1f86c1784c0e82e07004c2e47c9b4668be2b09c218761b05e1283e0b81c0100f8300b91f4661683e8be2b09c218761b05e1283e0b81c0130f42646919858148368be2b09e218761b05e1283e0b01c0130a82646d1905a148370be2a89e218761b05e1303e0a81c0131144208d2247e11c2f0ac270861d86a1784e0f82e068048330c81f4721b4420fa2f8ac2708c1f0661584a0f82e07804c2d0ad1c86c1a4620da2f8ac2788c1f0661584a0f82c07804c290a11885c1543a0da2f8ac2788c1f8661584a0f02c07804c300bc2e8751643e0c62f8ac2708a1f86c178460e82e07004c2609516854144360c62f8ac2788a1f86c178460e82c07004c3d0a91b8681945a1462f8aa2788c1f06c178460f82a07004c3e0c83007d1b8650f62f8ac2708c1f06a178460f82e06804c310c02f0751743e0c62f8ac2708c1f86a178460f02e06804c3d0ad1b06a198510d62f8ac2788c1f06a178460f82c06804c2809517056144360c62f8ac2788c1f86a178460f02c06804c270991705a148350cc2f8aa278861f86c1784c0d82a07004ca34668ba2a89a2307c1b05e1383e0b81c00e28a8ba2b09c2287a1b05e1383e0b81c00d28914a2e8ac2788a1e86c1784e0f82c0700389f45b0be2a89a2287a1b05e1303e0b81c00e27516c2f8aa2688a1f86c1784c0e82e0700383026e8be2b09c2287a1b05e1283e0b81c00e26d14a2f8ac2788a1e86c1784a0f82c0700389a45b0be2a89e2287a1b05e1303e0a81c00e0c02f4b897a2f8ac2708a1f86c1784a0e82e070040974528be2b09e2287e1b05e1283a0b01c00e45895c2f8aa2788a1f86c1784c0e82a0700383e87e1962d8aa2688c1f06c1784e0f82e07003c3e8658b62b09c2287a1b05e1383e0b81c00e0f6198518b62b09e2287a1b05e1383e0b01c00f0f61a8661462d8aa2788c1f06c1784e0f82a0700403e87e1962d8ac2708c1f06a1784e0f82e06803c3d86a1962d8ac2788c1f06a1784e0f82c06803c4288e8ba2b09c218761b05e1383e0b81c00e10a238470bc2b09c218761a85e1383e0b81a00f1162387e8ba2b09c2307c198561383e0b81e00f0f83087e1962f8aa2688c1f06c178460f82e0700403e0c21962f8ac2708a1e86c178460f82e07003c3d8661462f8ac2788a1e86c178460f82c07003c3d86a198518be2a89e2307c1b05e1183e0a81c0100fa1f8658be2b09c2307c1a85e1183e0b81a00f0f61a8658be2b09e2307c1a85e1183e0b01a00f1082f88e8ba2b09c2187e1b05e138360b81c00f1162387e8ba2b09c2307c1985e1383e0b81600f1162388a1fc2f0ac2708a1e866))) else (if j<12 then (if j<11 then (0x89a2307c1b05e1383e0b81c01010c2f090218760c62d8aa2688c1f86c1784e0f02e0700483d0ec390d21a8661462d8ac2788a1e86c1784e0f82c07004c350d025086158520c62d8ac2788a1f86c1784e0e82c07004c3b88a198468ba298962307c1b05e1383e0b81c0100fc320c02a86e1985b0be298962287a1b05e1303e0b81c0130c4300bc2785e168328be298962307e1b05e1283c0b81c0130ba8ba2b09c218761b05e1383e0b81c00d0ba8be2b09c218761b05e1283e0b81c00d1083b88e11a2e8ac270861d86c1784e0f82e0700403b0e434852128468ba2b09e218761b05e1383e0b01c0120fc320c02a85a0fc2f8aa268861d86c1784c0f82e0700482b0a82685a148368be2b09e218761b05e1283e0b01c012104390dc2d88a1a84a8ba2b09e2307c198561383e0b01e0130e0370d4298821584a8ba2b09e2307e198561383c0b01e0130f8320c02a87e1962f8aa2688c1f06c178460f82e070048310c02f09e1d8318be2a89a2307e1b05e1183c0b81c0120f42b0a82686a198518be2b09e2287a1b05e1183e0b01c0130a02709825856148318be2b09e2287e1b05e1183a0b01c0131082f0922308611a2e8ac270861f86c1784e0d82e070048350d0250861484a11a2e8ac278861f86c1784e0d82c07004c310c02f09e1683f0be2a89a2187e1b05e130360b81c0120a0270982585a148368be2b09e2187e1b05e128360b01c0130ec390d22286611a2e8a62788c1f06c1784e0f8260700482b0a82686e1985b0be2989e2287a1b05e1303e0981c0120a0270982585e168328be2989e2307e1b05e1283c0981c0131143b88e2287e8ba2b09c2307c1985e1383e0b8160110ec390d22286a12a2e8ac2788c1f0661784e0f82c058048350d0250862085612a2e8ac2788c1f8661784e0f02c05804c2b0a82686e1a8370be2b09e2287a1985e1303e0b0160120a0270982585e158368be2b09e2307e1985e1283c0b0160130b9232891162d8ac2708a1e86c1784e0f82e0700402e48ca04458b62b09c2287e1b05e1383a0b81c0100f83b48a1f0651162d8aa2688c1f06c1784e0f82e070048420f82e48e1f8651162d8ac2708a1e86c1784e0f82e07004c3d0d21a864144491162d8ac2788a1e86c1784e0f82c07004c450cd234881f8721062d8ac2708c1f06a1684e0f82e07804c390b5228701a8611262d8ac2788c1f06a1684e0f82c07804c350a5208601544a0e62d8ac2788c1f86a1684e0f02c07804c420bc2e48e1d4460c62d8ac2708a1f86c1784e0e82e07004c3409615051124460c62d8ac2788a1f86c1784e0e82c07004c3d0ed22868198511162d8aa2788c1f06c1784e0f82a07004c450f9234881f8658b62b09c2307c1a85e1383e0b81a0120f4394881a866144498b62b09e2307c1a85e1383e0b01a0130d4254801585112) else (0xe2a098218761b05e1283e0b81c0120f8a307d198468ba288922307c1b05e1383e0b81c0110f83007d1923e8be288922307c1b05e1283e0b81c0110b9232898b6290942287a1b05e1383e0b81c00f0b9232818b6290942287e1b05e1383a0b81c00f0f82e48c1f8658b6290942287a1b05e1383e0b81c0110cd2307e1c0418b6290942307c1a85a1383e0b81e0110bc2e48c1d8318b6290942287e1b05e1383a0b81c0110f92307e1962d8a42508c1f06a1784e0f82e0680402f0b81d43e0c62f8a42508a1f86c178460e82e070044420b82408c1142d0ac2708e1a85e1383e0b81a010114230889f8460b82a89a218761b05e1383e0b81c011100370889c84a0b82b09e2287a198561383e0b01e0110ec22266120460b82b09e2287a1985e1383e0b0160110eca3089190448b22a89a2307c1b05e1383e0b81c0110fa1f8658b62a89a2307c1b05e1383e0b81c00f0f61a8661462d8ac2788a1e86c1784e0f82c0700404288e11a2e8ac270861d86c1784e0f82e07003c3e0c21f8658be2a89a2307c1b05e1183e0b81c0100f61a8661462f8ac2788a1e86c178460f82c070040420be238468ba2b09c2187e1b05e138360b81c0101162388a1fa2e8ac2708c1f0661784e0f82e0580402e28a1f8658b62b09c2287a1b05e1383e0b81c01028d19a2e8aa2688c1f06c1784e0f82e070038a2a2e8ac2708a1e86c1784e0f82e070034a24528ba2b09e2287a1b05e1383e0b01c00e27d16c2f8aa2688a1e86c1784c0f82e0700389d45b0be2a89a2287e1b05e1303a0b81c00e0c09ba2f8ac2708a1e86c1784a0f82e0700389b4528be2b09e2287a1b05e1283e0b01c00e26916c2f8aa2788a1e86c1784c0f82a0700382f25e8be2b09c2287e1b05e1283a0b81c00e25d14a2f8ac2788a1f86c1784a0e82c070039162570be2a89e2287e1b05e1303a0a81c00e114420ed19a2e8aa2688c1f06c1784e0f82e070040450eca2a2e8ac2708a1e86c1784e0f82e07003c3b0e43428914a2e8ac2788a1e86c1784e0f82c070044450f83b4470bc2a89a2287a1b05e1383e0b81c0100f8320c02a45b0be2a89a2287a1b05e1303e0b81c0110c4300bc2745b0be2a89a2287e1b05e1303a0b81c0110fc320c02a26e8be2b09c2287a1b05e1283e0b81c0110ac2a0989b4528be2b09e2287a1b05e1283e0b01c0110f43b0e4344470bc2a89e2287a1b05e1383e0a81c0110f42b0a82645b0be2a89e2287a1b05e1303e0a81c0110c4300bc2725e8be2b09c2287e1b05e1283a0b81c0110a027098254528be2b09e2287e1b05e1283a0b01c0110d434094214470bc2a89e2287e1b05e1383a0a81c0110a0270982545895c2f8aa2788a1f86c1784c0e82a0700482e62d8ac2708a1e86c1784e0f82e0700342e62d8ac2708a1f86c1784e0e82e0700343e0ee1f8658b62a)) else (if j<13 then (0x82788a1f86c178460e8280700442825c154500da2f8a42788a1f86c1784a0e8240700443d068990520dc2f8a82788a1e8661784c0f82805804434854140491162d8a82788a1f86c1784e0e8280700443d069190520da2f8a8278861d86c1784a0f8280700442645a150500d62f8a82788a1f86c178460e8280700443d0691905092a2e8a22788c1f06c1784e0f8220700443d069190508da2f8a22788c1f06c1784a0f8220700443d06a190511262d8a42788a1e86c1784e0f8240700442d8701a0611262d8a42788c1f06a1684e0f824078044290601544a0e62d8a42788c1f86a1684e0f024078044250541444a0c62d8a42788a1f86c1784e0e8240700443d06a190511262d8a42788c1f06a1784e0f824068044250541444a0c62d8a42788c1f86a1784e0f02406804425054144360c62f8a42788a1f86c178460e8240700444588e2287e8ba2b09c2107c1b84e0d82e07803c4588e2287f0bc2b09c2087a1b84e0d82e07803c350801524a0c62d8aa278881f86c1784e0e02a070044310741723e0ca2f8a6258881f86c1784a0e02e070044310741723e0c62f8aa268881f86c178460e02e0700442805c152360c62f8aa278881f86c178460e02a0700442805c152360ca2f8a6278881f86c1784a0e0260700442705c968540ca2f8ac278881f8661784a0e02c0580442525c154500ca2f8ac278821f86c1784a0c82c0700442705d162540cc2f8aa278821f86c1784c0c82a0700442545c158500c62f8ac278841f86a178460d02c0680442a06d190588f22f8aa2688c1f06c178420f82e0700442a06e190590f42f8a62588a1e86c178440f82e0700442705c1643e0c42f8a62588a1f86c178440e82e0700443e0c02e07c19e2a89a210741b05e1383e0b81c0100f83007c19e2b09c210741a85e1383e0b81a00f114a30881f8658b62a89a220781b05e1383e0b81c011114a30881f8668ba29896220781b05e1383e0b81c0110c81f06e1923e8be29896220781b05e1283e0b81c011114a30881f46611a2e8aa268841d06c1784e0f82e0700483207c1b8648f62f8aa268881e06c178460f82e070044390881a86492a2e8a6278881e06c1784e0f8260700442b06c1a8648da2f8a6278881e06c1784a0f8260700443b08a1f0651162d8aa268881e06c1784e0f82e0700443e0c02a07e1b0668be29896220781b05e1283e0b81c0120f83b4881f0658b62a89a210741b05e1383e0b81c0110f522068198518b62a89e210741b05e1383e0a81c0110a91f06c1985a8be29896210741b05e1283e0b81c0110f51b068198518be2a89e210741b05e1183e0a81c011114232881fa2e8a8260861d86c1784e0f82e0700404408e1f0428ba2a0982307c198561383e0b81e0101082387c91a2e8a82608c1f0661784e0f82e0580403e0c02e07d1983e8b) else (0x2881114420f83b28d198468ba2a88c1f06c00d114420f83b4b8a2a2e87203d0ec390d0a245212a2f0124310c02f09c9d45860f42b0a82626d1483701203d0ac2a0989a45860c4300bd2e09c9783e0ca0e82282809c260949745283a0b01c00a0a0270982545895a0a81203e0eca387e1962d8aa230724420f83b28a1f8658b62a87a18a0f43b0e43428a1a8661462d8aa18b0f43b0e43486a198509262d8aa04b1143e0ee1f8649162d8ac1e80283d0ec390d21a866142458b62b06a00c1083e0ee2328a11a2e8a61d8628451083b88c998470b61d86a00a1143388e2287e8ac270761090f42b0a82626e1a86614a1983283d0ac2a09a1a8661423583a04a0f42b0a82686a1925a14c1983a00b1143e0ee2388a1f2468ba2b07600b114420ee2388a1f2670ba1e86600b1083e0b92387e194458ac2286c00b0ba1962d8aa2688c1f0681784e0f82e0600382e8658be2a89a2307c1a05e1183e0b81800e1082e28e190458b62a89a2307c1a05e1383e0b8180111082f0b8a30460c62d8aa2688c1f8681784e0f02e0600483b288198501162d8ac2788a1e8681784e0f82c0600443e0c09f06616c2f8a62588a1e8681784c0f82e060044300ba190588f62f8aa2688c1f068178460f82e060044300b81623e0c62f8aa2688c1f868178460f02e0600442a26c1905a1462f8ac2788a1e868178460f82c0600443d2681985814c2f8a62788a1e8681784c0f8260600444228d190468ba2a89a2307c1905e1383e0b8140100ed220641162d8aa2688c1f0681784e0f82e06004034864144481162d8ac2788a1e8681784e0f82c060044308641643f0be298962287a1a05e1303e0b8180100fa1f0651162d8aa2688c1f0641784e0f82e0500403d868190511162d8aa2788c1f0641784e0f82a050044300aa1b06416a2f8a62588c1f0641784a0f82e05004426464160520da2f8ac278861d8641784a0f82c05004426464160520dc2f8aa278861d8641784c0f82a05004435280158501262d8a82788a1f86c1784e0e8280700442d2701a0620dc2f8a82788a1e8661584c0f8280780442825c158500d62f8a)))))
def genIndex10 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (0x6b915b505407d00e830c18118372340fbf0014ad29da75cf00296b814292bf003c8c3cc01162df3c003324c00c2f3d3063ba11eb51c478c13355da2d881971a2d28f00142c55fa16790f7c00f003c00835a0fff00191b22761541d758f942096be4040d7928c5ca0425a53ab10bc006586913f003c00b2be85a02d7d49f003576f003c00b04a07b748b617938f01d854fc0003e3c85f00290b24f3c009047c34f003c00c2ffc00b5bfc00f0fbc009033c00f00254f8463c00f0038d4a08284f700a4fdf003435f0000f7f003c00f00284df00048ac563c006452d3dd87b07ef003c00e243c00f002162f000c55f001571f001ebc73a4cc1f00249b24a7c000a63c00f003c00f003c00aded0a593d84edf0038e205d611940bcc13d40f4c3f003c0081854d844aacfe334b447b007c0001b8006faf642405f18929197d6c6513573f0021174309cb11607c00b2f4433f12623c92ca9352055546f003c00f00289ef003c00f001cb4b03dc87f0004ce928bc00d57a56ea4224b0f003c00f00308ed18fc007149472f003c00039fc00954182e0469e1aa32fc00b301c46f003c00f003c00c8830a951f1506f003c00643583af00115b4de06eda32908031c7c00035717af003c0085a503b322fc00f000164f003c00a447c00f003c00f00041e52ac879f001489f0008586247c0040dbc003293c00b1509102537873b1dbc00f000c1c419bc00c33e05f2517c00f003c00d439a1be2608ddf00110a54108810403216f0029516b4fc006dc7c00010fc00439bc006060a86905a06cf002cf0110617d08f401fc60155f18e3422f001cae40111347415437241c81bd2abc001113923f003c0041e9152c3cfc00f000cb310c40d7f2e44e0f003c00953bc00f003c00f003c00f000874f003c00f003c00f003c0021afc00f000a9400b7c00f003c009473501f003c003257c00050fc00f002448940bc00f00323394b9408732110ce50aa8cf001109c501840f0000bbf002a1f002bc00f0028b8f523c009598c69729bc00337c4ba23ca68433becf552840e1f2a2a32b3d14ac4a2c69d224f0f1c5ca9392273938f003c00e4ff10ff003c001144828c37bc00f00017bf001899f4cc921f00280b01bfe19f000c77f000536f003c00d366027421bc00ba2b07dc557c00f000239225c525f003c00f003c5bf0000fcf003c00f00111f02228a34a46cd1a20fc1415e082ad3300b7e17800df003c0036114568afd45c44bfc0011a813ef47756310f3a18f003c00f003c00c4dc57458d7c00f003c00f003c00f00052d45a3c00f003c00f000156f003c001210103328c1021c70c900b40301018e6032c020608500414008914008b08039000a6c70131431010051a005186718000704118015414a10b0401c4180cc00c06400800061c00063c0004294241002002080000) else (0x860935ef003c00b4b3c8ff003c00417453bf003c00f000d600025d31e573c0081b7c3f8166c70f193c00f003c00155d54bf003c000597c00f0018e4f001c3975298a7f002821f003cc4f003c00f003c00513bc00f003c00444ad6dc2f88faf003c00312be36e0afc00a336570231bc00f0038c584c8924f002857e05ef2dc189c45b5decd3f096c05e0e3c0060cb526f0024754372d20f3ad15a73b38da0038c2641fd4239268029f002c67a14ed6a43a149fd39454c136dc4bf003c0055644d0392a8c7c3a8527e25197fa0))
def genData11 (j : Nat) : Nat := if 4 ≤ j then 0 else (if j<2 then (if j<1 then (0x54248b454271107c361709838140700808440110622d1589c441f0d05c260e05818020340a048228b454271187c34170983c140600807c338bc52251107834170983c16060070c02c0f85e291288c3e1a0b8481e0b03003c5e1d0662f14894441f0d05c260e0581801e2b0d8681b0bc54271087436170903c14070080a836190b42f1589c421d0d05c240f058180201a0c853178a84e210e8682e13078280c00f1405c2a0d45e2a138883e1b0b8441c0a0380404e170b031178ac4e220f8682e110702c0c01013058280d45e2a1388c3e1a0b8441e0a0300404a150a033178a84e210f8682e13068280c010950b28064bec8f990c71eee392c68f8bf3158e266c44087550c0a13641d6828102aa00a3f7e7dbef901ed53d1478fcefa1da93abc744ce641c7d38646f9cdce1b51360c6b10d3eda4033fc66decb8992f31da62acc325822afc15e68bac1711ad9f5a36b25d6052b865604a9f94fd297651e4a1b93f9a76f4dd6999d2f1a55f49b6915d1e9a34f458488d50d8a12d41528094fd09f1d3d327854ebf9cfb38ee6fa8db31aeb34ce678ccb418ed30e45fdcbbe17012d0c5808ac3950c292250349c91317253848608ca1119213c408c7d40f2d1d5238b86d98d38197a30e45df0b3a157e29104db8921113a201c3b886db0c8a16bc295849e08220dec1728258038404b004b0000fff87583ffe1560fff83583ffe0960ffd87597ff61d60ffd87547ff61d50ffd87487ff61d10ffd86543ff61930ffd855dbff61560ffd854c3ff61510ffd84597ff61151ffd84487ff60d65ffd8358bff60d60ffd83547ff60d50ffd83487ff60d10ffd82583ff60930ffd82443ff60550ffd814c3ff60176ffd80597ff60162ffd80547ff60121ffd76543ff5d920ffd75583ff5d510ffd72583ff5c910ffd71543ff5c520ffd655c3ff59530ffd63543ff58d20ffd625c3ff58930ffd53583ff54d10ffd515c3ff54530ffd32583ff4c910ffd31543ff4c520ffd215c3ff48530ff907543fe41d20ff906543fe41920ff9054c3fe41510ff517547fd45d21ff517443fd45531ff513443fd44910fed27483fb49920fed23487fb48d20fed21483f74d930f7d57543df55950f7d53543bf59d65efd6758bbf59d60efd635837f5d970dfd755c6ffe1d65bff8758affe1d60bff87546ffe1d50bff87486ffe1d10bff86542ffe1930bff855daffe1560bff854c2ffe1510bff84596ffe1162bff84546ffe1121bff83596ffe0d62bff83582ffe0d51bff83542ffe0d21bff83442ffe0976bff82582ffe0930bff82442ffe0550bff814c2ffe0176bff80596ffe0162bff80546ffe0121bfd87596ff61d62bfd87582ff61d51bfd87542ff61d21bfd87482ff61d10bfd86542ff61930bfd86482ff61531bfd854c2ff61510bfd83486ff60d20bfd83442ff60910) else (0x2d0bc56271087430170903c1604007064298bc54271087430170983c1404007068248b450271107836170983c1007007054248b450271107c3617098381007007050248b450271187c34170983c10060070681b0bc50271087436170903c10070070501a8bc50271187c34170883c1006007054298bc50271087c3417098341006007084400c45a2b138803e1a0b84c180b03003c481d0662f14894401f0d05c260c0581801e170aa2f1509c401f0d85c220c0501c01c170622f1589c401f0d05c220c0581801c150662f1489c401f0d05c260c0481801c160782f14894461f0d05c200f0581801c220ca2d1589c401c0d05c260f0581801c1f0ce2f14894401c0d05c260f0581801c1b0ca2f1589c401c0d05c220f0581801c230fa2d14090441e0d85c260f0581c01c24118783a8b450241107c3617098381607008090468b450241187c34170983c16060070c01e8bc50241187c34170883c16060070904611058291288c3e1a0b84c1e0b03003c44120582a138843a1b0b84c1e0a0380383e8b454261107836170983c16070068783a8b454261107c36170983816070070bc5c8b454261187c34170983c1606007069168a84e220f06c2e13078280e00d0ca2d1589c441e0d05c260f0581801a1545a2a138883e1b0b84c1c0a038034288b454271187c34170983c1406006867178a44a220f0682e130782c0c00d0b42f14894461f0d05c240f0581801a2385c2a130843a1b0b84c1e0b038034602ec5e2a130843a1a0b84c1e0b0300382d0bc56271087434170903c1606006853178a84e210e8682e13078280c00d0fe2f15098441e0c854260f0581c01a240ee2f15098441f0c854260e0581c01c1ac5e2a138883c190a84c1e0a0380342b8bc54271107c321509838140700687d178a84c220f06c2e110782c0e00d0f075178a84c220f86c2e110702c0e00e178b9178a84c230f8682e110782c0c00e0d22f1509c441e0d85c220f0501c01a1945e2b138883c1a0b8441e0b0300342a8bc54271107c3617088381407006851178a84e230f8682e11078280c00d11c2e15098421f0d85c260d0581c01a301762f15098421f0d05c260d0581801c1685e2b138843e1a0b8481a0b030034298bc54271087c3417098341406006867178a44e220f0682e13078240c00d0b42f1489c461f0d05c240f0481801a2411c2e15098461f0c85c260f0581401c1fc5e2a130883c190b84c1e0b028034481dc5e2a130883e190b84c1c0b028038358bc54271107832170983c1405006857178a84e220f8642e13070280a00d118883e8b454261107836170983c160700789046200ea2d15098441f0d85c260e0581c0202308a2d15098461f0d05c260f0581801c3911068248b454271107836170983c14070080ec441908a2d1589c441e0d05c260f05818020351)) else (if j<3 then (0xd85c260f0501c0203b11064228b456271107834170983c16060080d440150922d1509c441f0d85c260e0501c020340a048228b454271187c34170983c14060080fc7c1f0ce2f14894441e0d05c260f05818020300b03e178a44a230f8682e120782c0c00f2288c441f85c2a130843a1b0b84c1e0b0380407e3e180b83e19c5e2a130843a1a0b84c1e0b030048541b0c85a178ac4e210e8682e120782c0c0101e8683214c5e2a138843a1a0b84c1e0a030040661f0e043178a84c220f0642a130782c0e010168703418c5e2a138883c190a84c1e0a03804052180a83b178a84e220f8642a13070280e0101907c360f45e2a130883c1b0b8441e0b038040621e0e85c1e8bc54261107c36170883816070088c05e2e0b03d178a84c230f8682e110782c0c0111586c340d45e2a138883c1b0b8441e0a038040541b0c859178ac4e220f0682e110782c0c0101405c2a0d45e2a138883e1b0b8441c0a0380404c160a035178a84e230f8682e11078280c010178b83a0cc5e2a130843e1a0b84c1a0b0300404e170b032178ac4e210f8682e120682c0c01012854280cc5e2a138843e1a0b84c1a0a0300407a1a0c853178a44e220f0682e13078240c01013058280d85e291388c3e1a0b8481e09030040842411846170a84c230f8642e130782c0a0101f8f83e19c5e2a130883c190b84c1e0b0280405e240e833178a84c220f8642e130702c0a0101e8683214c5e2a138883c190b84c1e0a0280404a150a033178a84e220f8642e13070280a01051c65168a44a220f0682e130782c0c00e1228e188b452251107c3417098381606007a89168a84c210e8682e130782c0c00d51451168a84e210e8682e13078280c00e17885408b454261087c3417098341606007885411445a2a138843e1a0b84c1a0a03003e329245a29138883c1a0b84c1e09030039250c45a29138883e1a0b84c1c090300393f1185c29128843a1a0b84c1e0b0300387e9f8b42f14894421d0d05c240f0581801f1947a2f14894441e0d05c220f0581801c8f8622f14894441f0d05c220e0581801c244ec46170a44a210f8682e130682c0c00f4ec5a178a44a210f8682e120682c0c00e1f8c1368bc54261087434170883c1606007a6e288bc54271087434170883c140600726a230b852271087434170983c120600726a2d0bc52271087434170903c12060070c05e9745e2a130843e1a0b8441a0b03003d2f1445e2a138843e1a0b8441a0a03003a328d45e29138883c1a0b8441e090300391b0c45e29138883e1a0b8441c090300392b1185c29138843e1a0b84c1a0903003a2c9585e29138843e1a0b8481a09030038321145a2b138883c180b84c1e0b020038220c45a2b138883e180b84c1c0b020038338bc52251107830170983c16040068bc198bc52251107c3017098381604007064) else (0x2f1722d15098461f0d05c260f0581801c301762f15098421d0d05c260f0581801c2f1722f15098461f0d05c220f0581801c301762f15098421f0d05c260d0581801c45118883e8b454261107836170983c160700810c842f1708c228b454261187c34170983c16060090e4441a0922d1509c441e0)))
def genIndex11 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (0x127c090193b1a0706f68916152008967b60a07800f001c2cf4805976d91fe0000ad7800f001476f86641f0f00065264e5507bc9dc539aca50891f001e003040d11b4939e002482a1cbf001c0f88bbf097e0487493c007800f001e00082960c1f00185d0cfaf8007937029ace7299df001e0008c391dc60a383dfc0078005011e00241ea0c3c31de003c65f800d2d783f685fb8330919e001cffa9e6f001e001033009c20fa62278944cc2f0004339c8fc8bbc0f5c1b743bb1cf40d1e0014a2f800f00041bfc0049b5f35b369e4f40148510842c3cda71b319984472c027800f00041c3c007800f001e001480d88df001e003c007800724c271c01a7800f000039bc0031e5a271e000c8c0200626be000c7c50e5027d635809f89bbf001e0028bfe0c8e0add58bc007800f001e00383cf800f001e003c00690cf0008649c7df813f001a003c0021def000d0368777800f001e003c0038f2f0006060403900f325f83728c1bc83f001e00000ef80032d5e003c0018faf001c18f8d17800909be003c001022392fa58f8dcc1c1c359a49c50190572125271984650d9f1bde002452f800f001f63bad378003174270245c419371e162fa46d218400782807c007800f001e002470d8698063e00164b780083a507abc007800f0016025e4f08bcb3f306bbc0011517265e0018ab5d9d0356c4e7c00780002e5e003c007800f000c51ac0a780050e5e00288a99fa93a0c6bfc007800423c121fadaf800040f4229cbf38a3e255e003c007800f00151a3c00084b5015e0038747800503946374b49a0ac39be0028cc583a8195e0028c611dff001e003870597502abe5b3c0031c4e9d3e003c007800016fe0006797800fb13e0010d8f800f00087f20e8d9f8f00043afc007800214804766de804c630a9397c00780039d481c7c0009d3a0a0a7a547e689ff001e003c00290d9313c4db89d5035f0006030cf3b86080ff06ebc00417b605de0000e4d046f12be0000bcb1a6003c23c40a3f80041261299c515190f0006777c0061a0433c87f50b6f800195aa23fc007800f054442104168aef0014317c00000b4193e003c0004bd300de1b1104f800708687b2c1b29bcf001c62fc000db4a2dfe000c5cf191f001e0008a72087696ca43846bf800f001e27586db1312137e00384b78007134763e017f80050e7e003c00780090926139a26f800f0010733c00285f91b16505cdc293cf00125124c31c8df001e002895f800f000000bc007800f001e003c001914822de00010190811415077001831c10041024d205a10e74212808b0835c10a104910120d0c01024c70030241c680010205a00300004200710304320000019400049e08134214c00918124000000018f00428d0ce08284200f08124310414300100138534200a0870401d41410c12c9049001000001003) else (0xefc4d635995123bc007800f000e057c0079a193e5a820884c1d49b80e393c007800c20937044ac2098f0000241833c841607302d845465e0f000e31e4eac8e2f001e003c00716ef001e0004dbf800a3ae206bc007800f00105f7c00780083ad657cac838d5f001e0008bc1854f00140dfc00780032bbd3c68b87973f000080aa097800d3c8e114c077800c157e003a815117f000c3d603581e3f00052dd82c9937f001e0010cff800b40c6787e780803f1dfe00382120bdf00146fbc001d85915f36ffc00780092ceb1974a5c886228662c68ecf800f000e60103c70cf102d269343149b212cca70cccd08e7f0014083088f029aa0de0020f9b97128a5f1910f5f800f2a7c343c006204134b4168a7ce92962bde0018068053224652a6107814c910666a84db089ed1ed64f4d070491d037c23802504c501a235304f8f800305ba00682e0848631ea44ac56c01782b7478b84a1021b3ee1221ec5086a7302241b42ae925009fc065490f800f001e003c004484f001e00002ef800b02342cad06f8006b4b85ebc0030aa33f7e00148cf8c4a025161a4548913e0e9e002c327800f3c08589cb2f800b2c9e7d262624cbf000c3b3c0040ea9169e0008137800b3fde003c00712cf001e002411f800818de0018caf80033464768c857800ab91a3d3c005566f021e1f34927800c1f2e6538ae19996261e003430f800920f6303c0020d3f001e003c00619cb38b46a7c007800e305e003c0038c2cb79e580cd3d9c2f000c09fc007800a14fe82fc007825d0bde003c007800f001e003c0060055059e003c007800a32de002629b959829be0030407800016bc1d747680dd5205e001c97207661e6846b4b0f800f001d13c081c4ac53ede0000b4744e0314a55d042b933f31024d2471f1b03216c10241590fff001e003ae78dcc61a802b0c0f992da9f4281601de06ef001e001ccdb8d2e0cbe0004f7f800f001e003c007800f000124bc0059bff29e6267488397c032e47608d43ca0507f0283c0068389391e00382398306065e001450f800f001e0028f77800f001e003c00110fa2a0622fc0068fee110c0a142d80cdf001c553c007800d0fde00382c7800f000250bc0010e9bb97e001906780031bf))
def genData12 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x24230b0a0908878685848382818038482c2826221e1a16120e080600d110b0a89888786058483828100347e2e2824201c1a16120e0a0600d241e1d8b8a090807868584830281803e2e2824221e1816120e0a0400c1a8b8a0988070685848382018034662e2a26201c1816120e0a0400d0d0b8a0988878685840382018034582e2a26221e1816100e0a0400d158b8a0988078685848302018034322e2a26201e1816120c0a0400d148b8a0988878605848382010036984c28a8f99b4302528898dc14a1b81b8007fd76ffae3ff5c3feb2ffd62ffac1ff547fea87fd31ffa61ff487fe907fd10)
def genIndex12 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xa192a37803c01f0df0071d7c0113af004a03c00166330bdb3c0104223a4094aa5b0ed42c0918bc7357327800a05e00a45b4df462087d1fe158ce6806e0b288ccdde00f007800acb04a5a028cfc01601daee0022b2a1b0a1f80047186372af8014d2a4b63f28b9021962f0051db022354f007803c01e00f003050e2ca5930708a7c017084a2e0fb903e00f00480bc01827b02780205be00f1a7803c01a83c352226865c8a82bd015c3d24951029948be08690951acc5ea3ad306977c00c09f007803c00b5c3413137c01e003184431a6c07ff007803c01e00f22e10d076e40f0078034f3e00d1ad023c0024ff007803c01e00738a9ebc01e00f007055cd105af0060b108921d21170a9879e0009ed07e85083de15a08782ee5cd2879bc909e0069d94e067c81c9b3f802e0204cf004d552c7705d137803c01e00f007803c01764f00003f8e5e67f00780243564ef007803c00358901f803c00253b36a43eea7e00e3e5153c01e00f007801c7380bf005123c01e00a06f80088fe00f00780086d47d385c9c0273c77020a1b28a485bf00381e4a260cf3100dd0f7e00f003220427e00f007801c8d266f007803c01e00f00082bc0121823c396061400c148104b8c12041c40a42804820db25528024fa8c54c0c12060c0107040004)
def genData13 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x58a12203860a101820200cff)
def genIndex13 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x227e7c0b7f07812de0f066fc1ccf078157e0f07804be1d1be9e5e0f041b2790e3b8bc0b1f078001e0352e2d0c9f05d454c4)
def generatedLevels : Nat → Packing
  | 7 => (21,6,7,0,0,7,0,genData7)
  | 8 => (199,5,7,0,0,13,0,genData8)
  | 9 => (389,4,7,0,0,16,0,genData9)
  | 10 => (528,3,7,0,0,17,0,genData10)
  | 11 => (140,2,7,0,0,15,0,genData11)
  | 12 => (13,1,7,0,0,11,0,genData12)
  | 13 => (1,0,7,0,0,0,0,genData13)
  | _ => emptyPacking
def generatedIndex : Nat → Nat → Option (Nat × Nat)
  | 8 => lookupWord 6 31 5 9 5 0 genIndex8
  | 9 => lookupWord 50 301 6 12 8 0 genIndex9
  | 10 => lookupWord 109 655 6 14 9 1 genIndex10
  | 11 => lookupWord 153 916 6 15 10 1 genIndex11
  | 12 => lookupWord 45 271 6 13 8 1 genIndex12
  | 13 => lookupWord 6 42 3 9 4 1 genIndex13
  | _ => fun _ => none
def qF_ : Forest := ⟨511,13,fun i => generatedSamples[i]?.getD (0,0),generatedColumns,[[], [64,49,118]],generatedLevels,generatedIndex⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_0 : block qF_ 7 0 21 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB7 : block qF_ 7 0 21 = true := genP7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_0 : block qF_ 8 0 2 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_2 : block qF_ 8 2 17 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_19 : block qF_ 8 19 96 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_115 : block qF_ 8 115 84 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB8 : block qF_ 8 0 199 = true := (@block_merge qF_ 8 0 19 180 (@block_merge qF_ 8 0 2 17 genP8_0 genP8_2) (@block_merge qF_ 8 19 96 84 genP8_19 genP8_115))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_0 : block qF_ 9 0 22 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_22 : block qF_ 9 22 96 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_118 : block qF_ 9 118 96 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_214 : block qF_ 9 214 35 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_249 : block qF_ 9 249 96 = true := by
  apply cellsBlock (ar := 10) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_345 : block qF_ 9 345 44 = true := by
  apply cellsBlock (ar := 10) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB9 : block qF_ 9 0 389 = true := (@block_merge qF_ 9 0 214 175 (@block_merge qF_ 9 0 22 192 genP9_0 (@block_merge qF_ 9 22 96 96 genP9_22 genP9_118)) (@block_merge qF_ 9 214 35 140 genP9_214 (@block_merge qF_ 9 249 96 44 genP9_249 genP9_345)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_0 : block qF_ 10 0 2 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_2 : block qF_ 10 2 96 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_98 : block qF_ 10 98 96 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_194 : block qF_ 10 194 76 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_270 : block qF_ 10 270 96 = true := by
  apply cellsBlock (ar := 10) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_366 : block qF_ 10 366 96 = true := by
  apply cellsBlock (ar := 10) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_462 : block qF_ 10 462 41 = true := by
  apply cellsBlock (ar := 10) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_503 : block qF_ 10 503 25 = true := by
  apply cellsBlock (ar := 11) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB10 : block qF_ 10 0 528 = true := (@block_merge qF_ 10 0 270 258 (@block_merge qF_ 10 0 98 172 (@block_merge qF_ 10 0 2 96 genP10_0 genP10_2) (@block_merge qF_ 10 98 96 76 genP10_98 genP10_194)) (@block_merge qF_ 10 270 192 66 (@block_merge qF_ 10 270 96 96 genP10_270 genP10_366) (@block_merge qF_ 10 462 41 25 genP10_462 genP10_503)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP11_0 : block qF_ 11 0 80 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP11_80 : block qF_ 11 80 60 = true := by
  apply cellsBlock (ar := 10) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB11 : block qF_ 11 0 140 = true := (@block_merge qF_ 11 0 80 60 genP11_0 genP11_80)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP12_0 : block qF_ 12 0 13 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 1)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB12 : block qF_ 12 0 13 = true := genP12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP13_0 : block qF_ 13 0 1 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB13 : block qF_ 13 0 1 = true := genP13_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genTables : checkedTables qF_ 13 := by
  intro k hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact genB7
  · exact genB8
  · exact genB9
  · exact genB10
  · exact genB11
  · exact genB12
  · exact genB13
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genGeometry : graphValid qF_ (boundsBefore generatedKnown) = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowGenerated : Lower true (varsX 511) (qG_ 511) 14 :=
  lower_forest (g := qF_) (i := 0) (hints := 1049923)
    (before_sound generatedKnown generatedPrior) genGeometry genTables
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_meta_59879.ForestCore
namespace PEqualNP.Outside.L_meta_59879
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds ForestCore
def graph (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0,3,0,4,1,4,1,5,2,5,3,5,0,6,1,6,2,6,4,6,5,6,0,7,2,7,3,7,4,7,5,7] : List ℕ).length / 2,(List.ofFn x).getD (([0,3,0,4,1,4,1,5,2,5,3,5,0,6,1,6,2,6,4,6,5,6,0,7,2,7,3,7,4,7,5,7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0,3,0,4,1,4,1,5,2,5,3,5,0,6,1,6,2,6,4,6,5,6,0,7,2,7,3,7,4,7,5,7] : List ℕ).getD (2 * i + 1) 0) false = true)
def coding : Fin 8 → Nat := ![0,1,2,3,4,5,6,7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def roots : List Sig := List.ofFn (fun i : Fin 8 => inputs.getD (coding i) zero)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def codedGraph : Sig := 0xfffffffffffffffefffffffffffffffafffffffffffffefefffefffceeeeaa00fffffffffffffffefffffffffffffffafffffffffffffefefffefffceeeeaa00
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem wholeBound : Lower true roots codedGraph 14 := by
  have h := lift_ok (u := true) (ms := fixRows 0 0) (raw := roots) (T := codedGraph)
    (xs := []) (by decide +kernel) (qP_ _ (by decide +kernel))
    (qP_ _ (by decide +kernel)) lowGenerated
  have count : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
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
    14 ≤ C.gates.countP (fun g => !signedNot g) := by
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
def upperGates : List Gate := [⟨.or, [2,1]⟩, ⟨.or, [3,2]⟩, ⟨.or, [5,0]⟩, ⟨.or, [6,5]⟩, ⟨.or, [7,6]⟩, ⟨.or, [12,3]⟩, ⟨.or, [12,1]⟩, ⟨.or, [14,0]⟩, ⟨.and, [10,13]⟩, ⟨.and, [4,15]⟩, ⟨.and, [8,11]⟩, ⟨.and, [9,7]⟩, ⟨.or, [16,17]⟩, ⟨.or, [20,18]⟩, ⟨.or, [21,19]⟩]
theorem upper_shape : ∀ g ∈ upperGates,(g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [upperGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem upper_sem : ∀ x : Fin 8 → Bool,
    Circuit.eval ⟨upperGates,22⟩ (List.ofFn x) = graph x := by
  decide +kernel
end PEqualNP.Outside.L_meta_59879
open PEqualNP.Outside.L_meta_59879 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_59879 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gs o legal _ computes
  by_cases neg : ∃ g ∈ gs, g.op = .not
  · obtain ⟨g, hg, eq⟩ := neg
    have fan : FanInTwo ⟨gs, o⟩ := fun t ht => ⟨(legal t ht).1,(legal t ht).2⟩
    have low := binaryLower ⟨gs, o⟩ fan computes
    change 14 ≤ gs.countP (fun g => !signedNot g) at low
    have lt : gs.countP (fun g => !signedNot g) < gs.length := by
      rw [List.countP_eq_length_filter]
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨g, hg, by simp [eq, signedNot]⟩
    refine ⟨upperGates,22, upper_shape, ?_, upper_sem⟩
    change 15 ≤ gs.length
    omega
  · refine ⟨gs, o, ?_, le_rfl, computes⟩
    intro g hg
    obtain ⟨op, cap⟩ := legal g hg
    exact ⟨op.imp_right (fun h => h.resolve_right (fun eq => neg ⟨g, hg, eq⟩)), cap⟩

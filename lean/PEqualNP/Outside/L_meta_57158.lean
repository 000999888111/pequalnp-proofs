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
namespace PEqualNP.Outside.L_meta_57158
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
  if m.testBit 8 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 0 &&& x 6) ||| (x 0 &&& x 7) ||| (x 2 &&& x 4) ||| (x 2 &&& x 5) ||| (x 2 &&& x 6) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 5) ||| (x 4 &&& x 6) ||| (x 4 &&& x 7) ||| (x 5 &&& x 6) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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
  if m.testBit 8 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 0 &&& x 6) ||| (x 0 &&& x 7) ||| (x 2 &&& x 4) ||| (x 2 &&& x 5) ||| (x 2 &&& x 6) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 5) ||| (x 4 &&& x 6) ||| (x 4 &&& x 7) ||| (x 5 &&& x 6) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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
end PEqualNP.Outside.L_meta_57158
namespace PEqualNP.Outside.L_meta_57158.ForestCore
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
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior493 : Lower true (varsX 493) (qG_ 493) 8 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 64 0)
    (raw := varsX 493) (T := qG_ 493) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior477 : Lower true (varsX 477) (qG_ 477) 8 := by
  have h := lift_ok (u := true) (ms := ([84]).map swapRows ++ fixRows 64 0)
    (raw := varsX 477) (T := qG_ 477) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior461 : Lower true (varsX 461) (qG_ 461) 7 := by
  have h := lift_ok (u := true) (ms := ([101]).map swapRows ++ fixRows 0 0)
    (raw := varsX 461) (T := qG_ 461) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior445 : Lower true (varsX 445) (qG_ 445) 8 := by
  have h := lift_ok (u := true) (ms := ([84]).map swapRows ++ fixRows 32 0)
    (raw := varsX 445) (T := qG_ 445) (xs := [(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior429 : Lower true (varsX 429) (qG_ 429) 7 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 0 0)
    (raw := varsX 429) (T := qG_ 429) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior413 : Lower true (varsX 413) (qG_ 413) 7 := by
  have h := lift_ok (u := true) (ms := ([84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 413) (T := qG_ 413) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior381 : Lower true (varsX 381) (qG_ 381) 8 := by
  have h := lift_ok (u := true) (ms := ([112,33,66,115,101,118]).map swapRows ++ fixRows 64 0)
    (raw := varsX 381) (T := qG_ 381) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low211
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior365 : Lower true (varsX 365) (qG_ 365) 7 := by
  have h := lift_ok (u := true) (ms := ([112,33,66,115,116,117]).map swapRows ++ fixRows 0 0)
    (raw := varsX 365) (T := qG_ 365) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low211
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior349 : Lower true (varsX 349) (qG_ 349) 7 := by
  have h := lift_ok (u := true) (ms := ([112,33,66,115,117]).map swapRows ++ fixRows 0 0)
    (raw := varsX 349) (T := qG_ 349) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low211
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior317 : Lower true (varsX 317) (qG_ 317) 7 := by
  have h := lift_ok (u := true) (ms := ([112,33,66,115,101,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 317) (T := qG_ 317) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low211
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior508 : Lower true (varsX 508) (qG_ 508) 7 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 200 0)
    (raw := varsX 508) (T := qG_ 508) (xs := [(inputs.getD 3 zero,128,136),(inputs.getD 6 zero,4,68),(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136),(inputs.getD 6 zero,4,68),(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior505 : Lower true (varsX 505) (qG_ 505) 7 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 112 0)
    (raw := varsX 505) (T := qG_ 505) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior504 : Lower true (varsX 504) (qG_ 504) 6 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84]).map swapRows ++ fixRows 136 0)
    (raw := varsX 504) (T := qG_ 504) (xs := [(inputs.getD 3 zero,128,136),(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136),(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior501 : Lower true (varsX 501) (qG_ 501) 7 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 196 0)
    (raw := varsX 501) (T := qG_ 501) (xs := [(inputs.getD 2 zero,16,20),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,16,20),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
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
  have h := lift_ok (u := true) (ms := ([33,50,83,84]).map swapRows ++ fixRows 128 0)
    (raw := varsX 496) (T := qG_ 496) (xs := [(inputs.getD 7 zero,16,144)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,16,144)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior492 : Lower true (varsX 492) (qG_ 492) 6 := by
  have h := lift_ok (u := true) (ms := ([33,84]).map swapRows ++ fixRows 136 0)
    (raw := varsX 492) (T := qG_ 492) (xs := [(inputs.getD 3 zero,128,136),(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136),(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior489 : Lower true (varsX 489) (qG_ 489) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 96 0)
    (raw := varsX 489) (T := qG_ 489) (xs := [(inputs.getD 5 zero,1,33),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior488 : Lower true (varsX 488) (qG_ 488) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,116,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 488) (T := qG_ 488) (xs := [(inputs.getD 3 zero,128,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior485 : Lower true (varsX 485) (qG_ 485) 6 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 132 0)
    (raw := varsX 485) (T := qG_ 485) (xs := [(inputs.getD 2 zero,32,36),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,32,36),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior484 : Lower true (varsX 484) (qG_ 484) 5 := by
  have h := lift_ok (u := true) (ms := ([33,84]).map swapRows ++ fixRows 128 0)
    (raw := varsX 484) (T := qG_ 484) (xs := [(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior481 : Lower true (varsX 481) (qG_ 481) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 128 0)
    (raw := varsX 481) (T := qG_ 481) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior480 : Lower true (varsX 480) (qG_ 480) 4 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,116,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 480) (T := qG_ 480) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior476 : Lower true (varsX 476) (qG_ 476) 6 := by
  have h := lift_ok (u := true) (ms := ([33]).map swapRows ++ fixRows 136 0)
    (raw := varsX 476) (T := qG_ 476) (xs := [(inputs.getD 3 zero,128,136),(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136),(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior473 : Lower true (varsX 473) (qG_ 473) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 80 0)
    (raw := varsX 473) (T := qG_ 473) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior472 : Lower true (varsX 472) (qG_ 472) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84,117,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 472) (T := qG_ 472) (xs := [(inputs.getD 3 zero,128,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior469 : Lower true (varsX 469) (qG_ 469) 6 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 132 0)
    (raw := varsX 469) (T := qG_ 469) (xs := [(inputs.getD 2 zero,16,20),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,16,20),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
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
theorem prior464 : Lower true (varsX 464) (qG_ 464) 4 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84,117,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 464) (T := qG_ 464) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior460 : Lower true (varsX 460) (qG_ 460) 5 := by
  have h := lift_ok (u := true) (ms := ([33,84,117,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 460) (T := qG_ 460) (xs := [(inputs.getD 3 zero,128,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior457 : Lower true (varsX 457) (qG_ 457) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 64 0)
    (raw := varsX 457) (T := qG_ 457) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior453 : Lower true (varsX 453) (qG_ 453) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84,117,118]).map swapRows ++ fixRows 4 0)
    (raw := varsX 453) (T := qG_ 453) (xs := [(inputs.getD 2 zero,64,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,64,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior452 : Lower true (varsX 452) (qG_ 452) 4 := by
  have h := lift_ok (u := true) (ms := ([33,84,117,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 452) (T := qG_ 452) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior449 : Lower true (varsX 449) (qG_ 449) 4 := by
  have h := lift_ok (u := true) (ms := ([16,84,117,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 449) (T := qG_ 449) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior444 : Lower true (varsX 444) (qG_ 444) 6 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 136 0)
    (raw := varsX 444) (T := qG_ 444) (xs := [(inputs.getD 3 zero,128,136),(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136),(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior441 : Lower true (varsX 441) (qG_ 441) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 48 0)
    (raw := varsX 441) (T := qG_ 441) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior440 : Lower true (varsX 440) (qG_ 440) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 440) (T := qG_ 440) (xs := [(inputs.getD 3 zero,128,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior437 : Lower true (varsX 437) (qG_ 437) 6 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 132 0)
    (raw := varsX 437) (T := qG_ 437) (xs := [(inputs.getD 2 zero,16,20),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,16,20),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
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
theorem prior428 : Lower true (varsX 428) (qG_ 428) 5 := by
  have h := lift_ok (u := true) (ms := ([33,84,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 428) (T := qG_ 428) (xs := [(inputs.getD 3 zero,128,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior425 : Lower true (varsX 425) (qG_ 425) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 32 0)
    (raw := varsX 425) (T := qG_ 425) (xs := [(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior421 : Lower true (varsX 421) (qG_ 421) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84,118]).map swapRows ++ fixRows 4 0)
    (raw := varsX 421) (T := qG_ 421) (xs := [(inputs.getD 2 zero,32,36)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,32,36)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
  have h := lift_ok (u := true) (ms := ([16,118]).map swapRows ++ fixRows 4 0)
    (raw := varsX 405) (T := qG_ 405) (xs := [(inputs.getD 2 zero,16,20)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,16,20)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 4 0)
    (raw := varsX 397) (T := qG_ 397) (xs := [(inputs.getD 2 zero,128,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,128,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior377 : Lower true (varsX 377) (qG_ 377) 6 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 72 0)
    (raw := varsX 377) (T := qG_ 377) (xs := [(inputs.getD 3 zero,1,9),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior373 : Lower true (varsX 373) (qG_ 373) 6 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 68 0)
    (raw := varsX 373) (T := qG_ 373) (xs := [(inputs.getD 2 zero,16,20),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,16,20),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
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
theorem prior368 : Lower true (varsX 368) (qG_ 368) 4 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 368) (T := qG_ 368) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior361 : Lower true (varsX 361) (qG_ 361) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 8 0)
    (raw := varsX 361) (T := qG_ 361) (xs := [(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior357 : Lower true (varsX 357) (qG_ 357) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 4 0)
    (raw := varsX 357) (T := qG_ 357) (xs := [(inputs.getD 2 zero,32,36)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,32,36)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior356 : Lower true (varsX 356) (qG_ 356) 4 := by
  have h := lift_ok (u := true) (ms := ([33,84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 356) (T := qG_ 356) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior353 : Lower true (varsX 353) (qG_ 353) 4 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 353) (T := qG_ 353) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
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
theorem prior341 : Lower true (varsX 341) (qG_ 341) 5 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 4 0)
    (raw := varsX 341) (T := qG_ 341) (xs := [(inputs.getD 2 zero,16,20)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,16,20)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior313 : Lower true (varsX 313) (qG_ 313) 5 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 8 0)
    (raw := varsX 313) (T := qG_ 313) (xs := [(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior309 : Lower true (varsX 309) (qG_ 309) 5 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 4 0)
    (raw := varsX 309) (T := qG_ 309) (xs := [(inputs.getD 2 zero,16,20)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,16,20)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior301 : Lower true (varsX 301) (qG_ 301) 4 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 0 0)
    (raw := varsX 301) (T := qG_ 301) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior285 : Lower true (varsX 285) (qG_ 285) 4 := by
  have h := lift_ok (u := true) (ms := ([84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 285) (T := qG_ 285) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
def generatedKnown : List (Nat × Nat) := [(493,8),(477,8),(461,7),(445,8),(429,7),(413,7),(381,8),(365,7),(349,7),(317,7),(508,7),(505,7),(504,6),(501,7),(500,6),(497,6),(496,5),(492,6),(489,6),(488,5),(485,6),(484,5),(481,5),(480,4),(476,6),(473,6),(472,5),(469,6),(468,5),(465,5),(464,4),(460,5),(457,5),(453,5),(452,4),(449,4),(444,6),(441,6),(440,5),(437,6),(436,5),(433,5),(432,4),(428,5),(425,5),(421,5),(420,4),(417,4),(412,5),(409,5),(405,5),(404,4),(401,4),(397,5),(393,4),(377,6),(373,6),(372,5),(369,5),(368,4),(361,5),(357,5),(356,4),(353,4),(345,5),(341,5),(340,4),(337,4),(313,5),(309,5),(308,4),(305,4),(333,4),(301,4),(285,4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem generatedPrior : Known true generatedKnown := by
  intro e h
  simp only [generatedKnown, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prior493
  · exact prior477
  · exact prior461
  · exact prior445
  · exact prior429
  · exact prior413
  · exact prior381
  · exact prior365
  · exact prior349
  · exact prior317
  · exact prior508
  · exact prior505
  · exact prior504
  · exact prior501
  · exact prior500
  · exact prior497
  · exact prior496
  · exact prior492
  · exact prior489
  · exact prior488
  · exact prior485
  · exact prior484
  · exact prior481
  · exact prior480
  · exact prior476
  · exact prior473
  · exact prior472
  · exact prior469
  · exact prior468
  · exact prior465
  · exact prior464
  · exact prior460
  · exact prior457
  · exact prior453
  · exact prior452
  · exact prior449
  · exact prior444
  · exact prior441
  · exact prior440
  · exact prior437
  · exact prior436
  · exact prior433
  · exact prior432
  · exact prior428
  · exact prior425
  · exact prior421
  · exact prior420
  · exact prior417
  · exact prior412
  · exact prior409
  · exact prior405
  · exact prior404
  · exact prior401
  · exact prior397
  · exact prior393
  · exact prior377
  · exact prior373
  · exact prior372
  · exact prior369
  · exact prior368
  · exact prior361
  · exact prior357
  · exact prior356
  · exact prior353
  · exact prior345
  · exact prior341
  · exact prior340
  · exact prior337
  · exact prior313
  · exact prior309
  · exact prior308
  · exact prior305
  · exact prior333
  · exact prior301
  · exact prior285
def generatedSamples : Array (Bits × Bits) := #[(BitVec.ofNat 152 (0xf800078070738960080c18fe0013003303333f), BitVec.ofNat 152 (0xf888c012020000001814294200110011011115)),(BitVec.ofNat 152 0, BitVec.ofNat 152 0),(BitVec.ofNat 152 (0x3801818c12803070e700009c00dc0dcdcc), BitVec.ofNat 152 (0x199c0b61610800078346b460094005405454c)),(BitVec.ofNat 152 (0xf800400000000023c000003f24e0cce0ce0e0f), BitVec.ofNat 152 (0x7773fedfdff801fe7ebd6bd24a0cce0ce0e0a)),(BitVec.ofNat 152 (0x7800e0e0fa4c4018307c007000f00f00ff0), BitVec.ofNat 152 (0x2200940a0a000048081048805000500500aa0)),(BitVec.ofNat 152 (0x7800700ff047080603f8003800f000fff000), BitVec.ofNat 152 (0x4021209400500090202901028005000aaa000)),(BitVec.ofNat 152 (0x780007ff000781007fc0001c000ffff000000), BitVec.ofNat 152 (0x442400094a0012054800214000aaaa000000)),(BitVec.ofNat 152 (0x7ffff800000001ff8000001ffff0000000000), BitVec.ofNat 152 (0x7fe000000000924a0000000000)),(BitVec.ofNat 152 0, BitVec.ofNat 152 0)]
def generatedColumns : List ColumnInfo := [(16,0,493,0,8),(32,0,477,0,8),(48,0,461,0,7),(64,0,445,0,8),(80,0,429,0,7),(96,0,413,0,7),(128,0,381,0,8),(144,0,365,0,7),(160,0,349,0,7),(192,0,317,0,7),(1,0,508,0,7),(4,0,505,0,7),(5,0,504,0,6),(8,0,501,0,7),(9,0,500,0,6),(12,0,497,0,6),(13,0,496,0,5),(17,0,492,0,6),(20,0,489,0,6),(21,0,488,0,5),(24,0,485,0,6),(25,0,484,0,5),(28,0,481,0,5),(29,0,480,0,4),(33,0,476,0,6),(36,0,473,0,6),(37,0,472,0,5),(40,0,469,0,6),(41,0,468,0,5),(44,0,465,0,5),(45,0,464,0,4),(49,0,460,0,5),(52,0,457,0,5),(56,0,453,0,5),(57,0,452,0,4),(60,0,449,0,4),(65,0,444,0,6),(68,0,441,0,6),(69,0,440,0,5),(72,0,437,0,6),(73,0,436,0,5),(76,0,433,0,5),(77,0,432,0,4),(81,0,428,0,5),(84,0,425,0,5),(88,0,421,0,5),(89,0,420,0,4),(92,0,417,0,4),(97,0,412,0,5),(100,0,409,0,5),(104,0,405,0,5),(105,0,404,0,4),(108,0,401,0,4),(112,0,397,0,5),(116,0,393,0,4),(132,0,377,0,6),(136,0,373,0,6),(137,0,372,0,5),(140,0,369,0,5),(141,0,368,0,4),(148,0,361,0,5),(152,0,357,0,5),(153,0,356,0,4),(156,0,353,0,4),(164,0,345,0,5),(168,0,341,0,5),(169,0,340,0,4),(172,0,337,0,4),(196,0,313,0,5),(200,0,309,0,5),(201,0,308,0,4),(204,0,305,0,4),(176,0,333,0,4),(208,0,301,0,4),(224,0,285,0,4)]
def genData4 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x101702068c0f20165661404d9544c910e281a466163419544c910d809b559d835016550930)
def genData5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x21040a212104142081000000411020000000000000000000008220400000000000000000047c08000000000000000004088180f02000000000020cc10000204408000000083304000000001072022850c07040110a8402f8134c4621f5083de77058156d4f50d374ad053e4ed384d5324bd2c4a52648d204751a45d0dc2b07c1301bfafbbe2f5bcaefbb2e9b80dd368d7350d1338cb320c5308bf2f0b2aa4a628ca02749a25c9422a87a12819e0751c86f1b06917e5c9665694e5093630801f80595404d9544c910fc02ca9828caa264887d017551d3055132443e40bb28e982c899221f2059d414c1644c910f9028eb0a60b2264887c096754d40595424c3e04abac6a02caa1261ea0521674c1644c910f50290b1a0ab2264887a81485853059132443d20ac2c682ac899221e8855948415644c910f422d0aa260b2a86887a11585913059543443d04ac2c6a02caa1261e44561744dd0550d10f122d0ba26e83286887891685d1305d943443c48b428e98a0ca1a21e245a1474c11650d10f122d0a0a60bb2868878896760d40595424c3c44a42ce982c899221e1259d835416550930f052b0b3a80b2a849878196855d43419544c3c0cb42aea026caa261da05a5404d9544c910ed02c8c826caa264887621656414655132443b08ca2a6b02caa1a21d82591935416550930ec12c8a9b20b2a849874199551d63419544c39c0cc2809b2a899221cb066163419544c910e50ac8cc26caa2648872199559183419544c3740d328e982c899221ba0699414c1644c910dd0348b1a0caa264886e816468d0655132443710d2ac8832a899221b84699544c16550d10dc234ab2260b2a86886e09a654d40595424c3644d328e982c899221b0a699575016550930d5434ca420ab2264886a89a65213059132443530d32b082ac899221a94699584c16550d10d4a34ab4260b2a86886a51a558d8059543443514d32b0a02caa1261a836956460d6550930d21b48a9b0aa1ee4b0684da559d83595424c33c0d2261c92eca1a219c46a5544c16550d10ce234aca260b2a868866c1a958d0655132443360b4b46832a8992219a46a5644c16550d10cd234cca260b2a86886689a664d40595424c330cd332aa1a0caa2618f0661a3419544c910b6136ac1a80b2a84985a49b560d60595424c29e1dc32e982c8992214d26d5836416550930a1e16ecc2c0b2a868847c3b3693925d903443540d3290982c8992214a06d09858d064c910)
def genIndex5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x1e0f0783c121d432784d1f0783c1e0f0231dbe012f83c1e0f03abc040437823)
def genData6 (j : Nat) : Nat := if 5 ≤ j then 0 else (if j<2 then (if j<1 then (0x30cdc5619059543443369586416550930cbc66160595434432f1686416550d10cb666163419544c32cd984d9544c960c73661764d5424c316d5961543dc960bf068d065d132442fc1a3419544c910bf068d0645132442fa1a4419544c910be2691064d5424c2f51a54c16550d10bb86990559132442ed1a64c16550d10bb26993059132442ea9a65016550930ba669943419544c2e99a650d0650530ba669163411614c2e59a558d0559130b7268d065d132442da9a44197550930b2be999551d644cac5fa059d5359543af8e898741163442bb3a461d0458d10ae6e9583501644c2b73a561d0550d10adc6958059543442b4da560d6550930ac7e818454d6550eaf3a661d0650d10abce956841943442af1a66016550d10ab6e9583581644c2ad9a660d0655130ab3e99874d9544caacfa05a13655132a7ae81985d5644ca9eba06598755132a7a2819661d544ca9e7a16617559132a79e859661d544ca9cfa36617559132a73e8d9661d544ca9cda361543dc9609f86a506551324427e1a4e497640d109f46a530595434427c7a365d544c9109f168f925d9434425cda3e497650d1096b693925d9544c23f3a66610550d108fce9598419434423f3a06617650d108fc6a580595434423f1a0e5d8650d108fc68395619434423eba066176551328f9ea197591324423e7a464f825d9108f9e89985d9434423e7a166176551328f96a3925d9434423e5a4e498758d108f3e8d985d9544ca3cda3e5d86551328dde95985d943442374a56617650d1087ee81985d9544ca1f7a76616550d1087de85985d9544ca1f7a1661765513087de8595e017650e1f5a0e45875954387d29d98595434421efa865d655093087bea197591324421efa566143dc96087be9594e09764c21efa464f825d91087be89985d9544c21efa26617650d1087be8990e157650e1efa2643815d94387b6a58550f725821eda8e49765513087b6a3925d9434421eda5e49875913087b6939261d6344217fa56617650d10fa058d4059132443b81484c1644c910ea85216059132443a91646013650d10ea259183419424c3a854858d644cb10ea1521635913244388d6461d3655132e23591835d9424c382d6561d4655232dc465153415434436c163641644c910da465163419434436899458d0650930d2365163dd5644cb3c1984c1544c910ce852190591324433899460d0650930bb06993059132442c8fa551d6359132ad269583415424c33829464c8241910ce065193209064432c09858d064c910c7065d93209064431c19060e811c960c7061d93080624430e19661c2018910ae06902060c62442ac1a60818318910ab068c926180244288da421d364c9608f068c92602764423c0a864d064c9108e86909841a324423a1a4261064c9108e86909261b034423a1a424980d8d10) else (0x5132ea359183595424c3a8d646093655132ea35216359132443a71685416550d10e9c5616059543443a69585816550930e955a15359543443a555858d6550d10e9356163595424c3a39656014655130e8b59587519544cba2d656094655132e8b56164595424c3a1d6560d4655130e6a5217641132443999474c18650d10e655d13761943443995474c58650d10e555e1535d543443955585cd7550d10e5354d8550f725838d98758d0655130e365a137419434438d9684c17650d10e3658d87419434438d9636017650d10e355e1635d9434438d5685cd7650d10e355a137459434438d5684c57650d10e3558d87459434438d5636057650d10e33e99874d9544cb8cd6760d6550930e2e5a147419544c38b9685017655130e2e591805d9544c38b94661d0458d10e2d51987451634438ad4859d644c910e275a1474d9544c389d6850d7655130e27591874d9544cb89d6461d3655130e27591874d94344389d6460d7655130e1b56167595424c37c1974c1644c910df065d30551324437c1914c1644c910df064136551324437c130e497650d10df04c196551324437a190519544c910de85019655132443791944dd0650d10de46513741543443791944c50650d10de4651305d943443791944c16550d10de46513045943443789935016550930de264d40509614c3751935416550d10dd454d9059543443749935416550930dd254d90595424c37199550d0655130dc6655404d9544c37159454d7550d10dc565153595434436e169419544c910db465937411634436d1964c50458d10db464d60595434436d1636416550d10db264d60595424c36c969419544c930db258d90591324436c5694d9544c910db158d97591324436c563645644c910daa59190595424c36999458d0655130da665163419434436959458d7650d10da56516345943443695945853650530da564d415913158368d6464d6550930da351993509614c3639955910655130d87655644d9544c361d9454d6550d60d7265d30591324435a9975016550930d666513741943443599944c17650d10d65651735d943443595944dd1650d10d65651315d94344358d494d3724c560d4e65547419544c351d9551d3655130d47655435d9544c34d9964dd0458d10d35659735d1634434d5964dd1458d10d335a576551324c34cd6365d644c910d2b59197595424c349d9458d7650d10d0f655645d9544c33e3a26610650d10cf8e8198551324433e1a0e498758d10cf868193e09764433e198419544c910cf864185591324433e180e497650d10cf466130595434433d1936016550d10cf44c395619434433cba06613550930cf2661064d5424c33c9836416550930cf166136551324433a948641644c910ce666143419544c3399985013655130ce665183419544c33999460136551)) else (if j<3 then (0x250530fa258d40595424c3e8963501644c910fa258d40509614c3e85644d9544c910fa1591164c9414c3e856351d644c910fa158d4159132443e6156415644c910f9458d5059543443e51535816550d10f9258d50595424c3e49535816550930f8a59150595424c3e2565519544c910f8659543419544c3e19655013655130f855915359543443e0d65519544c930f8359153595424c3dc1305d9744c910f704c17645132443dc1305d5744c910f704c1165d132443d91744dd0650d10f645d13741543443d91744c17650d10f645d1305d543443d91474c50650d10f6451d3045943443d91414c17650d10f6251d3059132443d89405d93550930f6150d14dc931583d29575016550930f495d54755132443d195750d0655130f4655d404d9544c3d157454d7550d10f435513550f72583cd1764dd0458d10f345d9305d163443cd1735817458d10f3459d3141163443cd1674c11458d10f34585305d163443cd1375850458d10f344dd6045163443cd1315817458d10f3259d3059132443cc9635d9044c910f3258d065d132443cc5674d9744c910f3158d7645132443cc563459744c910f2a59d40595424c3ca967501644c910f2a591065d5424c3ca947581644c910f295d94759132443ca567505644c910f2951d6159132443c99644dd0650d10f26591305d943443c994758d0655130f265193741163443c957458d7650d10f255913745943443c95644c57650d10f25519735d163443c95464dd1458d10f236954758d644cbc8d9458d7559132f235d1635d5644cbc8d645d9544c930f23591764d5424c3c8d645d93250530f2358d4759132443c69675416550930f1a55d60595424c3c596754d0559130f1359d53595424c3c4d5758d6550930f0e59547419544c3c39655017655130f0b59157595424c3c2d565d17559132f07595474d9544c3c1d6550d7655130ee85217641132443ba1485d5044c910ee85211641132443ba148415644c910ee85018559132443b91474c18650d10ee45053061943443b89835016550930ee25213059132443b6158415644c910ed45613741543443b51584c16550d10ed454d8741543443b51536016550d10ed260d50595424c3b29585016550930ec660d50519544c3ae160615644c910eb45a13741943443ad1684c50650d10eb45a1305d943443ad1684c16550d10eb45a13045943443ad16361d0650d10eb458d8141943443ad1636017650d10eb458d8059543443ad1636011650d10eb260d60595424c3ac9634198550930eb158d8559132443ab14661d0458d10eac5198141163443aa948581644c910ea95216759132443aa548585644c910ea65a143419544c3a99685013655130ea659183419544c3a99646013655130ea6591804d943443a956461d3650d10ea5591814d943443a8d6461d365) else (if j<4 then (0x54202f826b1190fb0dd09d00480e0086062c4643ec37427401022191291190f90dd09d003f8c3c25e00efd77a3baddd0edf76e3b35d88ec175c3a8dd34e8b73b39b5cd4e6172c393dc98e4972038f5c68e2b7143895c44e1f70e3865c2ce137083835c14e077023805bf0def6f637a5bccde36f03775ba8dd16e7372db84dbf6db36cdb48da16c335c5adcd6b6b43595ac4d5f6ae354daa0d4169f34eda58d23687342da10d0568133fd9f8cf967b33cd9e0ced675339d9c8ce166f336d9a4cc966032f5968cb165732ad950ca5651327d938c81636314589cc4b6243115884c3f61e30cd860c2d615309d83cc1b60c3025800bfd5fd2fdd7dcbeb5f42f7d7b8bd35e82f1d788bc15df2eed770baf5d62e8d740b9d5ca2e4571cb8b5c42e15704b7f5bb2dcd6d4b5b5a92d3d698b495a32d0d674b315942c95638b135882c35614b0157f2bed5f0ae956a2b4559cac55612acd554a9b5462a2550ca7d53d29c54dca6b531297d4aca53528290547ca3b51c28d5464a295102875428a0b50428154049f94f827853bc9db4e9273d3989c94e026dd3689ab4d4269534499f4ce266532c98d4c5261d2f096f4b625a52cc9634b025752b49514a724fd26c93349824b523c90f486242520c90348023f51f48f147723951b88d3465230517c8b5456228d14089744a224511087f43b21b50c884f426210d07483141720ad05082540b204d02080d4021fecff07f53f91fbcfd87e93f31f8cfb47d13e71efcf547a13cf1e6cf307953c91e24f0c7833c01df4ef47773ba1daced07653b11d7ceb87593ab1d4cea074d3a51d1ce8874139f1cece707353991cbce587293931c74e347173871c2ce107053811be4dec6e736f1b54da46cf3661b24d8c6c33601af4d746b735a1ac4d5c6ab3541a94d4469934b1a4cd2068d3451a1cd0868133f19eccf067533919bccd8657315180cbb85c12c7156ca5c50726d12e493047122210747ec3c31ce0dbc69c32717a0aec4f825b10e07ec3b41b90cc057c24c10506602640c002d0003f81474c1644c910fe051d3055132443f81414c1644c910fe05013655132443f8130519544c910fc855d4055132443f2150519544c910fc45513741543443f11544c16550d10fc4551064d543443f09535190550930fc254d40595424c3ec1674c1644c910fb058d7641132443ec163459044c910fb058d065d132443ec163419544c910fb058d0645132443ec163415644c910fb05853059132443ec130595644c910fa859d4059132443ea164419544c910fa85854059132443ea147581644c910fa85056059132443e91644dd0650d10fa45913641543443e91644c50650d10fa4591305d943443e91644c16550d10fa45913045943443e91464dd0458d10fa45193141163443e8964419544c930fa2591064d5424c3e89644193) else (0xb1110e12c2c420510e0809080c4102024282001124104404081104081d80b80986076080ba410447c044904180b820441029040c410200110e08091009410200000000000000000000004008100200000000110408000100408090408050890410003402e026504200d0099410600000000001410202424410400110850410c10207602710418000000000000000000000000110e0c41031040809100800000000000119096810e038825a04340e1896810d0390108000000000048202000001404080041da110550808000110e08004438202428202420200000002440201410200090e0800000000009040800440c1e21105078080000000040081002a0e080804081002000014102000001928384064a0f80418002110202444438510e0c421410490a5041000244020243820005040805040800416c108400000002410284408050a0a838200002198242e0a98c41040002760800009100a4282014102000000000030102000062504114102000000000010b8200a010b84280080000080504102014104000000000010b820244025040941029100941020501029120d010204410200042e0911025040d010282a0c59456c5086001d8247c09170200000105b04210000042e0d010200000000000047c0a1982000ba410404450e904180b82000000044102000000000041902000000000000000000000000000000000041102001262080000041102041b1110442e0a1102000000000000000000000000041b02000000000000000000000001100f8c40604414203e03842b10eb02381f41c81125080e2410c04403e43102291090e301f21c8111108806c04404003e83842a31110e401105081000fa0e10a8c44439006c46505a042910a0f8083a1c81111080f90e0838c06644f036912910a0f804381809220c4421410a08407204442a904282109c81120c4439410c07204403e83011120e404381108a144503c821010c96415a14303f109104341c81125080e08c10ae43a411087204444283102b20e301f01c811108ac42c34410e04404311180ea082859016895910c0fd010c02a328020d1150fd0cf0af02400e0cd80a8ca008744b44543f431205c04402e02a52902710f30d5095045008344b44143b430a03802b128226020a19e13e1160fe0c5008344b44143b430a21851251050e50c2986644a44643e430a61891291090e90c285384d84a0086064c4cc40c3cc31204414202e02b827822a1180f9084e06644e44243e430a04402e02a52882110fb0d509504480e14d8082c4643ec374274010044))))
def genIndex6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x3c009a27c00d07fc0ff00202418c9147a0abc00586fc00d663c00c0e3c00889e12381156c131320252303c00910be1fc4c7c00f003c0090b7c00f0034a90460cb1b407c00f003c00f0009b3b28bc00f003c0024dfd9ef0024487907135f003c0096c7d8a32ffc00f00360fca6280ca26013ff0031a9d0ac02f024a88c2a49ca712255be00ff13054d9c04f0030905508c13f003e31b027c002530ab29126d94f003c00f001c40f00280a9689e0cf000528021fc00007bc000047c00f09b4b6f003c0064744aa1813a09f003c3d272fc000522e19e0085ae508fd951482d0baa739a0f00103e800fc00c4ebc00a051033f003c00f003c00f003c00f003c0000a1940229b993f00344aa077c00f0012844007c006887c00f0005ccf00211f20de91eaaafd0ce259d1af003c00f003c00f0b9502f003017f00052df003439f000d9bf00013ef003c00802fc00f003c00f002d08f000880a2c883aaa82c078062e2ff000421e04a58da524831e2bcc86f110ebff003c00ca9a5bd9072810285d0a118d21ad7673c0074e590ff0015a35017c00028d830a0dbc00e0b3c19b49140ef6a3c00f003c00e037c00d0f3e8c3443516f00292e42f3822f003c00f003c00411fc0070eed44f00358ff00210ef6fe4b0e25fc00f81beaa226fdaf9333c00f4a611740c9446f002827286343474e001a470041b290fc00ca64545d62e9ca623f495f003c00f002212c444a866417c00427f016f00262af003c000055099d213da16622a3cf002a8bd44cdc6f00204b7105e265497c00f003c00f003c00f003c00f8a7c0006c3c0010d58202020006046d946cad0640c42998ea0a604344100604518218004b04208b1515c40430020800d940100a04330311215730a0a30002041c401404000e200)
def genData7 (j : Nat) : Nat := if 11 ≤ j then 0 else (if j<5 then (if j<2 then (if j<1 then (0x58300910de14990483221bc29260c0244378504c1804886f064c8241910de09870899221bc13060a6344378260c1486886f049d8300910de090b0601221bc10260c0244378040c18c4886e8521048c910dd0a420899221b928460c0244372308c1804886e450d8010f10dc8a1b0021a21b8983501424c362a86c2887886c550d8510d10d7193b0c01221ae321618024435c504c3004886b849d8600910d7090b0c01221ae10660806c435c204c3004886b82498600910d694330601221ad186a0c024435a30cc1804886b44198301b10d4aa1b0c21e21a9543618434433c6f19380488678a5c8241910cf14150e012219e197209064433c30f416210867861c2018910ce8b9b0039e219c98060c7258338b07408e4b067160d811c960ccab9b0839e21995736107344332a87c02e221e6550d8710f10ccaa1b0e21a219953761013c4331f09c1ae899663a11831c960cc6c2306392c18f287618024431d2cec004c1063959d8109820c6ab9b0c39e218d573618734431aa6ec30278863359d8309820c6643a6c992c17c3964c132442f853098264885f064f808c910be0c9e0c992217c193c1132442f832718264885f064d064c910be0c9904832217c19320232442f8326106c4885f064c2018910be0c906e81a217c191c19324c2f832382264985f0644804c930be0c866c992217c0984c132442f432840464885e8650804c910bd0ca041192217a19408132442f23281ba06885e2650804c930b70cb101192216e19620132442dc32c106c4885b8658208c910b70cb040992216e19608062442dc32433a0c885b824960d8910b68cb06e81a216d19319d06442d932c4026498578a4b1744010af0cbe40b8c415e190dca72c42bc321408e4b0578249065c620ae4c804cb98415c59109973082b2b281ba2688563650265cc20ac6c9f08ba4654f297e19064429e32fb04e33053c646205d820a74c90ce832214e591209760829b32633a0c885356583744d10a66c9904bb0413e39849c024427c73081004884f8a63708c9109f14c6e0992213e298c81624427c525c02e6884f8a4a87c19109f14950f81a213e292a1d064427c52543a06884f8a4a81c19109f14950381a213e198080624427c327416e0884f864c82419109f04c20d192213e098419324427c124c3606884f824980d8d109f0493013b2213e092601634427a3264120c884f464c80989109e8c9900b12213d0984c132442793264120d084f264c82419109e2c9904836213c593209064427632840464884ec650804c9109cbcc28621e213979850c434425e7308300d884bc658808c910978cb100992212f098581624423cb2e4120d88475e61731cf108ebcc2e639a211cd980997308239b26412e1b0c6b650878c9608d6ca10e992c11ad94209768c235b28412e1b1cf064c8241910) else (0x6b047fe5d86551328ffcbb0caa2611ff97619434423ff2cc3aa89947fe5987551308ffcb30ea1a211ff9561d644ca3ff2ac3ac89847fe518758d108ffc930eb2a871ff9161d644c23ff20c3acaa1c7fe4187591318fecc2ecaa2651fd985d9544c23fb30bb2868847f657825d9438fecaf00bb2871fd92e157650e3fb23c02eca1c7f643855d9438fec8702bb287fc13641132443f8260bb264887f04c1744c910fe0982c899221fc13055132443f82608b264887f04c1144c910fd0a02c899221fa14055132443f228e98286887e45053050d10fc8a026ca1a21f89404d9424c3f12809aa84987d454d0550d10fa4a9a0aa1261f1953501544c3e2aa89aa86887b8581644c910f68b3a60b1a21ed16341943443da2c2982c6887b44dd6058d10f6898ac0b1a21ec963419424c3d92c683264887b2581644c930f62b1aec99221ec56359132c43d8ac6b2264887b158d1650931f62b1a2c99221eb14641163443d52c883284987a95911650931f4cb1a80b2261e9943581644c3d2ac89b287887a55913650d10f4ab1a82b2263e9543585644c7d1ac89b2a8997a35913650931f46b226ca1261e8d63509644cbd1a8eb1ac89978b5954655232f16b2a8caa265e1d6454d6550fb9260bb264887724c1744c910ed4a02eca1261da9405d5424c3b328e98286887655d13750d10ecaa3a62a1a21d3957501544c3a3aaea1aa89873659d3058d10e6c9bac0b1a21cd5764dd634439aace98ac6887354dd6158d10e66b3ac899261ccd63dd5644cb99ac6bb2648873358d7559132e5cb3a80b2261cb947581644c396acea0ac898f2d51d6159131e56b22eca1263cad645d9424c393acea1ac898f2759d4359130e4ea3ac6b2265c9d4758d644c793a8eb1ac89871b5597559232e2eb3aa6b2a87c5d5758d6550f7c30a82264886f8419844c910de8c026ca1a21bd130619434437930683284986f260d0550930dd4a420899221ba54859132c4374a90b2264886e660d4059130dccc1a80aa261b9943601644c372b06a0ac898ee550d8159131dc6c1a8ca1261b71584154344363b08a9acaa1ebc5a10650d10d6cc1ac0b2261ad583585644c759ad09b2a8996ab521644c961d56a42c8992c19ce874d9544cb39b0e9b2a89967360d7650930ce69c287b92c19cd36617744cb35b0ea32a9195f8e497640d10bf0c82c8992217e19055132442fa32683286885f464d0550d10be4c9a0c992217a994419424c2de32c822c68856be554759132ad6ca6eab226556d959c96550e7e33083286884fc6610550d109f3c930eb1a213e598551324427cb27c12ec884f366135509308fbc8b0eb2a871ef9261d644c23df24c3ac68847b66143dc9608f6ca704bb2611ed93e0976443d82c6832648876450e815c043ec8a1b02b8087c8d4758d644cb7864ec1804886f0c8)) else (if j<3 then (0xe30e83286886fc61d0550d10df8c3a08b1a21bf186415434437e30283286886fc6050458d10df8c02eca1a21bf1805d5434437e300ba2c6886fc6016550d10df8c022ca1a21bf180451634437e20cc2a86886fa4198550930df48330899221be79261d634437cb0aba264886f9615644c910df2bb30899221be516611324437b306832a8986f66013655130decc026ca1a21bd930619434437ab0e9b286886f56053650d10dea9bb0ca1a21bd5316194344379b0e9b2a8996f36193250530de6c1acaa1261bcd824d9544cb79a6cc2a84986ee6014655130ddca030caa261bad87519544cb75b04a32a8996eb521644c910dcec1a8caa261b9d43619544c373a86c3282986dd5617550d10dbaac2caa1a21b6d58595424c35f2d0832a8986be5a10650d10d7ab42eca1a21af568595434435ead08b286886bb615644c960d6eb426caa265add684d9544c35bad09b282986af521644c560d3eac2caa1ac19f987419544c33f30e832868867e61d0458d10cfcc02ecaa2619f9805d9434433f300ba2c68867de458759543cfac3a2ca1a219f587451634433eb02bb2868867d6057458d10cfabc2eca1a219f5785d5434433eaf0ba2c68867be598755132cf7c930eb22619ef9261d634433df20c3aa89967b6617559132cf6cb30eaa2659ed9061d544cb3db0e932a89967b619855d132cf6c2a87b92c19ed84dc9315833db04bb2a89967b5e17655132cf6bc2eab22659ed76615424c33daecc22648867761d3655132ceec3a6caa2619dd874d9434433bb06bb2a8986774dd8650d10cdea3b0caa2618fd685d9544c31fad0bb286885fc6416550d10bf4c82caa12617e99059132442fcf24bb286885f965d644c910bf2cbaa8992217e59655132442fcb22b2264885f664d0650d10beac9aeca1a217d5935d543442fab26b2a86885f564d1650d10be6cb2a8992617cd93595424c2f9b26a12c2985ee6510655130bceca26caa26179d944d9414c2df32c822c6885bd6597458d10b7acb228b1a216ed9655132582dbb2c9aac8985b76593458530b6ec9acaa1ac16dd9359131582bef22c2aeca1d7be59855d132af7cab0cba2655ef926017650ebdf24bb2a89857be497650d10af7c92eca0a615ed97595424c2bdb2eb22648857b65543dc960af6ca6e498ac15dd935d943442b7b28bb2a89853fe416759543a7ecb2eab22614fd965d1634427f330832a8984fe6610650d109fbcbb0ca1a213f79661d434427ef2ac3a86884fde558650d109fbca30eb1a213f791619434427eb30bb286884fd6617550d109facc2caa1a213f598459434427df2ec32a8994fbe5987551329f7cab0eb22653ef92619544ca7df20c32a8994fb66176551329f6cc2a8992c13ed98499544ca7bf2ac1ac8984f7e4183595439eecc26caa2612ff95619435825fb30b2a8) else (if j<4 then (0xd943443fa260baa86887f44c17458d10fe8982caa1a21fd13045943443fa2608a2c6887f44193550d10fe49b20899221fc93059132443f920caa264987f24193550930fe483264a0a61fc5365d132443f8a6caa264887f14d9144c910fe28b264a0a61fa946415424c3f5280b2a84987ea501644c910fd4a0284b0a61fa54759132443f4a8eaa264887e9519544c910fd2a0ac899221f9943419544c3f328683282987e650d0458530fcca026caa261f99404d943443f2a8e9b286887e550d1650530fcaa1a2898ac1f95414d943443f1a8caa264987e35193550930fc6a3264a0a61f715059543443ed2a0b2a84987d654d0559130faaa9aeaa1a21f555359543443e9aa6b2a84987ce5414655130f8eaa26aa1ac5f1d544d543583e3aa6a32a8987bc59d0458d10f78b2a08b1a21ef16141163443de2c0ba2c6887bc5816550d10f78b0228b1a21ee960595424c3dd2c0b2264887b959d644c910f72b2ac899221ee56159132443db2c6832a8987b658d0650d10f6cb1a0ca0a61ed963415644c3db2c6822c2987b65813559130f6ab1aeca1a21ed56359543443daac68b286887b55853650530f66b2ac899261ecd644c9614c3d9ac6baac8997b358d6550930f66b1ac899221ecd63509614c3d9ac692ac8997b34d9544c960f669b28498ac1eb964419544c3d72c883282987ae5190458d10f5ab222ca0a61eb5465d163443d6a8c8a2c6887ad505644c560f56b22caa1261ead4655132583d5a8ca12c2987ab519424c560f4eb226caa265e9d644d9544c3d3ac89b286887a75913650530f4ea3268b0a61e9d4359131583cdaacbaac8997975593559130f2ea9acaa1ac1e3d65519544cbc7acaa32a89877c5d97440d10ef8bb22881a21df1755d103443be22cba2068877c419745cd10ef8832e889a21de97641132443bd20cbaa849877a419744c910ef2bb2e899221de57645132443bcaeaba26488779459744c910ef28a6e498ac1dd93741943443bb26e822c6887764c17650d10eec982e8b1a21dd5735d943443baae6baa86887755cd7458d10eea9ba2ca1a21dd53745163443baa62bb286887754c57458d10ee6bb2a899261dcd764d5424c3b9aec99282987734d9755d132ee69b2e899221dcd3550f72583b9a69b9262b076e51d0655130edca02ecaa261dad9551d644cbb5b28baac89976b5d17559132ed6a3ac899221dad465d5424c3b3a8e9b2a89876751d3650d10ecea1aecaa261d9d435d9414c3adaaeb2a849874f55d4655130e7cb3a0ab2261cf967411634439f2c0baac89873e5817458d10e7abb2e8b1a21cf567451634439eac2ba2c68873b59d6550930e76b3ac899221cdd674d5644c39bac6bb2868873758d7559132e6eb1aeab2261cdd635d1614c397ac8bb2a89872f5917650530e5ea32e8b1a21bf190619434437) else (0x84be8497847b845f844e8427840b840583ff83ee83d283b6839a8373834c83258314830382dc82cb82c582bf82a3827c8260825a824982388211820081ef81e981cd81b181a0818481738162815c81568150814a813981288117810680f580e480d380c280b180a0808f807e8062805180097ff87fe77f9f7f837f727f407f2f7f1e7f027efc7eeb7eda7ec97ead7e917e807e6f7e5e7e4d7e3c7e2b7e1a7e097dcc7dbb7d947d6d7d517d357d247d087cf77cdb7cbf7cae7c927c817c707c5f7c597c537c4d7c3c7c207c047bf37bed7be77be17bdb7bd57b987b877b817b657b497b437b327b217b107b0a7af97ae87ae27ad17ac07aaf7a937a8d7a717a557a447a1d7a0c79fb79ea79d979c879c27990797f796e7968794c79257914790e78fd78ec78e678d578cf78c978c378b278ac78a6789578847873786d7867785678457829780d77f177e077cf77c977c377b27796773876b9763a75b0752674a7741d73a9733572e2726e721b71d37180713870c4707c70136faa6f576f046e9b6e486ddf6d6b6cf76c996c3b6bc76b536adf6a606a0269a4693b68f368a0682c67b86765670766b466616619659a651b649c642863eb6382630e62b0624761de618b611760ae60455fe75f895f365ecd5e645dfb5d875d295cc05c575bee5b7a5b065a9d5a3f59cb596258d8586f581157a8575556f7568e561a55c75574550b549753f75378530452bc525e51f551a2512e50c5506750094fb64f634f054ea74e334dbf4d614d034c9a4c524bf44b804b4e4ada4a714a1e49d6495748f948a6484847df4776471846c546a94656462f45d145b54599457d454b452444fd4473443643e3434e42e5427141fd4194414c40c240383fe53f923f133e9f3e573e043d6f3cda3c713c293be13b993aee3ab13a5e39f53981393938ba384637f337ab373736ce3665361d35ca358d353a34dc3468342b33e3337a333232df328c320d3199314630fe30c1307930262fd32f5f2eeb2e6c2e242dc62d682d152ccd2c7a2c1c2b9d2b292aaa2a3629a1290c28a32819274d26ce267b262825e0255624cc244d23ef236522e6225121d2213d20f5206b1ff71f6d1f1a1ea61e1c1dc91d761d391cf11c9e1c1f1bb61b791b311ab21a3319e0198d194518e7187317ff17ac176417111692163f15f7157814f914bc143d13a812f2127e120a1196112210ae103a0fc60f7e0ee90e490dd50d560ce20c790c310bb20b280aa90a2a09ab093708a20823078e070f06900653060005ad053904c5044603c70374032102c3027b02070188011400a00000ff0bb20899221fe17541132443fc22c82264887f8419744c910ff0832a899221fe10645132443fc20ab2264887f44dd0650d10fe89ba0aa1a21fd13741163443fa26c82a86887f44c50650d10fe898a08b1a21fd1305)))) else (if j<8 then (if j<6 then (0xb40160f01602002aa500981201e43343e84d05a00d18a3045e8b81642b4150a103c05c0808dd13a2343e86401501e0240408740cd0fa1341680281301a0260380640ad13a2343e86281301a0240380640ad0fa1341680281301a0260410700cd13a2343e86281301a0240410700cd0fa1341680281301a0260380640ad13a2343e86281301a0240380640ad0fa1341680284690c512a2143a86181e02c040054ca01302403a06387708e09c01a0b81101702a6500800ed13a2143e86708e09c01c0a00e01001ca3643d86d09a0b40140b81101702aa5209c87b0da13416802c1401c02003a06487b0da1341680280a91091322243c86d09a0b40120420648991121e430c0b81101702a44087487d0da13416802c5c028038054ca01001c63744e8850fa18c14e26c4a11102023486689d10a1f43160a00e0152220400710cd13a2143e862c1401c0220400728d21921e42482900581c02a8440800ec1982b44e88d0c503a0540780b8154260400760cd13a2143e86340e0154220400760cc15a2744287d0c58390500700aa1102003b0660ad13a2143e86345389b2300440808d219a1f42282d0058280384600881001c43343e84505a00b0240444388410428940260480888710820870720380608911021c430e29c4d81102023486287d09a0b40140a00e01102003886287d09a0b40140a00e0150200394690c91322243c862c0e01502043c0720cc15a2744687d0c581201e03043884104200702404006087108208400e03c0760cc14624c408730c4010c1982704207c0c301c1360404780e61181f83684d00502214205c0ae13c22c2303f06d09a00b0380400760cc14a2303e86e09c00a02e0544808ec1282303e06e09c00a17a0ec1982e0540880f01702a04344e8850fa18e95f995c795b695799547952b950f94e894cc94b0949f9478945c942a93f893c693aa93999388936c9345931392e192db92ca92a39271924a92399228920c91fb91ea91c3919c918b9164915e91589131912b911a90fe90f890c690aa909990889077903a903490028fe68fd58fc48fbe8fad8f7b8f758f4e8f3d8f218eef8ebd8eac8ea68e8a8e6e8e5d8e418e048df38dd78dd18dcb8dc58db48dae8d9d8d978d868d758d438d3d8d168d108ce98cb78cb18cab8ca58c898c6d8c5c8c4b8c458c298c238c078be08bcf8bc98b978b918b8b8b858b5e8b588b528b2b8af98ad28acc8a9a8a948a628a5c8a4b8a3a8a298a188a0789eb89da89c989c389bd89b789b189a0898f897e8978897289618950891e890d88f188bf88ae889d888c88868880884e881c87ea87d987c887c287b187a0878f877e876d87678761875b874a8744873e8738872787168710870a86ee86e886e286dc86d686d086938661863a860885ec85d085bf85988571853f8523851284f684cf) else (if j<7 then (0x888d018281001ca254428750c30254480650c0124220380620a240808d512a2143a86180900f01821c42082100381011e03984b0820ec1870380544a11302003a86709e10c1f83160700a89402023c07709e10c1f83140480780c10e210410801c0901001821c42082180901140e811010a04808887108208400c2500981202221c420821c0900f01821c42082100382d0360580a814a0f41001281a0050151280404780e61141f83385702501c1360544a01011e03b84b08a0fc18b1700900c01111a030601e0388610a11222043886200780e218c284488810e218802403c06087108208400e0480800c10e210410c0480780c10e210410801c0780e618c284488810e218805c0880b81512904e08c07a0d21241160ac0f81502604443b8690920a40140e41401c1280440800e51b21e424822c5c0a71362500808d50ea1141280281581f02a04c0880e21842843d86508a09401a0f8158150260440710c214a1d42082b02a00d0260440710c21421c42082100483e0720b81101702a04c08887b0ca1141181182103e0760e41982e0540880f01702a04007689d10a1f432429c4d8110202348610a50ea11412802c5e83b219a2744287d0c389402043344e8850fa18702003043884104200605607c0a8130220388610a80f61b02602301f02b02a04c0880e21842b03e04805604c05607c0a0130220388610ac0f81301162500981110f6184208210040bd05607c4a0130220388648790920a401829c4d9180220404690cd0fa11416802c5e82b03e4604a01302203886687d08a0b401a29c4d9180220404690cd0fa11416802c5e82b03e4604a01302223486687d08a0b401a04006087108208400c0ac0f91802804c0880e21842b03e0440460a71360440808d218a1f42682d0050bd05607c4a01302203886287d09a0b40180ec4690c512a2143a861c5389b0220404690c50fa1341680285e82b03e2500981111a43143e84d05a00c17004086289510a1d430e0e40800c112220438861c0748991121e430a04006087108208400c0e40800c112220438861c1581f02804c0880e21842903e04c0458258480660c0128220380640a2412018022038060a0940c81201d234060c0a00e01502003a4690ce13c2383f062c0e01502003986c0c815626c4587b0c580f01c830c498810e618701e03b0518931021cc30e04006087108208400c03c0760cc14624c408730c40270360500780e60ec100148160050390480600880e0192264448790c503901c0308490820e41878700900c01181a03060720400608911021c430e09c0d81401e0390660a91322243c862c1c8100182244408710c381001821c4208210030270360500780ec1982a44c8810f218b0760991201a43004d0881011a03105160900c01101c03050500700901001ca3486687d09a0) else (0x5609c11d0fa1041181d0070360442841001f038854c4487104604b0442841001f038854c4487104604a04407c8888840e008606c0d41101f22221502002202143904407c0c08840e80980120d811820224221038021c2043706c08c1001911081d01300281102103e0710ac8820f20580122d4158228270444288450440361128220380580840a80100f81141382222043a821c1f02203e44444007404383c06c08c1011211001d01100da1088911041e02402a00443c06c08c5082003a42283082302503e8720885081f0384228308230250230440848a50780900a80100d91902d04341e02402a0044390448840fa1c02a44483a02241f23923e41cc1180181782e05a05183904404c0080680cc1922703722283e04805204a07704e0648710210390440708c21542662243c8228981240384610aa1330b21241120f89c82202221d412801c1592402221141280181f03902e0540981182021ec328450458420720880f81811141d01101081c822230a1d434821c1182204322303b0480520480460881091451181e82202502482f05c29c8b11451381d41d02242103e04407e0ac1390ea0880600ac0fc15827211410f04e43842c8568a184107e424821c1da1350e18361640b410c1f20900a8011812810507f010504e43841081f11f304203e43ec08307684d43860f81c82e04405c0a81310e61942282500601202281d02202150a01302404503a0440438360460881082003e22203c86a0800940d00345c02684806a0c01382223406122e01342403506009c1111a03205140a00e01001c63543e86708e09c0142e053c241370600881011b03091700900c01111a03061700a00e0153280400718dd13a2143e86301f02e02e0544a213422a1d42082b02a00c02604443e86108208400e04c0888710820b408801c1d8b804d0900d4180270440808d01858b804d0900d4180270440780c81450b80480600880e018301011ac3244c8890f21870840cc0f01c1364600800ed0fa1041181d00682214207c0e11802b04e08e87d08208c0e8034120180222340638870a609c0922e012018022234060c04808887108208400c04c08887108208400c0d81102103e0720d41802a44c88b0760800a40b003c0901110e210410a2500981202221c420821c5c02684806a0c01382223406122e01342403506009c1111a03205142e012018022234060c0ec5c02684806a0c0138220404680c2c5c02684806a0c01382203c0640a281c80e0182244408710c38b80480600880e01830a71362500808d818624c418730c50240300444680c712e20c3b86241201802223406187b0960ac0122e012018022234060c0e40700c112220438861c0901110e210410a2500981202221c420821c1322403486009a1111a03080380540800e31a83344e88d0fa18a048060))) else (if j<9 then (0x28750820ac0980880f81c23084d0898890e208c0940880f81c23084d08985908208c0940680b81321820940c801c1b01a43205c09c1121820940c80281101f43121c41281900382203e86088d07a00303604407d0c111a09400705649042183504a00606c4ac1101f02a44482183404c00a06c07e0c11110a81061420800f88510860c41281900483e0720880e213422620c3482241d81702643043a86900383e27208843986504a0070768dc0b81382243043a86900483b02e04c8608790ca0070770e40b81342443043c86500483e0720880f81522241cc3202600503b07205c0a81302221cc3284504503e0720880fa1131061a01100f01d81742a04c4398650040360440800fa1531021cc308250050221420800fa1531021cc3082500513c06c08c1001622441cc3202600503c0764dc0b81642a04c0908730ca00b04407c8c08850ea1841181201f03904407c0c08830c80882784dc1b02304006444186404482203f0608888840e303e8720880f911110808706c0881001f11021cc3082503200a0442841001f11021cc3082503200a06c08c10419224221038e0f21b83604608089088404403611041cc3285808a04706c08c1008820e61a800e0880f88820e61a800c08c110218364504420750c00a40b002c118220420800f91411101e4350450258340660c84488830c21502283805204b06c0c84488830c21502283805204a06c22504404204283b07205d0a81321821ec3280241b11a23005d0a81321820ac0a80281f03904487088d07404a04806c4ac9201f4384468220250248360348640c01702643041480240d0170264304128190038360340650c0170264304128190050360560900f91110a81201481241b02b44807c8888500900a40920ec1ca3702e04c86087900403b02e04d0901121821e43100ec0b81321821d434801c1da3906e05c0990c10ea1a40120ec0b8130248448608790ca00907c0e41101f4226200398680448230440848a28840ea1882202600503b0724dc0ba1502621d40100d89682151081d43104404c00907c0e41101f22222103c02902483e04407c0c11111101e43202241e03706c08c1011211081e01481281e0360460800c91211101e43202289e13706c08c1021d20e80940920f81c82203e87083a02502403c46e0d81182022422003c02902503e4720880f91111001e0148124118220420800fa1b22822203c86a08008c06c08c1021922422203c86004482203e8608888880f21801100d01983224e22544286307808906c2250400780920c810e0d81a88980f21902804204402e55a0a20f81582704542482241f2390452840e01542684543c82281101f43004643882900382203e84d08c8810e208707d0e41122102a44483a0260048362560891081f02a4448220260050360442840e11a2300) else (if j<10 then (0x5c09a821093013108a08423404d43882110fa82094102a1c10452082026a1c410684ec4087104223e04481e0108003b0410287104182203ea1c4108081438820e0102808143e808290e0a13041018890e182030b2103908082031121c300003404c81060487041048708003405c0988210104870a0203410120e082e0566264388414025607c8220210162820941026241004102088428841042000ec09c820e41020ee410446809a87904203e05c6264209208100c4482081e4820a41020f241044f81101f20e8085504083b0261000000f01001e0204020481024b410a88404200080c40820c0042a2101068f81101f104200000a1c41040ec0d0408010400806268204003b034103b03c068350a080080440871042000000c9446020c00019085804188911021601080ec0d4820c004c0694248210003405c09c821009040d0405438320819040a849041287054102000000a0815040a87040014102a1c104407d03c0212820205c09840b410b07404228704c102a0810000644b410e07101912d04381c425a08703a02124382c1c1024382a1414340d070644020000287040000a080c8204001442020800000000840f81101f4222a2002e04e438888009c840d1e0170272084857210244005c2478093b02ea08324d21141064680ba87904221f504113b048d017091f02250e1e02041121350e1c3c2201420904141f051e23b8441a3c50e1000487044388208104870810487081021391018204272203464086838704c143e0a32a0f008360e0800032a0e1032a0f008304121c2010f8284c105904d4106a081a0e08104d41040f14104a081078a0829040c2104000002838321c19040a85054102a1c12400c87064102a08150e0a8206422820a41030ca16c2160f813010c45412200c3285b0850fe04c04312f25c1436041982e04487c4a0e0d04052318408050a0a850682028fa19848ee110541c1a0e0c8705428322019120a850541025181722290f2105c040a17426620327704e43865010b844c6410507c12806202504083c504102c5041282041e2820a0f82624142608000120810812082081208230a0800000010ca16b07a0980856080804fb01044ee43840222050b830f8101410381010301032081c040c178261010814385081420507c187905d410684c182e0836050f8304c1021930790b80846080e02040847088247d2124107808102810307c1010f820000307040018203088182e080043604898308e11048da11048da0b84c10146c0800222048b913081101f02a04c08a87104a00807605d0a81302043043d86508a0940164680ba150260408628750820ac0a802c1101f03885509a11b1021ec3284105604c04407c0e21542684543d8510960c41581301d81742a04d0881021821ec3284504583623405d0a81342204086) else (0x3b02e04e410849809a84904203b048d017026a1e410a8f811287904211a02e122b5081017026a083026a082026a1c25040817026a083026a1c2276)))))
def genIndex7 (j : Nat) : Nat := if 4 ≤ j then 0 else (if j<2 then (if j<1 then (0x503a780078ab8ba8780078003a74f800780078007800639c318f4304b078fb7f707e403b780038d13834c236901ff800780078003894f800656628c4780078003c8f3209dc55f80062b0f800780078006360a9ca893a30ab5961f820487083a630266acc408ee877f041f8aa125b280c78004006ab45f8003a641ac9e229780078003087693df87a2a273861a355720678003860b89530007800780a433c78007800780048818278f1b27800610b800178001aaf7800000ad394809440212002b361b87c38689b0aa9c078550cc914622288fb8bf8000a94ec5e5b93319678007800683ac174d07f7800780020c2c18690a57800780078007d9ef36fb98df8002093ca7a7800187752cb8835fa5dd247e94280be2822b2653a3a780028ba681d780078006b7db873f80029718061484322ab199cf8ce78007800780078002a0b59b0922f502af8005b99202578007800607ae25f7800780009d5780078007800780000570293b49e185b7800780078007800328ca29778006013f1400361600e7800780078007800100863aad2a92108a904987bbc4778004859aa06c305c084291a78006a723187618d789b02a6986a21b45136f800427add5ab130715cf80010b8780062ccf8001d71f8005889d8a0f80078002388f228d19f780078003c43f800780078004a04005eb968e2a0802bc0858a70390f41b8b0427800780001c10a96a2ad1a76932f780018d1f28da8b178007800501e3242336578006843c1807800496a524e78007b5df8005347f80068b7780078001019f8001211c3027800780043982b0b0a4d5b2ae1815251fa48f80021628030a4b9ea504a38208f909d10ac248ab026f8003846807b780049436d4278007800688a78002b1f1150b298901db20a393ae23b7800710154d50a7c0875f80078005182705e7800780020b7f82f9883f1aef8007ab27463a008f8005244e015619e90ae0b6cf8007430227532aaca8778007120f800484af8007800624ec074f8003082f8ad3862c9777800084990c0628ef983595b707342d87800780028178b7059abd1aaf8000b11a176ab3ae1d0e0b0683ff800485cf8007800150c20601021c002460000002001022c0ca1c00049820a1010502042880420a101cc8488240020d32000032e0878004084120e0c1000c082800000b016c00785041038000004120c5c50400125000000007007000202240086a34486720010006040171a084812400180001c18008187880804786080410306541084e04080001088306080000450080001c104080409c008c6800600000003830200144800a00000000800000c400300007050a00c800018004021c0060004089003800208101060a1c48f121c4800a40000000c50a000020002141000630000240030300086820218b8104301021600080120c000) else (0x957800780078000148bdd458c7f80078007800388879ae1556780058a5f800447fe09978007800381ef80038208866bc3e38d6f800295e8869508bf8005179f8007800735c7800796cf800780078004aa0780078456a8952a33056c20d780078007800428f50bff800394ef367cb9478000a03cb9efa8e03b5226b031ffac6882a5aa7303bd0bcd8a6a1ad084599d7f8007a29c46411840c5e9035289f39377800481ac24c780078002a679049503178007800780028a1f8007800780078005a36289d89aff8004812ba9c4091d567a0d4f0d260910038c319e9d2625efbbf097870d0f8001866780078000aae780078007800753272357c6e78007800780050c178001d95780012d4a370c81a7863f80010801b42fa6f0a8a4383f8002a8d5887f49870535bd4e2b3182df44bb896f0a802901956326c28197b6d68222013598bec94a014b0ccb2bad0b35bcdf80078007800780008034082308178003aa57800018e39cfb2c1425778006b89106568d409baf36ada63d84139d6c3a7f8006493f143f83878000a0e9074149313394080d14bf800726ff80068286277bd4bf193e19a886c2ac4a96328a7a8bef8005a59f8006222f8007bc6f80078007800780078006976780050621c82780078007800629d62ce780024a27800780021d47800780068b61abe508c697af800681658adab6f78007800780051adb26ae9b3a280d8ac80721888f0a16138f8002b44f800103e58c5e1bea0a40007f8007800780051083369f4427800780070a9f80072711a54ac32f80054941955f8006b3f12774acfa0325052d04a7800133ec8cae060780070549869c81cb273d0187d8ab594d848f800780078007867f824f800780043aa78003884b1957800687978007800509c60b5d175612a780063737840c3577aa478006977d85d3047f8005247289668a07183f800780078007800515a106378003ac8f80011af409310d378004aacf8007800702f31cd4a19a97fa5a212b84288080b69b1f8001072f1d5d93c442a780069d67212b00478005bcf4295f8003851c8054014029ce06bc890906ab2a4ed62b8d5f82e780052a9dad1780078000070299d29c778003825f8007800017222934057d139d839f80053b6340f504ef800486ee09cd8c0816f5261780030b4a2b179031054317a008e08067800536b90cdd59419477800596269bc0811f8003343827b78004227f80078002a45f800780023a8837e3897889bf8000850f8002ad4780078007800401278003197901b7a8b68365b72801c30901a9088a8ab084824509770d3ac7ad0168023d851308d780010aeeabeea5e089278001543f8c91a0af8000010fa02818c780048cf2892ba70f80003662a7d493e114fc388086d7800780078001858816e40b28aaefa4cf800782ed058780078007800780078)) else (if j<3 then (0xcb1302e03cf809ba8ff19923d5a02b616f8031f8004bc453927109f8000023780022aa286e79c5c8989a0df8001ac95a4f78007800006b0bc5f80078000c455818922ff8004a9a5ab478002d417800694d48757800327669937800218ad907e08b4990f8007800780064c179484064f800236978007800704df0bf60d2d03c7800780000ca7800582ce187f80018593ccf68af481078007800429af8002b9cf800780051c1f8000b99aa31f8b1d06478004ab678004a087800525350a2f80068bd5a46727cf800780078005b9df800143af800780053d400177181939bf80029947800205aa479c0857a684852046941a17800024f82a8daca480731901338f800502c395ff800780031924ac5780078007800780078005844e98c80a778bc78002c80f80078007800227878006886c09ec3898441d8300bd541b078007800780018c1f8003260f8007800402d78007800183f0373d0a3204bf800288abac3f80078007800106878005071f800422adad2780010c8d027f2550d457800780059d131789a515934f8007800180ef800780078001895a2c8780078004ab9780041bbc16b6089215f19cf484e4299004c78007800517470b3f37ca0d87800780005626aa830b8f87ffabdf800087e99ab78007800418ef8002d2b50a25b4660d0032978007800780078000127a08f780003cc72446253f8007800439af8021040185bf80032b72350f800286df86778007800780068cc214f78002899823bf8002a9d996ef800580dd43b70397001e00f78006283780078000bd678004b29ebb4f800780078000b72738a10a678000a807800105fe941c8b278001879f8000a39f8007800783da9be7800780078006a04a0c3899858cff800384b78007800780078007800780078007853f80078006bcbe29878003d9bf800007d42ade042f8007ad6b827110d680cb0d5285c12c2f800780078000aa58a7478007a79929ff80078007a68f80078007800120c78003c92a800e100c19df16c04b3d96d4b06004d4a58db6010cea27189cef34478001368f3c06011785f413cf8002bd2ba61a84fd844385de46ceba9422a4a8c79c41b041dd49015f80044c20034692701c9620238c6b0b0f800523c7bccf8002083515df3d7f8007800601f08b6d0a9033b907cb0bb6050586fec40780039355d50c32e50d7f8007800780070c9f800094e780078007800784f72cb5b71780070c878002003f80039d1a13291b1780078006d9e780078001928e036da5978004180e4ca82b8f80028aad8a4f80063a0b8b9e27978000c8c98b51972f80003d0218ffc81ad9f78005b22bbd6e8a3f8007800289af8005004fc28f9ac780074322b3d7800780078006a05f80048561a42f8000306b926f800500ff8000975d954c46d59910086680d02867800780078003d92f80014) else (0x384618b478006901f80041220942780078005275f80078005037f80078001a5a1a94780078001a5cf84c8ab3f8007163cdb512c1f032d9296829f80030c3780014c1923f48097800780078006267707ddc86c9327800484878005d8c90bd80787800337978001191f80018afa2d76450ab98b3cd780078007a0c80659b0df800780062543028f8007800780060bbc120203ef80078004871780011c27b28780009506303d1867800684778005a65bacd90d67b9a62abf80062c67800706f51417173015bf800725ff800580bf8007800780058cd5114e3500ac783c2282978000ac58a35aa72c0377800596919a622a7f8002aa650c76805f80022b6c86cd25218baf80078003bbcf80078007800780020c56900683d326a7800780041ac946ef800780005bff8007800291878007800308cf8007800780078007800189e7acef800409a7800715e7800780050cb989ff80079c0a055e81bea66eab7f8000a99d2667800780079a18289f80078007800780060761821f80078007800780008d770c4f8b94833f800423fd8986252f800780010c278001287f80078002297f8005246f99c48330a3e9b812913d43a485a48c6799a1a58708de212187698)))
def genData8 (j : Nat) : Nat := if 23 ≤ j then 0 else (if j<11 then (if j<5 then (if j<2 then (if j<1 then (0x5819c0329f5819c0109f5811db209f5811da209f5811d9209f5811d8209f5811ce209f5811cc209f5811c9609f5811c1629f5811c1329f5809c4639f5809c4629f5809c4439f487459219f487459109f48744d109f487449109ef878cb109ef874cb109ef87484219ef87480209ef855d2329ef855d1329ef835cb109ef825da309ef825d9309ef825d9209ef825d9109ef825c3639ef825c3619ee87c99209ee878c9609ee87552329ee87551329ee874c9609ee82ddb109ee82dcf109ee82dc1319ee829cf109ee829ce109ee829cd109ee829cc109ee829c6609ee829c6309ee829c4109ee821db109ee821da109ee821d9109ee821d8219ee821d8209ee821d8109ee821cf109ee821ce109ee821cd209ee821cd109ee821cc219ee821cc209ee821cc109ed87c8c219ed87c8c209ed878cb109ed87898209ed87552329ed87551329ed874cb109ed87098209ed85dd2329ed85dd1329ed83dc9609ed839cb109ed831c9609ed82ddb109ed82dcf109ed82dc1319ed829cf109ed829ce109ed829cd219ed829cd209ed829cd109ed829cc109ed829c6609ed829c6309ed829c4109ed825cc209ed821db109ed821da109ed821d9109ed821d8109ed821cf109ed821ce109ed821cd109ed821cc109ec878c9609ec874c9609ec87499219ec87499209ec8748d219ec8748d209ec825da309ec825d9309ec825d9109ec825c3639ec825c3619df874c8329df874c4319df874c0309de83dd8209de831db219de831db209de831db109de831da219de831da209de831da109de831d9219de831d9209de831d9109de831d8219de831d8209de831d8109de831cc209de831ca109de831c9609de831c8109de831c1629dd879cc209dd83dd8209dd831db219dd831db209dd831db109dd831da219dd831da209dd831da109dd831d9219dd831d9209dd831d9109dd831d8219dd831d8209dd831d8109dd831ca109dd831c9609dd831c8109dd831c1629be84dcc209be841cf109be841ce219be841ce209be841ce109be841cd109be841cc219be841cc209be841cc109be841c1329bd84dcc209bd841cf109bd841ce219bd841ce209bd841ce109bd841cd109bd841cc219bd841cc209bd841cc109bd841c1328ff87588628ff87584618ff87580608fe86dcc208fe861d8208fe861cf108fe861ce218fe861ce208fe861ce108fe861cd108fe861cc218fe861cc208fe861cc108fe861ca108fe861c8108fe861c1328fd879d8208fd86dcc208fd861cf108fd861ce218fd861ce208fd861ce108fd861cd108fd861cc218fd861cc208fd861cc108fd861ca108fd861c8108fd861c1325f687dc1101fd8784010fc1304c910d99435c043d95435c443d1d435d443c9d435d843be282dc110be08241910bd18300910af186009109cd831c96099f8750c43) else (0x241b10be48241910bd987cc230bd98300a10bd98300910bd6831db10bd6831d910bd68318b10bd68318910bd68305b10bd68305910bd68301b10bd68301910bd68300b10bd68300910bd587cc631bd5831db10bd5831d910bd58318b10bd58318910bd58305b10bd58305910bd58301b10bd58301910bd58300b10bd58300910bcf844c930bcf835d932bcf835d132bce87cd932bce874d932bce831c132bce82cd932bcd87cca32bcd86dcd32bcd83dda32bcd83dd232bcd8390930bcd838c930bcd8350930bcd831c960bcd8309a20bcd8309820bcd82cd930bcd82cd130bcd80dcd32bcd80cd932bb6841cf10bb6841cd10bb68418f10bb68418d10bb68404f10bb68404d10bb68400f10bb68400d10bb5841cf10bb5841cd10bb58418f10bb58418d10bb58404f10bb58404d10bb58400f10bb58400d10bae841c232bae841c132bad841c232bad841c132b768510f10b768510d10b758510f10b758510d10af987d8260af98600a10af98600910af6861cf10af6861cd10af68610f10af68610d10af68604f10af68604d10af68600f10af68600d10af68600b10af68600910af587d8661af5861cf10af5861cd10af58610f10af58610d10af58604f10af58604d10af58600f10af58600d10af58600b10af58600910aee861c232aee861c132aed87d8a62aed861c232aed861c1329fb87480209fb87440109fa87809109fa80dda219fa80dce219fa80dc8109fa809c6629fa809c6329fa801db219fa801da219fa801d9219fa801d8219fa801d8209fa801d8109fa801ce219fa801cc219fa801cc109f980dda219f980dce219f9809c6629f9809c6329f9801db219f9801da219f9801d9219f9801d8219f9801ce219f9801cc219f887419209f887419109f88740d109f787484219f787440109f7805c4639f7805c4629f7805c4439f687c19109f687c0d109f687c09109f687859109f68784d109f687849109f68718f109f68718d109f68718b109f687189109f68710f109f68710d109f687019109f68700d109f687009109f681dda309f681dda209f681dd8209f681dd8109f681dd2309f681dce209f681dcc209f681dcc109f681dc8109f6819c3639f6819c3629f6819c3329f6819c2639f6819c2629f6819c2439f6819c2329f6819c0639f6819c0629f6819c0439f6819c0329f6811db209f6811da209f6811d9209f6811d8219f6811d8209f6811d8109f6811ce209f6811cc209f6811cc109f6811c9609f6811c8109f6811c1629f6811c1329f58718f109f58718d109f58718b109f587189109f58710f109f58710d109f581dda309f581dda209f581dd8209f581dd2309f581dce209f581dcc209f5819c3639f5819c3629f5819c3329f5819c2639f5819c2629f5819c2439f5819c2329f5819c0639f5819c0629f5819c0439f)) else (if j<3 then (0xd10bf28780910bf28741910bf28740d10bf28700910bf282dc110bf282c1910bf282c0d10bf28280910bf28200910bf281c1a10bf281c1910bf281c0e10bf281c0d10bf28100a10bf28100910bf280d8d10bf280d8910bf280cc910bf280c5b10bf280c4f10bf280c4b10bf280c4910bf28098d10bf28090d10bf28085910bf28084d10bf28058d10bf28050d10bf28018f10bf28018d10bf28018b10bf28018910bf28010f10bf28010d10bf2800c910bf28005b10bf28005910bf28004f10bf28004d10bf28004b10bf28001910bf28000d10bf187c4210bf186dc110bf186c0d10bf18680910bf18600910bf184c0d10bf183dc110bf183c1910bf18380910bf18300910bf181c1a30bf181c1930bf181c1130bf18188020bf180ddb10bf180dcf10bf180dcb10bf180d8d10bf180d8910bf180cc910bf1809d910bf1809cd10bf1809c910bf18098d10bf18090d10bf18088421bf18081910bf18080d10bf18058d10bf18050d10bf1801db10bf1801cf10bf1801cb10bf18018f10bf18018d10bf18018b10bf18018910bf18010f10bf18010d10bf1800c910bf08780910bf08741910bf08740d10bf08241910bf08240d10bf08098910bf0808c910bf08058910bf0804c910bf08044910beb8048e20beb8048620bea82c4210bea82c4110bea82c1a20bea80c9b20bea80c8f20bea809c632bea809c532bea8088521be987c8220be9809c632be9809c532be98089a20be98009a20be98009820be88241a20be88241a10be88241910be7878cb10be7874cb10be7848cb10be7848c910be7844cb10be7844c910be7835cb10be7825d910be78241b10be78241910be78148e21be682ddb10be682dcf10be682dc110be682c5a21be6829cf10be6829cd10be68298f10be68298d10be68290f10be68290d10be68284f10be68284d10be68280f10be68280d10be6821db10be6821d910be6821cf10be6821cd10be68218f10be68218d10be68210f10be68210d10be6820c910be68205b10be68205910be68204f10be68204d10be68201b10be68201910be68200f10be68200d10be681c9b21be681c8f21be6819c232be6819c132be6811c232be6811c132be587c8621be5878cb10be5874cb10be5848cb10be5848c910be5844cb10be5844c910be5839cb10be5838c910be582ddb10be582dcf10be582dc110be5829cf10be5829cd10be58298f10be58298d10be58290f10be58290d10be58284f10be58284d10be58280f10be58280d10be5821db10be5821d910be5821cf10be5821cd10be58218f10be58218d10be58210f10be58210d10be58205b10be58205910be58204f10be58204d10be58201b10be58201910be58200f10be58200d10be5819c232be5819c132be5811c232be5811c132be58109a20be58109820be4825d910be48) else (if j<4 then (0x20df3045c630df287c1910df287c0d10df28700910df2819c063df2819c062df2819c043df2815c221df2815c063df2815c062df2815c061df2815c043df2815c031df2809c660df2809c630df2809c420df187c4210df1819c063df1819c062df1819c043df1815c063df1815c062df1815c043df1165c221df1065c630df1065c620deb709c232deb709c132deb2788020deb239c221deb235c221deb219c221dea2780910de987c8220de9801c960de9239c221de9235c221de7875cb10de7765cb10de7729cb10de7729c910de7719c632de7719c532de727c4b10de72788421de72744b10de7239c620de7239c420de7235c620de7235c420de717c8620de717c8420de71748420de7165cb10de6829c660de6829c630de6829c410de6819cb10de6811c960de6718c810de6714c810de6429c630de6425c630de6329c660de6329c630de6325c660de6325c630de62784910de587c8621de5829c660de5829c630de5829c410de5811c960de5765cb10de5429c630de5425c630de5329c660de5329c630de5325c660de5325c630de52784b10de5239c620de5239c420de5235c620de5235c420de5165cb10de4815cb10ddb37c0e10dd7739cf10dd7739cd10dd737c4f10dd6739c420dd6735c420dd63784d10dd5739c420dd5735c420dd5731cf10dd5731cd10dd53704f10dd43744d10dcf874cb30dcf835d132dcf764c930dcf37c8f21dcf37c8f20dcf37c8c21dcf37c8c20dcf374ca10dcf374c810dcf3748e20dcf3748c20dcf274cb30dcf274c832dcf205cc20dce831c960dce829cc20dce825cc20dce3748f20dce3748d21dce3748d20dce265cc20dcd831c960dcd764c930dcd73c8420dcd7348420dcd37c8f21dcd37c8f20dcd37c8c21dcd37c8c20dcd374ca60dcd374ca10dcd374c810dcd3748e21dcd3748e20dcd3748c20dcd36dd132dcd305c830dcd205cc20dcc265cc20daf845d232dae74c8c20dae7448c20dad74c8c20dad7448c20dad4759232dad4759132dad4750a30d9e749cc20d9e745cc20d9d745cc20d9d435c443d9d435c043d9d315d031d9d305d030cfb67c1a20cfb67c1a10cfa205d820cf9625c062cf9205d820cf86741910cf7769db10cf7769d910cf767c5b10cf767c5a21cf6769c420cf6765c420cf66785910cf5769c420cf5765c420cef67c9b21cef67c9b20cef205d820cee76c8c20cee7648c20ced76c8c20ced76c8420ced7648c20ced7648420ced6789a20ced6789820ced6709820ced605c860ced205d820cec825d820cec27d8960cde769cc20cde765cc20cdd769cc20cdd765cc20cdd615cc61cdd605cc60cdd315d831cdd305d830bf38640d10bf38440d10bf38341910bf38098910bf3808c910bf3805d910bf3805cd10bf3805c910bf38058910bf3804c910bf287c1910bf287c) else (0xedd3650d60edd364c560df97640d10df97440d10df9065d130df9065cd10df5765cd10df57644d10df5745cd10df57444d10df5165d131df5165cd10def7559132def724c560dee7259543ded865d132ded855d132ded765d132ded7650931ded7650930ded764c910ded755d132ded7559232ded7559132ded7550930ded744c910ded43dc960ded265d132ddd764d131ddd764d130ddd3758d10ddd3750d10dbd4759132dbd4759131dbd4759130dbd4755130d7d5759543cfd6759543cfd6759131cfd6759130cfd6758d10bf98059130bf98058d10bf98055130bf98050d10bf58758d10bf58750d10bf58650f10bf58650d10bf58550d10bf58159131bf58158d10bf58150d10bed8759132bed8755132bed8655232bed8655132bed8550930bed844c961bed844c960bed844c910bed8259132bed8255132bdd8359543bdd8359131bdd8359130bdd8355130afd8650d61afd8650d609ff855d9439ff825d9439ff815d9439ff805d9439fd87595439fd87591329fd87591319fd87591309fd8758d109fd87551329fd87551309fd8750d10fe38241910fe3808c910fe3804c910fe3708c910fe3704c910fe32700910fe3219c221fe3215c221fe32100910fe3209c620fe32098910fe3208c910fe3205c620fe32058910fe3204c910fe3108ca10fe3104ca10fe3068c910fe3064c910fe3048c910fe3044c910fe30280b10fe30280910fe282dc110fe282c4210fe28200910fe2308c910fe2304c910fe22780910fe182dc110fe182c4210fe1308c910fe1304c910fe12700910fe12100910fe1068c910fe1064c910fe1048c910fe1044c910fe10200910fe08241910fe0808c910fe0804c910fe02780910fe020d8910fe0208c910fe0204c910fe02018910fd38340d10fd3309c630fd3305c630fd30380f10fd30380d10fd28300910fd23740d10fd18300910fd130cc910fd13098d10fd13090d10fd13058d10fd13050d10fd1304c910fd03740d10fcb804c930fcb064c930fcb044c930fc9304ca10fc9304c910fc9064c930fc8804c930fc7834cb10fc7834c910fc7364cb10fc7364c910fc7328cb10fc7328c910fc7304cb10fc7304c910fc5364cb10fc5364c910fc5304cb10fc5304c910fa94050930f994341130f974390f10f974390d10f954345131f954310f10f954310d10f1d544d543ef38641910ef3609c660ef3605c660ef30681b10ef30681910ef28600910ef26741910ef18600910ef160d8d10ef160d8910ef16058d10ef16058910ef10601b10ef06741910eeb6241a20ee96241920ee76298b10ee76298910ed96341930ed76398f10ed76398d10ed56345931ece674d932ecd6359132ecd364c961ecd364c960e9d644d943df3215c221df3205c620df31784010df31744010df3165c221df3065c630df3065c6)))) else (if j<8 then (if j<6 then (0x3d201e560f0e077b03b8c1d9b0eb8074d839f81cc70e530721438d21c480e138701837ca1bc40dd186e1c36cc1b450d9206be4359c1a8a0d2d0684433a419840caa0642c318e188d0c1f85fd82f8217870b9f05c4c2dd016bd0b49059b02c7815f30ad5055ac2a76151a0a7c853742978149b0a3d05178287a140309e204e6426e61348099104ba0255c1274091d0483c23d211c308ce845a022701108086c042a020f01048080c03fb41f840f9207b103cc81e220ed7074e8398c1c520df406df836781afa0d5c069d8346819f20cd8065e0328018fe0c5e061e8305c17a60bad05b482ce416260aed056382a8415000a5a051a0283813b209a404c1825881282092004820238c118408a10431020f0102c07eb03db01e540ede0749039181bf40db806b60348019a80c6005f602de0161c0aa405310288013bc099c04b20248811c0089e0429020180f2406ec0323016f80abc04fe024f010f806cc02b600f40046800c00000ff90655130ff90650d10ff90650530ff90559130ff90458d10ff90458530ff57650d10ff57550d10ff57458d10ff56550d10ff51650d10ff51650530ff51458d10ff5144c560fed7655132fed7559132fed6550930fed644c910fed544c960fed4258530fed424c560fed2655132fed2559132fdd3655132fdd3655130fdd3650d10fdd3650530fdd3559130fdd3550d62fdd3550d60fdd3458530fdd344c560fbd4655132fbd4655130fbd4650530efd6559132efd6559130efd6550d60efd6458d10efd6458530efd644c560dfd855d943dfd825d943dfd815d943dfd805d943dfd7655132dfd7655130dfd7650d10dfd7650530dfd7559132dfd7559130dfd7458d10dfd7458530bfd8655132bfd8655130bfd8650d10bfd8650530bfd8550d62bfd8550d60bfd844c560ff17640d10ff17440d10ff11640d10ff11440d10ff1065cd10ff10650d10ff10644d10ff10550d10ff10458d10fe90650930fe9064c910fe90550930fe9044c910fe5764c910fe5744c910fe5644cb10fe5644c910fe5544c910fe51650931fe5164c910fe5144c910fd93058d10fd93050d10fd9064d130fd53758d10fd53750d10fd53650f10fd53650d10fd53550d10fd53158d10fd53150d10fd5164d131fcd644c930fcd544c930fcd365d132fcd3655132fcd3650931fcd3650930fcd364c910fcd3550930fcd3258530fcd3250530fb94059130fb94055130fb54159131fad4759132fad4655232fad4655132fad4650931fad4650930fad4259132f9d4359131f9d4359130f9d4355130f9d4350530f5d5359543ef96059130ef96058d10ef56758d10ef56458f10ef56458d10ef56159131ef56158d10eed6559232eed6559132eed644c961eed644c960edd6359543edd6359132edd6359131edd6359130edd6358530edd3650d61) else (if j<7 then (0xf341f91cfc4c7e003ee09f5f4fa7c7d093e629f218f8b67c263dfb1ef2cf7367b5c3d9b1ec04f5987a973d389e92cf44079fa3cea1e67cf2d479213c761e2dcf0be78203bf31de10ee8077013b611da70ecba761e3af21d680eab875183a791d2e0e8fc743a3a001cef0e722735239849cb78e5667274391a9c800e38c718738a41c488e1f870b338351c0d4dff66fcb37cd9bd98de586efc376b1baacdd0a6e5a37101b7e8dba86da9369c1b380d8fc6bfe35da9adb0d6466adf35439a948d41269c034cd1a594d256690034631a26cd0ea684f341499fbccf74678a33b219cd0cdfe66bb333e1996ccc74661432f999720cb44657732ab194acca0a64d0325799238c8a8641a31ed98e70c6ba631e317498a94c4d66236310598758c338615d308f18340c14a607a301b17fb4bf845f972fb397cb4bde65eb42f3a9789cbbee5dbd2ebc974d4b9ec5cc12e2a96fb8b7545b702d9b16ba0b5665a832d2e9688cb3d259b42cbf9653cb24858f92c67162b4b118586b2c2516068afd457ba2bc515d90ae86571d2b7e15b58ad6a568f2b3715920ac1c55cf2ac81551caa1054c42a4c95154a80e53c329bf94cc4a5da529f2935148d4a3f651b728c614570a26c51062870142c0a10a5055281513fd49fa84fb327c913dc49ea04f25278213b649d704e9227389392c9c544e0426f1936f49af24d302678932b4990e4c5c261112fa097524b8325ac12c6495d24ab925421293c943e49ea24dd126149296490c2473123149148487e2429920c8901847eb23e291e688ed4472b236711a008c96460c22ee116888af84510226d9128488b0442821f210df486a44322217910b0884fc424e21141080883b841ac20c31056c826a410a207490320814e407c202d900d480283fee1fda0fdc07e583ee31f5e8fa347cd83e411f0b0f7ac7b583d861eb00f4e87a143ce41e5c8f24c78d03c2e1df78ef2477503b871db30ecec76343af41d698eab475043a521d098e73c7352396a1c930e39c7150386e1c1a0dfe86fb2379a1bad8dcd46e2836e91b640da9c6d0c36651b220d88c6bdc35b41ab80d4b06a1634ea1a648d2a0690e34661a228d090680633c419cc8cde066a43331197b8cb086538327b192d0c88063d631bb18c58c580625630fb186d0c2e4611c305918120bfbc5f742f8a17aa8bc805dd62eca17430b96c5c602df616db8b5f45a7c2d09166c8b29058e82c4e16168b03057d62bca15d48ae2056ce2b4615860ab9855582a7215288a898540029d514da0a62452a8291f14750a2d450f62846140389f844f76278613a109c344d92268f132f898944bf425cf12d7096344ae22550129789438499e2490122b0909847f623cb11d008dfc46bc2329117508a7044e2224611088875c4330214a108a882cc40f22044101187f903f2c1f520f8707b28) else (0x630e306717cb8bb1c5c8e2d27162b8acdc542e28a713eb89adc4a8e2387110b883dc3fae1d770ddb867dc2fce16770a0b8495c21ce0f7706b382fdc15ae0a07044b81c9c0c0e04e701438045bfb8dfa76fb437c91bddedeb06f38b78b5bbdcddb46eb8374c5b9d0dca96e3537071b79cdb806da0b6bcdb540da6b6d18b6819b3c0d9ba6cc536569b25ed8ff6c6536269b0a2d8036bdab5dd9ae8cd71b6b6bb5a9dacc6d61a6af7b56fdab1ed54b6a88b5371a926d44f6a00b4f45a74cd37b69a5b4c95a5ead2b66945b4959a442d1ec68d9345f5a29ad113686f342e1a0e8d044680cb3fb99f7ccf9367b433ce19e06ced8675433a099ca4ce2c66fbb371d9b2ecd4e668f333559936cc61661132f79973ecb5b658e32b39950aca4164fc326f992eac940648832395916ac86c641bb201d8faec7a763bbb1cf58e10c6d86354319918c5ec5e662ddb16418aacc51c626eb12a188dcc42f61f830e8986bcc31f616b30a218474c1f160d430541824ac0f560653026980cac0355ffdafedd7ef0bf3e5f822fb157d16be565f132f74d7b32bd645e9a2f3fd798abc815e19aeff977b0bbad5dbc2ed49763abae85d5eae96d742eb9d85cc7ae5557222b8d75c49ae1b57084b8175bf12def16f22b7575b98adc2d6d98b6a15b38ad8c96bf0b5aa5ab32d49d69c6b4b85a262d0356792b3a859c12cd0d65feb2d9594fac9f964bab23c590dac785634eb18158ab2c4ad6200b0b7583eac0d1601cafcf57c82bd455e24aed85742ab9195c0eadc356cc2b58d5a7aad175673ab2b55896abf855da2adc15644aad45559aaa215474aa1954f72a6a952e0a94f54972a43551d8a8b2543eaa15d5030a7ed53d4a9cf54e2ea6f15360a99554c5ea60952db296554ad4a5085269a923d4864a3df51cda8d85464ea3065163a8a3544b0a21e50f4a86bd42f4a154508fa83bd4174a0945039a81354058a00b4ff527f113f3c9f734f9a27be93d949e904f32a78e93c1e9d994ea0a734139229c4d4e1626fb537529b834daea6c7935f09aaa4d30a688933d099c24cce26575323298f34c692624d30a898154be8a5e492eb097234b7225aa92ce096364b00a571d2b1a954e4a82a5341292c945c4a18a4fdd27a293ab49b624c8d25b4929b492e247992344915e488d243a9214c9071481923fa51f4a8f5c478c23a891cc68e424710a38011bbe8daa46baa35651a668d0d4673a32f1192c8c704627a305517c08bbf45cf22dcd16908b184571a2acd15068a5845192283113a489a744b6a24cd11f288bf4442a21050ff087c343c221d290e2086d14349219390c1485c142bc214bd09d68498423921109082483d841cf20d69062c82cd413aa08b103d081b840c1a0575025a80fd406ba02c50120806f4024a008cffc87fbe3fce9fdf0feb67f3a3f829fb40fd687e8e3))) else (if j<9 then (0x6014439084110030480c0220711a06014c3b08c130058500e0204781c46a0f83308c130058480c0220711a05814c3b08c130058500e020071184520f83308c130058480c022068180510e421044014120300881a0601544d1043d0c501c069124410e430c0701a449104390c3018059124410e430c06016449104390c3018051124410e430c06014449104390c3020079124410e430c071124410e430a061124410e430a06016449104390c3018051124410e430c05814449104390c30480c0220711a060143870140380a9280811e0711b84e1083e0c68480c0220711a058143870140380a9220801c4611584e1083e0c6848068180550f42104c0d0048180590e42104c090038180590e42104c090038180510e42104c090038180510e42104c090038184390841302400c060164390841302400e060144390841302400e058144390841302400e14020071184560f82204c0e0050480c022068180550f42105401406016439084110030180590e42104400c06014439084110030180510e42104400c0610e42104400a06016439084110030180510e42104400c05814439084110030500e13008820071184560f8220580180781c068120400e030e07818058120400e030e1c81c06014048100380c40480c01a0601443b0d42505401406014449104390c30180590ec31084110038180590ec31084110038180510ec31084110038180510ec310841100381843b0c42104400c0601643b0c42104400e0601443b0c42104400e0581443b0c42104400e120300881c4681805312c430ec316120300881c4681605312c430ec316140380801c4611483b0d826058016120300881a06014449104390c50480c022068180510f42505401406016439084110030180590e42104400c06014439084110030180510e42104400c0610e42104400a06016439084110030180510e42104400c05814439084110030480c0220711a0601438480c0220711a0581438500e0220801c4611483e098160058480c0220701605312c430ec330ac2306c1302c020120300881c05814c4b10c3b0cc2b08c1b04c0b00807c170561103e0b82a098224390841100682c0a828098240880e02004482c0a828098240880e02004482c0a828098240880e02004482c0a828098240880e020044888200781d8721b862160501304a100380d0320a8260902007018a8765c06617054140440f0380b82a0801d44d1143d0c898a6097a1d970180565384c1203e4d8340c128098220811a0628629825e8765c0601594e130480f9360d0304a0260882046818a07a1d0721985c150501103c0e02e0a820076138420f83240b02a0a02609022038080113cb3ee58372b8b9569ca86e5317288393bdc9a6e4ad7246391e9c8bce4477215b903dc7e6e3d771d638e69c6fce36271a338cbdc) else (if j<10 then (0xa60f0250701503801a230841d87315c3f09c2303e0d42505401a128320901e8701805d134450f4316128320901e8701805d0f4250540161503c090208791d0660f8260580160801e874190590e421044012074190510e42104400e0821e874184390841100401d064170510e421044010130340981c06117056138460f8316130340901c061170560f82605801612c480cc30094220701805c145018059124410e430c06014449104390c3018449104390c2818059124410e430c06014449104390c3016051124410e430c06016439084110030180510e42104400c0721a43908411003018439084110028180590e42104400c06014439084110030160510e42104400c0701a862164390841100401c06a188510e4210440101d0520e8240801e0721885d0f42505401a1d0721c218851124410e43121a0661904e0f03a0e03783c0941c0540e00706c1905a10c410fe0f025070150380181e0581002c0a8260942207a1885d0f42505401e0781c06a18851124410e4312228521404e0801e0701b83a08c1c0540e00705e1705a0b82c0a82983a08c1c0540e00687c1ca568fa2688a0f83308c13005878160400a928098248881d06416c3b08c1300785c1102e0a9280801d84e1083e0cc2304c01c128320901e0601744d1143d0c506e128320901e0601743d09415005878160400b02a09825088210660f82605801c09023064164390841100402408c190510e421044010098240801e43908411004026088200710e421044010090230610e42104400e09023064170510e4210440121b84c0d0260811e0701845c1584e1183e0c707613034090204781c061170560f82605801c1b84b120330c0250881e0701805c1460260881b0641443908411004818059124410e430c06014449104390c3018449104390c2816051124410e430c06016439084110030180510e42104400c0610e42104400a05814439084110030500e0204781c46c0f8350941500585c1102e0a92909c2303e0d4250540180801e86216449104390c401c86214449104390c382007a188590e421044010072188510e42104400e140380801d0641503d0d826058016170440b82a8821d03d0d8260580161503c0b82087a1d065134450f43160b82a4811d04c1103c0d8260580160821e4741904c1103c0c401e0701a0380801000381e060160380801000381c06014038080100038480c01a0601443d0cc2304c0140701a449104390cc2304c0120701a449104390cc2304c01206016449104390cc2304c01206016449104390cc2304c01206014449104390cc2304c01206014449104390cc2304c0120801e449104390cc2304c012071124410e43308c13004018449104390cc2304c01006016449104390cc2304c01206014449104390cc2304c01205814449104390cc2304c012) else (0x425054014120300881c0581543d094150050480c02207016050c098224811c4611504c1103c0d82605801a0801c4611504c1103c0c4020071184540f024050010090224811c4611503e0d024050016140380a81e0741a4611584e1183e0c602408920471184540f0240580c0058500e0220781d069184560f826058018090224811c461150340901400501e0741a4611504c1103c0c482408920471184540f0240300140781d069184540f0240500120701a861124410e430e06014449104390c301c861124410e430c06016449104390c3018051124410e430c05814449104390c30180510e42104400c06014439084110030160510e42104400c140380a8200711a866138460f8316120300881c46816050e140380a82007118456138460f83161403808820071184560f8260580160902243108411003128098240890c4210440100781c469124410e430e0801e0711a449104390c40240890e42102400c4a02609022439084090040480c01c0601503d0d826058014120300881c0601544d1143d0c50480c02206818055134450f43141c848070180560f8240540e005072120300881c0601543d094150058480c022068180550f4250540140892047118454130440f0360981600601c4611504c1103c0c381c4611503c090140038224811c4611503e0d0240500141c8500e02a0801d06918456138460f831a08920471184540f0240580c00507214038088200741a4611583e09816006c28090224811c461150340901400581e0741a4611504c1103c0c4c28090224811c4611503c0900c00581d069184540f0240500101c8480c0220701805814401c069124410e430c06014449104390c301c449104390c2818051124410e430c06014439084110030180510e42104400c1c0500e02a0811e0711b84e1183e0c6070140380a82007118456138460f83181403808820071184560f8260580170a024089204640d0240500120781d0691904c1103c0c4428090224811903c0900c00482007a1c869124410e431006214449104390c30188510e42104400c132480d23009a220711a0621450500e0240781c46a1885d0f4250540181e0581002a4a0260942207a1885d0f42505401e1b84a0c8240781a060164072120300881c0681805102083a0e03783a08c1c0540e005046110431043f83a08c1c0540e0058741483a0902007c1905b0ec2304c018230841cc61134490d4310641503d0d82605801e1f4570fc2708c0f4360981600508c2107c1c86617054140440f0380b82a0801d44d1143d0c98761cc6f1343509c1944d1143d0c587309c2304c1103c0d8260580141cc1904c1103c0c3072140380a8200781c06d134450f4318230841c866150500f0380801d03e0d42505401e0e8380da2087a1c86e0f0250701503801a1184410a2e8b22a8))))) else (if j<17 then (if j<14 then (if j<12 then (0x1a1e8560f9300a0260881c4611583e088160070240890e42306409003928098240890e423064090048240890e42102400c4a026090224390840900407207018050120400e03101c8480c0220711a0601440745c04c120340c0260881e4681805180601643b0c42104400e0801843b0c42104400e0902243b0c42102400e4a0260902243b0c4210240120601643b0c42104400e078180590ec31084110040180510ec310841100381c0601443b0c421044010120300881c4681805312c430ec3161c8480c0220711a06014c4b10c3b0c601e06016048100380c38180590e42104400c08018439084110030240890e42102400c4a02609022439084090040180590e42104400c078180590e42104400e060144390841100301c0601443908411003872120300881c4681805101c970120300881c468180512138360781c069184520ec36098160060560f82809822071184520ec360981600681e0701a048100380c384e0d8220781c069184520f8260580181e8560f82809822071184520f82605801a1c04e120360c0280881e0701a06014606e128480c830090220781c0601605181d04c928348c8268901e468188596128320901e8701805d134450f4316128320901e8701805d0f425054016120300881c0581430500e02a0781d0691845e138460f8318140380901e0741a4611783e0981600601c06a18449104390c3818059124410e430c0801e87218449104390c4018059124410e430c06014449104390c3016051124410e430c06016439084110030180590e42104400c058144390841100304a0c8240781805d134450f43141b84a0c8240781805d0f4250540161b8520e82c0801f0691845e138460f831a1d0520e8240801f0691845e0f82605801a0701a449104390c3018059124410e430c0801e449104390c3018059124410e430c06016439084110030180590e42104400c0721a449104390c3018859124410e430c06216439084110030701384a0d8320a0240781c0681805981c8480c0220701805814402408c0d02405000c0781d06c130440f030e0902303c0900c00306e120300881c0601544d1143d0c58480c022070180550f4250540141c8480c02207018050e06214449104390c30188510e42104400c1c84c920348c0268881c468188516090228821e862164310841100512809022882184310841100481e0711a86216449104390c481e0711a861124410e4310090228821e8621643908409005128090228821843908409004818051124410e430c0601443908411003072120300881c46818051012030070180540f436098160050480c02207018055134450f4314120300881a0601544d1143d0c50480c02207016055134450f43141201c0601583e09015038012120300881c0601543d094150050480c022068180550f) else (if j<13 then (0x4110040240890e42102400c4a0260902243908409004018059124410e430c07818059124410e430e060164390841100301e0601643908411003818051124410e430c07018051124410e430e060144390841100301c060144390841100387214038088200741a4611583e0981600687c1583e0ac2809822071184560f82605801c138360881e0701a4611583e0981600607a1583e0a0260881c4611583e0981600681c06e14449104390c381e0701b851124410e43101c8540f02e0821d065134450f4316140380a82007419055134450f43161c8500e02a0801d0641544d1143d0c601c0601403808010003872120300881c4681805101d170130480d030098220791a060146018059124410e43308c13004820061124410e43308c1300481e0711a449104390cc2304c0140781c469124410e43308c13005018059124410e43308c1300481e06016449104390cc2304c01406014449104390cc2304c01207018051124410e43308c130050480c0220711a06014c3b08c13005872120300881c468180530ec2304c018078180580e02004000e06016449104390c3020061124410e430c0781c469124410e430e0801e0711a449104390c4018059124410e430c07818059124410e430e06014449104390c301c06014449104390c3872120300881c4681805101c970120300881c4681805121f05c0b82a0a42708c0f02004c0c0060821c8701785c16846110420b82c0a82803d0c822048024208641083a0e0360b82c0a82883a0801502801e0a828098240880f430080100050420b02a0a22087a1c8680f43409011809822071184520e8220480120a8288821e8721a03d0c0200400160781c0680e02004000e1c8701905a148501083a0e02c0a8280801e0701a03b0d02405002a0d8280781c0680f43208812005070138280781c06a0e8200540a00587c1702e0a82889a220801c83a0801502801c0a026088200700e0200400121b0441083e0e02a89a2283a0801502801a230841f0761c86617054140440f0380b82a0801d84e1083e0ca01c06e19851124410e43100781c06e19851124410e43120a0260902203d0c0200400120a02609022038080150200121c8500e02a0a0200781c06c0f02405001a0a0260902203d0c020040012060164390841302400e080184390841302400e090224310841302400e4a0260902243108413024012060164390841302400e078180590e42104c090040180510e42104c0900381c060144390841302401006016439084110030200610e42104400c0902243108411003128098240890c421044010060164390841100301e06016439084110038180510e42104400c070180510e42104400e1381e0701a4611583e088130380161e8560a0260881c4611583e0881303801a138364c0220781c069184560f822058) else (0xc58500e02a0801d0641544d1143d0c58741503c0b8208781d065134450f4318140380901e0711a8621743d09415006078160400a928098250881e8621743d094150078500781c46d0f42104c0d004872140200781c46d0f42104c0d00587c1702c0a92909c2508d0f42104c0d00687c1702e0b02a4a42708d0f42104c0d0068741483a0902007c1905b0ec2304c0181d8731343509c1944d1143d0c508c2107c1d8731bc6115c4d1243f0d43109c230641544d1143d0ca88c2107c1d87318457134490fc350c42708c19055134450f43281e058100280982407a1885d0f42505401a128320901e8701805d134450f4316128320901e8701805d0f4250540161c86e1304b120340cc30098250881c06017051e0c82407a1a0601744d1143d0c502007a1d0641643908411004820874184390841100382a090228821e8710f4310841100582a4a02408a208710f4310841100582408a2087a1c439084150240144a02408a208710e4210540900502007a1d064164390841100482007a1d0610e4210440100801d0641443908411004020074190510e42104401006016449104390c3020061124410e430c06016439084110030200610e42104400c090228821e8710c4210440124a02408a208710c421044012090228821e8710e4210240124a02408a208710e4210240120781c4690e42104400e06016449104390c301e06016449104390c38180590e42104400c078180590e42104400e06014449104390c301c06014449104390c38180510e42104400c070180510e42104400e0d8280781c06a1885d134450f4316138360901e0701a8621743d094150060500e0220781d069184560f8260580181f0560f82b0a0260881c4611583e0981600704e0d8220781c069184560f8260580181e8560f82809822071184560f82605801a1b84a0c8240781a0601640741483a090200781c8621743d09415006878160400b02a098250881e8621743d094150078841983a0e1360801e0750f42104c0d0068841983c0e8384d8200750f42104c0d00686c111421003e0e02b09c2508d0f42104c0d007844508400f8380ac2708d0f42104c0d006878160400a928098248881d06416c3b08c1300792809824088200710e421044014128320901e0601744d1143d0c506e128320901e0601743d09415005876134480d43009c220801e0701805c14682408c190590e4210440104a026090230610e4210440120902243d0c42104400e4a0260902243d0c421044012090224390841502400e4a02609022439084150240120902306416439084110041280982408c184390841100482408c190510e4210440104a026090230641443908411005018059124410e430c08018449104390c30180590e42104400c08018439084110030240890c42104400c4a0260902243108))) else (if j<15 then (0x160781c46a188510e42104401206016851124410e430e0781805a14449104390c401805a144390841100381e060168510e42104401012a480ca30092220711a06016851607018051124410e430e070180510e42104400e1c8480c02207018058144088200781d06e188581484c1003a0d02c098200781805b12c430ec32c230841c8601404c0e0340801c0601443b0d425054022629825e9705915a1514e5083c4d82e4a02046b12c430ec326629825e8765c0601594e130480f9360d0304a026088204681805312c430ec332210600e0340c020070180550f42104c0d007078160400b026090200781805b0ec2304c01c1583e0a82608820070180510f43308c1300717a569420b928098220811ac3b08c1300697a5c0561203e0c128098220811a06014c3b08c130088480c01c0601503d0d8260580141583e0a82608820070180540f4360981600707c1582a098220801c0601583e0901503801d1c0480c02306818050e128320901e0601744d1143d0c506e128320901e0601743d0941500586e128320901e0701805901c82e0a826449104390d4250540161d8720801c449104390c40220801c4390841100387208018449104390c382208018439084110038721404c0e0340a8260801c46818582a4a0260902243d0c4210440144a02609022439084150240121b84a0c82506818058e1c82007018051124410e43120a8220801c060144390841100507c1c85c1102e0a8260890f435094150068440f8300b82a0982343d0841503401806016449104390c30180590e42104400c128320901c46818058e0902243108411003128098240890c4210440100781c469124410e430e0801e0711a449104390c40240890e42102400c4a026090224390840900401e0711a439084110039701324a0d23209a2446818859408018449104390c30200610e42104400c5c0500e02a0801cc6d134450f43161c8500e0220801cc6d0f4250540165c14e4d9280811a8621544d1143d0c6170539360882046a188550f4250540185c0500e02a0801c8621544d1143d0c60721403808820072188550f4250540181c84c920348c0268881c06214507a1583e0a0260881c8621543d09415006874132480d23009a220781c06214584b120330c0250881c0601705141b84a0c8240781c0601640300881c86818055134450f43140d8280781c06a18855134450f4316138360881e0701a8621543d094150060500e0240781d0691845e0f8260580181e0581002b0a026092220791845e0f82605801e1b84a0c8240781c060164072120300881c0681805101d0520e8240801f0691845e0f82605801a1e0581002d0a0260901e4611783e098160070721c218851124410e43100701a86214449104390c401e0701a86214449104390c48380a8200721b0641544d1143d0) else (if j<16 then (0x881a06014c4b10c3b0c50480c0220681805312c430ec314061124410e430a1c0480c02206818050e1c0480c02206818050e0701a449104390c301c069124410e430c1c0480c02206818050e138360781c06a188510ec35094150060560f8280982206a188510ec350941500684e0d8220781c06a188510f4250540181c04c920348c0268881a06214507a1583e0a0260881a8621443d094150068741c04c920348c0268881e0681885181c81c86214449104390c40741c87006a18851124410e43141c01e07218851124410e43121c81c06014048100380c40721c0480c0220701a06014484e0d8280781c06c19051124410e43180801c46c130440f030e12030068180510ec35094150050480c0220681805312c410ec314120300881a0601443d09415005070120300881a06014381e06016048100380c387207018050120400e0310078180580e02004000e070180500e02004000e1583e0a8260890ec350941500507c1582a0982343d08413034014230841d872170440b82a0990f43308c13007170539364a02046d134450f43145c14e4d9280811b43d09415005088200781d06e1504c0f0340b8260801944d1143d0c8878160400b026090200650f4250540181d0521303a0d02c098200781c0616629825e9701985c150501103c0e02e0a820075134450f43265e95a5082e4a026088200750f42505401a1b84c0d0260801c0601544d1143d0c60761303409020070180550f4250540181d84c0d0260811a060e1b84c0d0260821e0621744d1143d0c607613034090208781885d0f4250540181d84c120340c026088204681805161c86e1404a0e0320a8240801cc6818059a5c0500e02a0801cc6818055134450f431a1c8500e1280801cc68180550f42505401a5c0480c02246818050e5c14e121360c12808820468180516120300881c06216055134450f43161b84c0d0260801c06216055134450f431a120300881c062160550f4250540161d84c0d0240801c062160550f42505401a120300881c46818858144074130480d030098220791a0621605180a82608a2087218851124410e4350941500702007218851124410e43100801c862144390841100404a0c82407a1c06016855134450f4318128320881e8701805a1543d0941500604a920328c0248881c0601685141c84c920348c0268881c0601685164a02408a20872188510f43108411006128090228821c862144390841502401808018851124410e430e080188510e42104400e1583e0a82608a20872188510f4350941500707c1582a098228821c8621543d0841503401c090228821c8621443108411005128090228821c862144310841100581e0711a86214449104390c481e0711a86214449104390c482408a20872188510e4210240144a02408a20872188510e421024) else (0x530ec2304c01a220801e0761d06e188581484c1003a0d02c098200781805b12c430ec32e1b84a920328c0248881e0701805a1460180510e42104400c06016439084110030200610e42104400c06016439084110030480c022068180530ec2304c014120300881a06014c3b08c1300501843908411002870120300881a060143870120300881a0601438240781843908411003826090200610e4210440100901e0610e42104400e090200610e42104400e0801c03808010003082190420e8380da0e8200540a0058560f82a0982203b0d0240500140701a4390841100301c0690e42104400c0701a862164390841100401c06a188510e42104401009022072188510e421044012090220721885a14439084110050260881c86214439084110048260881a86214439084110048204781c4680e0200400100781c0680e02004000e1c0480c02206818050e140380811e0711a83e0cc2304c0160701b064144390841100407013c480dc300881e0701b064145870138360a0220781c0690e4210458741483a0b0280801e43908411005872140380a8280801c4390841100587a1d07309c2306414c4b1043b0c5870140380a9280811e0711b84e1083e0c687c1c85c158440f82e0a8260880ec3409011c1c04c920348c0268881a0621450741c04c920348c0268881e0681885181c04e0d8280781c0690e4210440161c04e0d8280781c0690e421044016138360901e0701a862164390841100604e0d8220781c06a188510e4210440181583e0a8260881c8621403e0c42104401a1f0560f82a09822072188510e42104401a1e0560f82a090220721885a1443908411007078160400b0280982407a188590e42104401c1f0560f82a0a0260881c862144390841100707a1583e0a0260881a862144390841100687e1f07a1785c1682e0b02a0a20ec3208015028020070180500e02004000e1c870120300881c0681805120a01e0741905312c410ec3121c04e0d81e0701b83e080110380161381e0701a8621543d084130340161e8560a0260881a8621543d0841303401a138368c0220781c06a188550f42105401a1e8560fa300a0260881a8621543d08415007086210821a0661903c0e8380d91103d0d8200440e0088821b046110421003e4440f4360801103801c210600e0340c01c8621583e0801103801a1201a0601543d08413034012120300881a06014c430a413025070120300881a06014382c0a026090220380801000482a0a026090220380801000481e060160380801000381c0601403808010003818051124410e430c06014449104390c3070120300881a06014381e0701a048100380c3870138480d8300a0220781c0681805181c820061124410e430e06016449104390c3020061124410e430c06016449104390c3018059124410e430c1203)))) else (if j<20 then (if j<18 then (0xa02408920471184540d0240500160781d06918454130440f03130a02408920471184540f0240300170a02609023034090140040200781d06c130440f03110a0260902303c0900c004088200781d8741b86216052130400e8340b0260801e06016c4b10c3b0cb88c2107218050130380d020070180520ec360981600888c2107c1ca70180561404c0f8380d02a098200701805312c430ec32c138360881e0701a4611583e0981600607a1583e0a0260881c4611583e098160068480c02206818050c140380901e0721b06416c3b08c130060741483a0902007a1b06416c3b08c1300684a0c8240721a060163874130340981e468183870138480d8300a0220781c0681805180801c46a128420e830e1e0581002a8a026091220741905b0ec2304c01e1e0581002c8a0260901f06416c3b08c130070721404a0e0320a8240781c4681805981b84a0c8240781805b12c430ec316128320901c46818058e1c84c0d0260711a060e138360901e0701a4611783e09816006078160400a0260901e4611783e0981600684a0c8240711a06016384a0c82406818058c1c850128380c82a0901e0711a0601660500e0220781c86c190530ec2304c018138360881e0701b06414c3b08c1300607214038088200721b06414c3b08c1300684e0d8220781c06c190530ec2304c018132480d23009a220741a061168516132480d23009a220681845a145074132480d23009a220781a0611685181b84a0c8240781805b12c430ec316130340981c06117056138460f8316130340901c061170560f82605801612c480cc30094220701805c14504a920328c0248881c4681805a1458500e02a0801c46a1984e1183e0c58500e0220781c862168550f4250540181e0560f82a090220721885a1543d094150070500801d0641583e088130380141c8500801d0641583e08813038016140380801d0641483e0cc2304c0160801d0641483a088120040500e020074190520f83308c1300581d0641483a08812003872130340981c4681838701384a0d8320a0240781c0681805981b84c0d0260811e0701845c1584e1183e0c707613034090204781c061170560f82605801c1b84b120330c0250881e0701805c146070140380a8204781c46e138460f8318220801e0761d06e188581484c1003a0d02c098200781805b12c430ec32e210600e0340c01d0641583e0881303801a210600e0340c01d0641583e0881303801a1583e0a8260881d0641483e0cc2304c01a09022074190520e8220480121583e0a8260881d0641483e0cc2304c01a8a0260881d0641483a088120050721404a0e0320a8240781c4681805981f0560f82a8a0260881d06414c3b08c1300707a1583e0a0260881b06414c3b08c1300687c1583e0aa2809822074190530ec2304c01c1e8560f8280982206c190) else (if j<19 then (0x1c862144390841181b02e0a826088208610e4210440161f0761c85c158440f82e0a8260880ec340901400807a1583e0a0260881c8621503c0901181c8500e02a4a01e0711a43908411006072140380a9280801e0711a4390841100682a0902243b0c4210440100a928098240890ec310841100501e0711a4390841100381e0711a439084110038240881c8621443908411004928098240881c862144390841100587c1e06c17058158441003e0b02a098240890ec310841100987c5e878170561103e0b82a0982243b0c4210440201f0560f82a09822072188510e42104401a1f0560f82a09822072188510e42104401a1b0440f83c0e0340c02a89a2383e0801103801e1b0440f8380d0300b82a0982283a0801102801e0902243908409003128098240890e4210240101b0461003a0d0320b82c0982483a0801102801e0902243908411003128098240890e4210440101b046110421003f0380a0210601203001a1c8480c02207018051124410e43160601484a1083a0c3018052128420e830c06014449104390c3018051124410e430c5c0480c0224681805312c430ec3161d84c0d02608018449104390c5170120300891a0601438720b82a09822449104390d4250540181d8720801c449104390c407c1c85c1102e0a8260890e4350941500688c2107c1d8725c06617054140440f0380b82a0801c449104390ca87207018449104390c387208018449104390c38721c01d06414449104390c488c2107c1d8721c06617054140440f0380b82a0801c449104390ca81e0711a449104390c381e0711a449104390c387c1d872170561103e0b82a098220390c8220480200902243108411003128098240890c4210440101f8781d8741b86c17858118400b82c098240390c822048026168420b02a0a00e4340901400506c11844108400f9100390c8200540a00687e1e0769b86c17858118400b82c0982403a0c4210440241f0761c85c158440f82e0a8260880e8310841100806c11844108400f8100390d0200480c006a709384a8d8328a0240821a060165a70938488d8308a0220821a0601458480c02207016050c1b84a120320c0240881e0701805814606e128320901e06016c4b10c3b0c58480c01c0601483b0d8260580141c8480c0220701805312c430ec3161c848070180560f82204c0e00506e120300881c0601544d1143d0c58480c022070180550f4250540145c0480c02246818050e090224811c461150340901400501e0741a4611504c1103c0c482408920471184540f0240300141b84a0c82486818058e090230340901400301e0741b04c1103c0c381805c130440f030c0902303c0900c00301805c0f02405000c06116052128420e830e061160520e82204800e120300881d0681845814406e128480c830090220781c0601605190) else (0x406c1aa429023f03c088116240821e846110428b22b03d0d824046090200781b0461022c89c0f8240458902107c1103e8aa2703e0901141f0781d82e09a2043d0941121a86416846110431043e8b22b83c0941c0540e00806c1a860158440fa2a89e0f02404586c1003e0d02e09a2143d084114230841f0761cd134450f43125c14e4d9280811b43d0941500517a569420b9280982343d094150058741483a090200781c8621743d09415006878160400b02a098240881e8621743d09415007970134480d43009c22468190514128320901c86818058e1b84a0c82407a1a060164170134480d43009c22468190514120300881c86818050e5c14e4d9280811b44d1143d0c5170539364a02046d0f4250540141c8480c0220721a06014418a6097a5c16456854539420f1360b9280811b44d1143d0c997a569420b928098220811b43d094150068500e0220781c862168550f4250540181e0560f82a090220721885a1543d094150070500e020072188510ec35094150058560f82a09822072188510ec350941500687214020072188550f42104c0d00587c1582a09822072188550f42104c0d0068480c0220711a060143872120300881c4681805101b84a0c8240781c06016404b120330c0250881c0601705145c0480c02246818050e0801c8621443908411004128098240881c8621443908411005876130340982046818386e128320901e06016386e12c480cc30094220781c0601705180a8220801c4390841100402a4a02609022439084110048765c04d120350c027088204681905181d170134480d43009c22078190516230841c866150500f0380801c43b0d42505401e1f072170440b82a0982243b0d42505401a210660f0388c0200750f42104c0d0060440f8388c02e0a82608d0f42104c0d0068725c0480c022070180510230841f0761c9701985c150501103c0e02e0a820075134450f432a5c14e4d8220811a8621543d0941500617a1583e4a0260881c8621543d09415006970130340991a060c1d970865134450f430e5c14e4d8220811a8621543d0941500617a1583e4a0260891a8621543d0941500682046a1944d1143d0c3872120300881c06014439084110058180520e82204800c0601483a088120030180510e42104400c0601443908411003170120300891a06014c3b08c1300587613034098220801843908411005970120300891a06014382a088200710e4210440100a8260890f4310841100402a09822439084150240101f05c158440f82e0a8260890f431084110070440f82e0a8260890e4210540900587c170440b82a4a026088200710e42104401c088200610e42104400e1e85a1082c0a8280982303c090140060560f82a09822072188500ec340901181f0560a8260881c8621503c0801302607c1583e0a826088))) else (if j<21 then (0x348c8300b82606104c0d00507c1103e0c02283b0d01101d82e09c240881843b0d40121d82e0981843b0d400e1da721b82e0981843b0d40120d02e0981841303400e1b0340ca300b82606104c0d0050781b046100320920ec340448760b826094220610ec35004846110428b22a8a51103d0c8230701503801c1da7309c1903e0d4250540121785c16a2c8aa2944c0f4340941a0580e0070821e846110431043e83b0d82404586416846110431043f83a08c1c04587a118441082c0a82883b0d8240540989e26e1b0461043a0b2268920f82405409a1f0721103f0e02a89a2283e090150260761ca6e0bc2a098208610ec350941500685a118441082c0a82983a08c1c0540981a0661924e0e8380dd1103d0c8230701503801e1b064968431043f4440f43208c1c0540e00706c95a481103f0e02a89a2383a0901502686c8d2328c02f0a8260821943d0841303401c1f4728fa2688a0f83308c1302c0161e846110420d82c0a82883b0d8240540e0070789b86c118400900f0150300141f2721103e0880f0150300120b826090228610f43100406c0b8260902286105409004846110421003e0da284440f4360801103801c1b046100328911103d0c0110250440f8308891103d0c01102486c0f8308890b0250601102486c1a91303d0c0280841a0448901b1120400e4340941a0448781b86c11840891100390d01502587c1c8440fa224400e4340540941d8721b82e09a184390d4012210721103e0c11103c0580121f0720b82a098228821843d0d42505401a1b060120440f83042c0901600506c0f8300b82a098228821943d0841503401c1e0760b8268810f4250440400d02e09a2143d0841101b0441003f0ac250891043d084116111421003f0ac270891043d0841165a844508400fc2b09c234390a4210460801b86c118400c91103c0580141e06e0b82c098248821843d0941161b0400c82e0b026092208650f4210460821e846110428b22a4440f4360901181905a1184410c410fa2c8ae0e42c0941c05409e1a0661943b0e436449108390b02405801a1b06510c410f9124420e42c0901600606c199641443e0e4350c60e8230701503801d1e06c119421003a0b4270940f8350841303401e1f472111420f8380ac2708c0f8350841303401e1b044508400e02b09c2508d0f42104c0d0070821c046110420da2c8a91103d0d82405801c1904e118441083a0e0368b22b8390b025070150380222486c4480e0220580a0040901b046102244400e0120048901103e889100380480101b06a1103e8890a020048012240781b046104240400e8310450901f0440fc220400e8310448901b4431043f03a08c1c0580e0058901184410c3e8b22b03d0d8240580e0068901b0461022c89c0f43609016038018240440fa2a89c0f43609016038016250922) else (if j<22 then (0x303401a1d82e098200610ec350941500507c9c8440a8260890ec35094150340181da720b827090200610ec350941500605c15a481102a0982343908c1d0540d0068440fa300a82608d0f435084130340181f0721103e0c02a88a0ec340580161d8720b82a098220821843b0d42505401a1b256920440f8300aa228230701600606c8d2300b82a098220821943d0841303401c1e0760bc2a098208610ec35094150060408d02f0a8260821943d084130340181b0441003e0e42b09422c410ec350841303401e111421003e0e42b09c22c410ec350841303401e111421003e0e42b09c2343b0a4230641303401e9e26e1b046100320b22483b0d0160060781da6e0b82d0a826090208610ec350941500786c102348c82e0b42a098240821943d084130340200b82a098228610f4310841100506c0b82a098228610e4210540900587c9c8440f82203c0500101e02e09a1843d0c400e1002e09a1841502400e1b0441003e43b0c415024012111421003e43b0c415024012508400f908c19054090040780b82c098248610f43100486c1002e0b026092184150240141e26e1b0461002403c050012110420f8390ac2708b1003b0d02004c0c00706c110420f8390ac2708c0ec2808c1804c0c00787a11844108400f82c0a82883b0c8200540a00786c108400fa0ec350a025060150280181b0461002c8920ec300480121103e0aa2283b0c0120040780b82c0a826090230810ec310841100686c1103e0aa22823060120048760b82c8a826888210600f4320881200686d0d02e0b22a09a220841883a0801502801c1103e0c2224440e01102406c1103e0c22242c0801102486c118400ca244440e01102488211844108400fa284440f43608011026868198644420ec310b0250601102586c1911083b0c42c094180440941b0461003a0d0330b11083b0d8200440e0070440f8380d0310a91083b0d8200440e006882118441083a0e0368a11103d0d8200440e00786c11840891100380440a0048440fa224400e0110280101b03e8890a0200440a00406c0d1320b8268880440a00486c4480e0210681200387c1c8440f830889104340448761c82e0a82608a184390d4250540181e0760b8268610e43500406c110400f9104390c413034014111421003e4410e43104c0d0050781b86c118400ca244410d01141e0761b82e0b026092184390d40161a066191124410c8230701502506c191124410c823070150248789b86c118400ec248420c41302587c1c8440f83908a1083104c0941b1120390c02204800e11844108400fa284400e4320801502801a1b046102244400e4300480121103e889100390c0120040765b82e09a220390c80101e26e1b0461000e8310440121f2721103e03a0c4110040769c82e0992403a0c40101d8729b82e0981843b0d40121b0) else (0x27c1103e83c042a760b82643d04287609c041a560fa0901088d02743904203409a0418789d82e0990f410c1624c0b8264250430408d02743904285c15c3ec490e4250438789d82e0990f410c1d83501061023409d0e410a0d02e0990420829e84342c04286496843444042c3ec4a0e82404284109b104390428851f0440fc0ec290841101d83509861d83c0d426410a20a7a10d0b010a1925a10d11010a10a0f4280420440fa0e01081010e410609a0e103e8204410211108410609a04102e09904186442c0819108390b02080d20e10648240419124420901081f05c15a12420a101104390420760d20418760d1041894248901b06a8230638902087a10a282890200781022428902107c1103e888c9e84342c04227c1103e83d0b024043a760b82643d042a7d0d02e0988968434440422560fd1103a09010c8d0274390424768f826186510850fa0f0240420410990e41086003509871e96a10871f16a1103f03908410f1d9400b82620760b8260801843b0d4250540140d02e098200650f42104c0d0050769b82e09c220801843b0d4250540181b0348c82e09c220801943d0841))))))
def genIndex8 (j : Nat) : Nat := if 5 ≤ j then 0 else (if j<2 then (if j<1 then (0x9491e24f207a7800291064015f000227bfc001e0000661aa8f384c5e000e2b62817340aea85504aed957adae2656af00018023c00005dff09578003c001e00080adf8003d09fe000c45cfb793c001e000701b44a1fc037e000286a417a3c00024b9433de225ecc9de0004014f8003c0000087d12c7800ecd0b00d4754378000422cca0d90fde19d2d93b621410a2c02768cb3418210db7a05a0c1705a3547af80010a30600af000212f5d1894d4955011a9ba84654109b0d3f8001dbc7e000f0000053bc001a0cfd0d8f8002801b4e16f000505efc001c1cff00078003c001e000f0006a36e4991e000305378003010a0614a11578358cb1be000844b60355830148c030c3780030b76e9ecf000535fd4260c12d94916a96c102a6d7312cc7334d496be000692d93192c0c6ca5196c8f8003c001e000f00078003c001e000f0001077954cbe000b4c178003c001e8c3f0000037fc001a234302878003c4a5ea6a792378003c00180d9f0001008c12dfe00050cf7b752c10c819622fecb5640c4be000f000703a903b1a4a8e539f80000125e000f000780fbc0014144f0007097d0b51e000f00078003c000896a0139f800180010149f00078000134015e7f00068877c00101ecc2d122737c309c67df0001086ed423e000f00018933c001e0003260007ffc000281880febba37c0006d3f107663a2883ade000c63b78003c001e000b43278001d3f7e000170ee996f83c62110413aa974ec1f801edf00078000831ae61b1070c277f82bd4e4af0b8916e00bb78d23a4bd5b0b08c3a243975414a397c001e000f000199eb448949f037154c7cf51a6c5b612f6282ea82c280b990e4306445462c01ad05823938c337ca05b0b8318ee4327c20a92283b07c9ae0a5ed82e56c2e30a89e000f00061826812b620bd6c7482f582bf09061344ca7e1c4ad8842f0000b39bc4422c13c46bf08eb0aa6423700dde86702813e0c3810858c331a0000700390801220b8308001945414099083c9133e0c0040400000004c1850a14109300c6860a0429e120458e12a40801a1040a00000230401014160811502041ac040c08000285380a0048b2e0491216040cb0200383144c6020600b910200387164038012041001ed0100160810c0404c0104000050614088000c0090008106000000802040124808182004040232041070e00300002c0020a0080c00181830218084021c2800814481a470206281870408001831220f0302140805c14e890814c81020402a04340081028087026c111000028a0040003002808548086810004100281000724081800a100070e1c1001a053800a6c781021808904141250008091046c2000c0060b04007000800081020000704044810c143073c88700000030602000002608106002420516101910004005020830000000800000381) else (0xb2f80034127e000f0007800384f648cc033b780011431e0fef0000b0644517c85ba2790a79881492975f0004a57e83bead2660d26282c0af92027f000202dc80c5c05e02261026bc001e000f0000002654a4c4b1c47b00923c0008132b4be78003da45ca4ff000780014198c0ae07249852fc001e03a261d3a5efc001e000f0004126e02a3c134c2c1f800354c54644b50dfaa3e9930e098f650d82fc49d7cd74c68c30777c00111ea3326f80030142c0ddb09ce188fc001e000f00078003c001e000f000304f1ab81e00036f978003c00025ab80e8f2428d432e5c3e26d707280234c195d140484fa4ba1619d82da4b1635b86666756c012933c001e000f101e82aa5314c058b05b016845b5de1faf00078003c001e00013436162bc00161a3d0cd215c7c001c81ff00078003c000f20d008901677c001e000d0f28a71099936200f0000994d9d160235810b40317c001656de51d307108d01e000b0d52180d94182264f00078000523bc0246131f8003c001c1a8f00018493c001e000646398393c000e9d9048f78003c001e000b0b72290fc001e000f00078003c001e0000330f80016c73e0007737f8000d82be000f00010418d1fed250500a7800314cfe000f0002c96bc001e000741c799cfc001e000b032384738497e000f00070518c0a3e00052b9f800302634e2df0005a876541fc0352063301c7c00020d1631ef8001509de000f00078003c0006a1ad1035a5784bade00020559971ed1b2ed7ef0007158bc00045dde017703e8cb644a5ff00078003c001e00050b1c29e193d6b5bd2052f8003c000c8b8253fd0a28441fe000247be813ac09b2d611023e032adce180dcf00078003c001c9fff65de1747c001a8ac30be298446472a05fe28b7060fc001e000628df80029831400ef00000066d397e0009744b432a843ea8e2f0001a050148be000f00069829548ec60f346d6875fc001e000f0006338ec101e000f0003010594c9e00072bdda6959c2805eac0e0d801fc001e000b0d6c27a6124fa1eef000686d7c0000978f0007800109b7e000412af8003c00181ba509d3a677c001e000f00078003c001e0005130c479fc000a1076136f8003c000a62af0006191781fb027c206bf8003c001e00051375b9645c6be0000529f9433c001e000f0000a487c001e00076004976bc00100e0f0003a4325c612881b8b5a19008426403cf0001b8c95a8de000f000429341a950cc4f00039623c001e0006ac1aa9d183c9e000f000780011891e0ad92c79093b43ab4a5a025df8003cb9e2190f00072067c000c9f698c278003c001e000f000780038295e000f00078003c001e00006a1f8003c001e000d4ff409c2851ba030f000693555503445120cc780020039263e7473f80011841e00092bcf8003c00161e7f00019803d43fe000f0005050e)) else (if j<3 then (0x1e000d6793827a80bae643c6d6083364cb8c167f0000476082f1e000c06988888e9e5c2073267db0c78ae8812ff00029561cafb426f113bf8003d4ef61c9b6db78003c001e000f000302321abf00552602e4893c001e000b6ef903bc9bf3e000e6f7f800223658d09f00078003c0018dd9d2b0f80011459e0009341f8003c0007179a033d8167c001e0000025c871d5101e00000fc7800043e1ca0a70f378003c001cc59f08f715c3c0002c5bf0005b937c001e00057357800199834e1bf0006a8d3d3ac4037db2354a2682bbe00000875a56bc001e000f000222ebc00065ce90ea78003c00180f9f00078003c001e000f000134058be05164f0006a7dd039b34e89504b86e7c001e000f0007800304254976571c7a122c50da117986dc1843c0014dcd145af83a50240b27ff000780008c6c01d9f00009955803b806f62ff9981bc001e000444ea0533c001896b84f6f986a19a3e000767bf8003c000f1ab402a583c6cbd3e0008044cb77302804989730b597184023e00088fa780001ca2e44f2080f80000ca8b5f520cc91492cbea2a6ff0c578003582fe000a6717285d00b4a5d9f6d47a90bc00060b2714178003c001e000d456a88bbc001e0006123b39bbc001e000f000615be9ade0da5f000228b7c001e00092a8f8003c001820c36fbfb2f02327e000d0c4383780c03e000f000124a882c4ce4bf0007800251c8455af0007800080f1e00080f8f80028487e00000de78000839c60cef00078001ebe9a64cd03f78002d509e00020d7f8001521be000f000780028359e000108889833c001a648e4c3ca6e61b1381bf802178003c0014141f000780010ac7e00064707b2d9c40b6510f0000220ad183e000107878003c42245b300387a68bc00081a5f0004a483c000e8d16029f360849e3e0009345205b3c00104bf52c3c85abc001e000f0000131dd9f76e36e010f8003c000c11bf0005b8c7c0000a8c930ff8003c001e000c4e378003c001e000f000780025b7e8df0f00078001d4f525a542f97924719cfe00002913888f803fe000f000030efc001e000c2f730915c46c0821d01db82cc44e38005a4bed83dbc0000492a0798016fc001e18ef000588428099e00071255a8d64055e000906d5049843972127b0a9097ad9829e00068a278321c1f6a0d2d298d37ec428541f580738878a80e581abc4f70a29b53f3c1e9f00078003c001e000f000417970062cdfff0002175ed4fcace48208fb953c001e582e007a99fd426b4189e2f3a06844c27e000d0b5e043542ae0ca0f000304f74140c585d2020b9820040d17ab13b781b900d5e000e51bf8003c000011fc144f8003c001064282e4aa7260128a00190e95a401c4f1a90896f2f8003c000e197f000008e7c001465df0004935fc0016a6bb479098e8c402c637a016f80038c9fe000c) else (if j<4 then (0x78003c00044dc205f7b7d4d89fe000c0d34a254c461c233f000780035afa806bc139707a38019e00055133a62fc4b5e00030d078003e50be000e30e2083443f8c909e2aff070b502fa08a30b9411cac302f0e8033bf80010b25e000f0002932a5141e0003141f800151285242f00078003c0010a32610ba2270003de000b01448565db4fe000406c7800242a9a06c1082f80020b40660e40dbb98acdc596025342f6820fc000000bf0007800042500c83132c1b94bc000659ff00078003c000ed1db079780038163e0008727f800081efe000f00078003c001e00050bcf08fa0367e000650b1325dc2d1e097f00078003c001a6810610825c7c00166175021e80cbc001e000200b3031d4081e00030df3a9a7513e44eaf000109718a5160129017c04661a1482087259c886aa3c0868e76de309ad582da46ce735f84ce9b3b808ba12a109a3c001e000b41d781a20519ac9f770c032ea8405c5e6f0000863fc000689810e04b6d44871e0003738d85ea4c10e08853443a733500a6a40733548463c000462f8450aa89f992ca647a046d8258c25840db6023781ee502565f1023983633c001025ef0b24095fc2c1e000212df800204f2808ef000482139cf0ce2f3af4603ba51790a8a94a1e278fc0010923213fe38ae0440a5e1274792163c001e000e11788114d95980b8153da196bc001a620f00000557c00109723546996f5448561eff719b2819949468f3904cf80034d1901f6f2bc7800141f0e1b820ab046e31c400018f00078001d05f8185d05678002c470ae4c8057f8003c001e000451d8809a516de000f00078003c000ed8602f7f8003c001e00092dbd23c6534fe000f000349570456412b86d078000ca25e000105a500e1406944f88541f801bc001e000f000780018c0a602cc66978001508ec9bc201cb083b83e5e0001410185f81359e000b1188070c5238c017f0005c6efc001e000f0fa78003043060e6f0000251791ade0003039f8003c00168d5f000780021483e000f000780031c0da251f0005c473c001e00050840b397c001e000f00078002829aec42f00078003c0450246a48fd3577c00020c1f000780031375e000f0004984a4b01a678f000780024b53c114f000038b8c19244b8f0005b8f3c001e000f0002051e189ca03380ba20a1d044880e8d082706d204f5e000670d78003c001e000f0001a38e025382655140881fe489aa98cf0004a43b550a48bf70d8304ec4c31c902267e68927c00080a3f0003a5c3500de000f0000b88bc00105dc96f5f8003c001623bf0007800282dbd181f000780008ca3e000f000780030152a23f8a6a697dfc00168d2d280f8003c0008682f00040a22037b6c80b087f80020197e0000489780038aec4a7cf0007899bc001e000b347d84da0b96cc92c6841026c0c5da18758ef78003c) else (0x78003c0008a54a70af8000d001c619b053ba83bc001e000f0004311fc001e000f0713054c84a0a5def000780024b75e000f0002b1d6caf4696cf00078003c001e000d0c5f889dc121e00060ed6a807d8d80d76f00038813c001e0002097500f60a35e000b63a1048682efe11df000159744181c17dd0fc908a141a0e07760f5d81109b44824054fd1874e1cd94e009518307fa9b5e82267235f8003c3a1e000f000780021231e000f0002c97bc00164c6f00078003c00061b2f00078000cb4da4e8d0ac016c3024be000d342623e3c2cde000e12caaa1d935be000a508780028a1de000f0005a6a24245e000f0000b7b3c001e000833f0a603c001e000f000200415ab5e0008091f8001d939e10bf00078001833fa13fa2adf8001dc6831e8f000419b12cb1e892403cf9a3694c049c2f00070568c1054916f0007800101dbe000f00059907c001e000f29c780028271e000f00078003c00121c50418db61e551085c8470fbb884c51ce859b65af80010a55e0005129d81240189e000f000181f502ede000f000781b49bdac0eb5061609d3c001e000913578002049be000f00078003c00045bf2200b0653c001407640f0600ffc000c0f5c11ef800213e4e1ccf00078003c00041eaf0006167b000548cef0002019b0c1b922305003a0b2546700607514708254145e000a05df800102d3c5c4f00078003c001e000f00032882633de00004ee78003c001e00044c8e32b7c35de0008061f8001042be000f00072326882149c7e6b71362fc001e0003af9f80020b03e00080f0f8003118de000d61c117d38095e00052a76b9d4422ae25d9922505cd8226a961e649f804fc00100e330b7f8000009eea7044bcf8001009185fcf00078003c001e000f0001913bc001e000f0007800342144a14c609780028aebe000f0001898302a1e000f0007800100ebe000d5095a2eeccdbe0003030a08f210ed4c2ff0004076fc001a9ca4329501d3e36f29e4c133801485c2fe00080c9685201407e000f00032707c001e000f0004a99b84fba26c745a6068ac4fde0e5f0001815bc001e000e03e78003c001e000f000780039311e00001421823fc00128e6f0002238704536e8ea8b6a97e7c001c09f24e478001d2c5e000f2013a823c001e000064a817624201c0bc0338f16fb848361f3f000191b88432ae1e06a0780018c48a4d80653584300807e0007015f04dc83b8264ae47d3087b0458e22dd409b0273c001e0b51112996b582b904a720a7f80030b802a2322ae801eb5126652762d8b37bb0353e0002134c85d74c79e0008048e159209ac0cc5c07fa375890eba069f0fb8040c180d098ed08128a3c438cc065c4367b2040ad66285941dc05fe10e9618c6286cb9b7c009221c374660207c0000c82f0000147009b2e0a8f0))))
def genData9 (j : Nat) : Nat := if 15 ≤ j then 0 else (if j<7 then (if j<3 then (if j<1 then (0x886ff384417f9c210bfce031dfe7018aff380c37f9c060bfce021dfe700caff380637f9c030bfce010dfe70082ff380217f5db21bfaed905fd76c42febb4c57f5da61bfaed305fd768cafebb4637f5da30bfaed10dfd76882febb4217f5d943bfaec995fd764c6febb2617f5d921bfaec905fd76442febb0437f5d820bfaec085fd7550efeba4657f5d231bfae9185fd744cafeba2637f5d130bfae790dfd73c82feb9e217f5ce62bfae730dfd73982feb9c657f5ce31bfae7185fd73886feb9c417f5ce10bfae690dfd73482feb9a217f5cc21bfae6105fd73042feb96c77f5cb61bfae5b05fd72cc6feb96617f5cb10bfae531dfd72986feb94c17f5ca43bfae518dfd728c2feb94437f5ca20bfae5085fd72442feb90c77f5c861bfae4305fd7210efeb90637f5c830bfae4085fd71d8efeb8ec57f5c760bfae3995fd71cc2feb8e417f5c663bfae3315fd71982feb8c877f5c632bfae3185fd71882feb8c217f5c463bfae2315fd71182feb88877f5c432bfae2185fd71082feb86c77f5c362bfae1b0dfd70ccafeb86637f5c321bfae131dfd7098afeb84c37f5c243bfae1195fd708c6feb84437f5c063bfae0315fd70186feb80877f5c032bfae018dfd70086fe3b6437f1db20bf8ed885fc76886fe3b4417f1da10bf8ec90dfc76482fe3b2217f1d821bf8ec105fc76042fe39e437f1cf20bf8e7885fc73886fe39c417f1ce10bf8e690dfc73482fe39a217f1cc21bf8e6105fc73042fe396217f1ca10bf8e4b0dfc72582fe392637f1c930bf8e4885fc72042fe38ac57f1c560bf8e2995fc714c2fe38a417f1c162bf8e0b0dfc704cafe382637f1c121fe6e0887f310843f983221fcc0d10fe404887f106443f881a21fc00910fd641107e721887f339621f98cb10fcc64887e572c43f299621f94c910fb661187d7318c7e7b9a65f3cd932f9e65197cd364cbe699661f34c930f3e8721f9d4310f7db04c1bdd8661ddec5316df6398efd384437e9c063bf4e0315fa70186fd380877e9c031bf2e110df97018efcb80c57e5c061bf2e021df9700c6fb38cc17d9c630bece3105f67118efb388c57d9c460bece221df6710c2fb388417d9c410beae3305f5718c2fab8c417d5c610beae231df57118afab88c17d5c443beae2185f571082f7ba4657bdd132bdee4b05ee72cc6f7396617b9cb10bdce531dee7290ef7390c77b9c861bdce4305ee7210ef7390657b9c831bdce4185ed748caf6ba2657b5ce32bdae598ded72cc2f6b96217b5ca63bdae521ded7218ef6b90c37b5c860bdae421ded720c6f6b90617b1c960bbce6315de73186ef398c1779cc20bbae6315dd73186eeb98c1775cc20b7ce831dbe740c6df3a0616f5d063b7ae818dbd740c2bf3a8875f5d4439fcec21cfe760c67f3b0613f9d8209faec21cfd760c67ebb0613f5d820) else (if j<2 then (0xfbc8f21fde47907ef23887f791c41fbc8d21fde46907ef23087f791841fbc8621fde43107ef21087f790841fbc8220fde40107ee72c43f738c65fb9c532fdce1197ee704cbf721463fb90a30fdc8498fee424c3f719621fb8ca61fdc65307ee328c7f719461fb8ca10fdc64b0fee32583f719263fb8c930fdc64887ee32043f713441fb89820fdc4290fee20483f6bb465fb5d932fdae9197ed744cbf6b9621fb5c632fdae2997ed708cbf6b8265fb59232fdac8997ed548cbf6aa265fb50a31fda85187ed424c7f6a1261fb4cb10fda6530fed32983f699463fb4ca30fda65087ed32587f6992c1fb4c931fda64987ed32443f699021fb49b21fda4d907ed268cbf693265fb49921fda4c907ed244cbf691e43fb48f20fda4710fed23883f691a43fb48d20fda4610fed23083f690c41fb48421fda42107ed20083f6392c1fb1c632fd8e2997ec708cbf638265fb09a20fd84c107df364cbef9b263f7cd930fbe6898fdf344c3ef99465f7cc930fbe6318fdf308c3ef39841f78c932fbc6298fde304c3eeb9841f74d943fba6c997dd364c7ee9b261f74d543fba6898fdd344c3ee99661f74c930fba64197dd310c7ee98061bfd8d61dfec6b06ff6298b7fb12c1bfd8661dfec1306fe760837f312c5bf98561dfcc0b06fd760837eb22c7bf58d61dfac6b06fd62d837eb12c1bf58862dfac230efd60182ffbb6437fddb20bfeed885ff768caffbb4637fdda30bfeed10dff76882ffbb4217fdd932bfeec98dff764c2ffbb2437fdd920bfeec885ff76086ffbb0417fdd810bfee9195ff748c6ffba4617fdd132bfee898dff744c2ffb9e437fdcf20bfee7885ff73886ffb9c417fdce10bfee6b15ff73586ffb9ac17fdcd21bfee6905ff73442ffb98437fdcc20bfee6085ff72c42ffb94217fdc961bfee4b05ff724c6ffb92617fdc910bfee4085ff7158affb8ac17fdc532bfee2985ff71482ffb82c57fdc161bfee0995ff704c6ffb82437f9db21bfced905fe76c42ff3b4437f9da20bfced085fe76486ff3b2417f9d910bfcec10dfe76082ff3b0217f9cf21bfce7905fe73c42ff39c437f9ce20bfce7085fe73486ff39a417f9cd10bfce610dfe73082ff398217f9cb63bfce5b0dfe72d82ff396637f9cb30bfce5885fe7298eff394c37f9ca60bfce521dfe728c6ff394617f9ca10bfce4885fe7218eff390c57f9c861bfce4305fe7210eff390657f9c831bfce4185fe72086ff390417f9c810bfce3b1dfe71d8aff38ec17f9c732bfce3985fe71c82ff38cc77f9c662bfce3305fe7190eff38c657f9c630bfce310dfe71882ff388c77f9c462bfce230dfe71182ff388877f9c432bfce218dfe710c2ff388437f9c420bfce2085fe70d8eff386c57f9c361bfce1995fe70cc6ff386437f9c263bfce1315fe70986ff384877f9c232bfce118dfe7) else (0xe424220fe906e082e6412e20749029080be401a1fef0fe887ecc3f211f6e0fa5c7c923dfb1ec48f45c794a3c331df70ee80765c3abc1d250e76072f039061c4a0e0886f6037501b420d6e069d8342019c50cccc657031f518900c12c5f102ed717178b58c59762c4015f90ae9055682a4b14fe8a698528c28cb14358a02c4f7a276f139089b044bfc259e12a8094084944245411c408ca045b4228c111608778422420460fc187c8c3daa1e870f13877643a081c380db606a8033ba191a0c5d061b0303c17be0bb805a6c2c0a15780a9085394295213e609be84c5025681266090c046e022d4111c0867041041fb00f78078c03ae01bd80d83068d032e818d80c1e05df02dc016440a7a0508826a0127e0861040981f140eee06a2031c817880b16052b026e8123c084c03c601ae80c18055e01d100b88048c01aa0000ffacaa1ffd644cbfeb2263ff59130ffac6887fd614c3feaa265ff55130ffa86b17fd43587fea1ac1ff50d10ffa82987fd31583fd90441fec8120ff621087fb10443fd83461fec1a20ff60d087fb064c3fd83241fec1910ff609187fb044c3fd81c21fec0d10ff4e110ffa20083fd08021fe80a10ff404887f970887fc90041fe44010ff20d187f906883fc83421fe41930ff20c907f906443fc82261fe40e10ff206887f802843fc01221fdddb10feeec887f773c43fbb9a21fddcb10feee4887f770443fbb1e21fdd8d10feec5887f762443fb99621fdcc910fee4310ff721487fb8b621fdc5a31fee2d10ff7164c7fb8b243fdc5910fee2918ff7144c7fb89e21fdc4d10fee25887f712443fb88421fdc4010fee0d887f706443fb81e21fdc0d10fee05887f702443fb3b621fd9d910fece7887f673443fb39621fd9c910fece3307f6718c3fb38c41fd9c420fecc7887f663443fb31621fd98910fec87887f643443fb19621fd8c910fec4210ff616c43fb0b221fd84f10fec26887f612c43fb09221fd84110fec0d887f606443fb01e21fd80d10fec05887f602443fabb621fd5d910feae7887f573443fab9621fd5c910feae3307f5718c3fab8c41fd5c420feac7887f563443fab1621fd58910fea87887f543443fa99621fd4c910fea4210ff516c43fa8b463fd45a21fea2c98ff516487fa8b221fd45131fea27887f513443fa89621fd44910fea20087f506c43fa83221fd40f10fea06887f502c43fa81221fd1db10fe8ec887f473c43fa39a21fd1cb10fe8e4887f463c43fa31a21fd18b10fe8c4887f443c43fa21a21fd0cb10fe864887f416c43fa0b221fd04f10fe826887f412c43fa09221fd01b10fe80c887f403c43fa01a21fd00b10fe804887ef768cbf7bb265fbdd232fdee8997ef734cbf7b92c1fbdc632fdee2997ef708cbf7b8265fbc9b21fde4d907ef268cbf793265fbc9921fde4c907ef248cbf792265))) else (if j<5 then (if j<4 then (0xc62c2304717968b92458d22ae3148189e844bee24cb11d888a5c436620bd0fec87cf43aba1b8f0d43865fc315a17db0ba885b642c9e15d70a9d852c4284e137909778494c2392111b084883fd41ed60ecf0722836a41a1a0c3b05d882c9c153a0a1304bb823241012074903448172409a6042501a9809bc033a00b8fff37fc53fca9fd4cfe347ee13f589f9bcfc757e063ee21f608fa927d103e695f254f8dc7c39be0b9ef9cf7777b993db91ecc0f5dc7aac3d351e8d6f40279c3bcc31e522f22878dfbc5c5e246f0a87804bbdcdde38eec57729bb761db02ed2a7672bb281d7baeb357558ba8b5d3d0e976747dba225d02ee778737a399c1cbd8e571727b391a5c7b8e34f716a38965c3cee1757078b8101bf54df536f7e37a05bbfadd046e0a36d45b51cd9b96c7b361a5afa6d73d6b5cb58d5ab50d5246a54b50b9a766d3656979b4a71a3b2d15e6871b41a19fdacf96679fb3b599cfece2866ed3360d9a7ccce766513317597e8cb8b659132ae594e8ca0264a8b22ed906ec7c563a9b1b858cf0c5f462d3315618a14c4866205b0f1986f0c333617730a15844ac1c560ae3045d8138bfeb5faaafbf97c76bded5ecfaf54579d0bc7f5e0b2eed976acbaf65d46ae8917376b95b5c7dae26d7076b7db5bbdadc496d52b6405af02d6016a40b4c05a302d001672eb32e5962ac97163e6b18a58682c07d5f00af2057602b9815beead8e5692ab35d5924abcf55862aa695450a9d154c62a3015030a794539129b094bfea5575269a916147cca37d518a28ad14496a1e250c1284ad41a8a086500a27e893e729ed04f33a77f93b2a9d2c4e61a71b1382a9bbe4da626b6934d099e44ccb26545320698be4c21a5efd2e7696c04b1e256e12a7a94cb4a3124f9d274493424975a49c1245691cb48ba243e5210e900347bfa3cc51dd88e9e472ca379d1ac68cdf463222f8116b88ae1454e22885134c89464480a22a9105e87cf43c521ccd0dca866a42fc215d10a4c84e14249a113907b88358416a20941039881484062200dcffe47fad3f991fb48fcf67e363edd9f56cfa087cbf3e149ef48f6f67a823cc91e288f07277d03bb81dab4ebd475303a201cd40e4c071dc38959c230dffe6f2a37339b768d9c26be8357c1a9d0d3e0696c34741a16ccfc067653367998e4cb586528325219080c74a633c31699893cc39661473061980fcbfac5f492f5097850bb205d392e71171e4b8205b952d9616ae8b49059df2cb6963ecb0ee57fc2bc995c84ad8256732b1295714aaee55292a57150a8a7a6537c299294b38a4a651f328c09443ca15e503d27e593d409d864e6c270f137409af24d2b266e931ac97e04ba225aa12bf4954c4a3424ea1258891e04890240f11eb08e6246da2346118f88bce459922a5913648928444f220510f148700433b217f90b0c850) else (0x229047a3a1c8e0602b13898481f0d8683014098441e0e0683014b91474391c0a450270803c1c0d83c10048180203f1f0f45e2e1685c2c150a41e080240c00f231087c3b1cc2611078312100781c0802000c100701c0802000c44200f07237188b0502612880381a0c854261207838180b542c150a04c241103c1808020016160a85026120881c080280800b0b0542813090440c0401000a0803c180b048200e0620200e0602812080381880b0542813090440e0400800a0803c1c0d03810040020200f0602c0e0401000808038180a038100400208642208d066320f074381b83c100481801e361188842200fc1e080240c00b0b0542813090440e0401000a0b0542813090440e0401000a0b0542813090440e0401000a22100783b1d0dc622c148984a200e868321609848200f0602d60b0542813090440f06020080058582a140984822070200a02002c2c150a04c241103010040028200f0602c120803818808038180a048200e06202c150a04c241103810020028200f0602c0e0401000808038180a0381004002074391c0cc5c2a140883c1c0b854200e84c220f0648200f0703412080381908824016100783016090401c0c8441200b08038180a048200e0642209005914823a1c8e0602713090361a0c0502611078381a0c0521d0882403010078381a090401c0c40401e0c0582410070310100703014090401c0c4114823d1d0e470301589c4c240f86c34180a04c220f07034180a5c2c150a04c241103010048100161007830160702009020024200e060280e04012040048582a14098482206020080050401e0c0581c0802001010070301407020080040582a140984822070220c02002c2c150a04c2411038100200282c150a04c241103a18080100161007830160743010040024200e060280e86020080048e87238180ac4e261207c361a0c0502611078381a0c0522510874330160a85026120881c0801001410078301607020080040401c0c0501c0802001045208f474391c0c05627130903e1b0d06028130883c1c0d060297a954d47e2a2c550d5a828d3f7e9e5d4e98a70a5361e9a194c7fa60252e4a96414adba534d28929389495ba479521ba8ff9478aa39551a9a8c7b45cba2bed14e289e74481a1f5d0e9a866942c2a1045046280513f929f67cf90a7b6b3d319e5fcf1c677ff3b969d9b4eb3674db3a1f9ce8ce4a6714b38189be0cdd866e0336989b0ecd7626adf350f9a534d08a6761333e996f4c96a63e3317f9898cc2da60bf301a97d8cbd225dbf2e769718cb7b25b192d2c9661cb16a57bf2b6d95824aa6e54ad2a1194e1ca58e51f52888941d49f6a4ee326ff935d4996a4bf525919294492b6487723f691cb48c924577224090e7484be407f1fbb8f9747b5e3cb91df38ec54748639b91c978df346d4234f719af8c95)) else (if j<6 then (0xe06228a22100783b1d0dc622c148984a200e868321609848200f0602d62210078391b8c05628128903e1c0c8602a120883c1c0c0582961d8e4602b14098481f0e068301509844200e06029128843a196231087639180a04c240e068301509844200e060290e8441201662b057a3b5c2c95a2a53a843c9b0ba50208d408c421f0ec72894421d0c48f85c2b1107c2e15098450e8441200d62b057a3b5c0c056a7130903e9b0d0612813088411a0c052a45208f474391c0c05627130903e1b0d06028130883c1c0d0602972210078391c0dc622c138984a200d8683214098481e0e0683016b910803c1c8dc622c140984a200e0683215098481e0e0602d5231087439198a4501d0e05424110803c1c8742209009918843b1c8cc54280f0702a13088401c8742209009110803c1d8e86e31160a44c251007434190b04c24100783016b0f87836170b056221007c2c15098482287422090090f85c2b1107c2e15098450e8441200d08038180a03810040020200f0602c0e04010008229047a3a1c8e0642d148a04e210e87036160a850200f070340e0401001a0b0542813090440e86020080058401e0e0681c080200103f1f0f47807430100400242c150a04c2411038100400287c2e158883e170a84c2207020080068582a14098482207020040050582a14098482207020080050401c0c0502410070310100783016090401c0c40401e0e0682410070310160a8502612088180802001444200f07237188b0502612880381a0c854261207838180b542c150a04c241103010040028200f0703412080381880803c180b048200e06202c150a04c241103810020028200f0602c0e0401000822100783b1d0dc622c148984a200e868321609848200f0602d60b0542813090440c0401000a0803c1c0d048200e0620200f0602c12080381880b0542813090440e0400800a0803c180b038100400207237180ac50261207c381a0c054261108038180a84c220f06588c421d8e4602813090381a0c054241108038180a83c120500588c421f0e87230158a04c240f87034180a84c220f0703014a8582a14098482206020080050401e0e0682410070310100703014090401c0c40582a14098482207020040050401c0c0501c0802001045208f474391c0c05627130903e1b0d06028130883c1c0d0602972210078391b8c05628128903e1c0c8602a120883c1c0c0582961d8e4602b14098481f0e068301509844200e0602a130883c196231087639180a04c240e068301509844200e0602a0f04814016231087c3b1c8c05628130903e1c0d0602a13088401c0c052a46210f87639180ac50261207c381a0c054261108038180a542c150a04c241103010040028200f07034120803818808038180a048200e06202c150a04c241103810020028200e060280e04010008) else (0x783417098401e0e0618160a85026120881808020014100783016090401c0c40401c0c0502410070310160a85026120881c0801001410078301607020080040401c0c0501c08020010391b8a0481c0c054220f07030160a34763a1b85c2c1309024100703412050038763a1b8401e090401c0c48ec74370803012080381890b04c24100781c080200121609848200c038100400247438148983a1a0b04c200f070341868582813090440f06020080050e8521d0b0401e0e06c26110783183b1306826100703015098441e0c60582813090440e04014040050e8521d0b0401e0e06c1e090280183b1306826100703015078240a0060ec7226120683013088401e0e06028d1d8e46e26120683013088401e0e0602c1478582813090440c040100090803c1c0d048200e0620200e0602812080381880b05026120881c0801001210078381a07020080040401c0c0501c080200103a1c098481a0c04c220f068301460ec72170a84c22090401c0d0481400d1d8e4200e048200e062076390803012080381880a84c22100701c080200121509844200c03810040024723814098381a0a84c200e06830c0a85026120881e0c0401000a1c8a038150803c1c0d84c220f063076260d04c200f0602e130883c18c0a85026120881c080280800a1c8a038150803c1c0d83c1205003076260d04c200f0602e0f0481400c1d8dc4c250d06426120803c1c0c059a150a04c241103010040024200f0703412080381880803c180b048200e06202a14098482207020040048401e0e0681c0802001010078301607020080040e46e26128683213090381a0c05980f07035128843a187078381a894421d0c383c180b44a210e861c1e0c05a251087430e0e06029128843a1870703014894421d0c38401e894421d0c30401c894421d0c304018894421d0c3034180b44a210e861c1a0c052251087430e0e05829128843a187078381a874220900383c1c0d43a1104801c1e0c05a1d0882400e0f0602d0e8441200707030148742209003838180a43a1104801c200f43a11048018200e43a11048018200c43a110480181a0c05a1d0882400e0d060290e844120070702c1487422090038dc4a19090391a0c05903912060220e468301440dc521d0b0401e8e46c261107831838140702a10478391b098441e0c60e8521d090401e8e46c1e0902801839140702210478391b078240a0060e44c1a098391a0c1c6e240c0441c8d0582881b8a43a160803d188b84c220f06306e260d04c208f0622e130883c18c1d0a43a120803d188b83c1205003076260d044208f0622e0f0481400c1c8994a1a4c84d240e0622ca1c0a0381508039188a84c220f06306e260d04c208e0622a130883c18c1c8a0381108039188a83c1205003076260d044208e0622a0f0481400c1c899481a4c04d22)))) else (if j<11 then (if j<9 then (if j<8 then (0x2290474391c0c8522813874381b0803c1c0d03a1a0902802a44200ec7437188a44c250e8683210078301607434120500548c421d8e4602813090381a0c0401c0c0501d0d0481401422100783b1d0dc622c148984a200e868321609848200f0602d128843a19a231087c3b1c8e0602b14098481f0e068301509844200e06029128843a19a231087c3b1c8dc602b14098481f0e068301509844200e06029128843a19a240d84622108803e0803a1a080280c00e1f8f87a38178b85a23110842e160a8500e868240a0098fc78371b0bc58231005c2c130901d0d048140111f0e45c2b1107c2e15098440e868240a00791c863f1d8e872381b8d05e2a1488c3c1d0b858200f44a210e865c8c421f0ec7238198b854281107838170a8401c894421d0ca8ec7237150983c1a0b84c200c44a210e863c88401e0e47037188b04e2612880361a0c8502612078381a0c05a251087433645208f474391c0c05627130903e1b0d06028130883c1c0d06029128843a19b2210078391b8c05628128903e1c0c8602a120883c1c0c05829128843a19a1b0d44622108803f0702811060280c00e208c83a1c0d8401e0e06c1e080240c00e200c43a1a0c8401e0c05c1e080240c00e210c0381a0c0401c0c0541e080240c00e1188842200f86c2e160a8520f04012060078d846200c85c2c130941e080240c00d1b0883e180b854261183c100481801a3d168842c150a04c2410078381a87422090080f45a210b0542813088401e0e06a1d088240203c160802c1309044200f0602d0e8441200f168842c150a0401e0e0681e0c8441200e160802c13090401e0c0581e0c8441200e1587c2a13088401c0c0501e0c8441200e0b0542812088401e0e0681c0802001a1609848200f0602c0e0401000b0a84c2210070301407020080058f058200b04c2410078301687422090070f8561f0a84c2210070301487422090070f8561f0a84c2210070301487422090070fc5e230b8582813090401e87422090070f85c220b8542813088401c87422090070d82e1309044200c43a1104802c782c100502612078381a0c05a1d0882401e3d1c0ac481f0c0502611078381a0c0521d088240243c1587c2a120883c1c0c058290e8441200f1d0e470170b05428090401c0d0481400e1d0e4701007824100703123a1c8e0200e048200e06242c150a04822100781c08020016160a8502411080380e0401000b1d0dc52250e8642c120803c1c0c059a160a85026120881e0c0401000b1d0a43a160803c180b84c220f063072280e054200e0602a130883c18c0b0542813090440e04014040058e8521d0b0401e0c05c1e0902801839140702a100703015078240a0060e86e29128743216090401e0e068301670e47028120703015088401c0d06028d1c8a0481c0c0542210070301458ec722a13) else (0x17098441e0c70e0501c0a8401c8d0602a130883c18d0b054281208a411e8e4681c080280800e1d0a43a140803d1c8d0602e0f0481400e1c8a03814080391a0c0541e0902801a391409038180a8441e0e468301460e450260e0682a13078391a0c2c2c150a048229047a391a060200800683c1c0d048200e061c200f47234180b048200e0628200e4683014090401c0c48582a1409045208f472340e0400800d078381a07020080038401e8e468301607020080050401c8d060280e040100091c0dc4e250d8642812078381a0c059a381389036180a0441e0e068301460e46e281207030150883c1c8d0602c14705826124823d188b048200e068240a0070401e8c4582410070310100622c12080381870803d188b03810040020200c4581c0802000e3a1c0994a1a4c84d240f06831166058281309045208f4622c0f06020080070dc521d0b0401e0e06a3117098441e0c70dc4c1a098401c0c4582a130883c18d0b050261208a411e8c4581c080280800e1d0a43a120803c1c0d4622e0f0481400e1d898341208038188b0541e0902801a3712864240d0602c71d0e44c240d060261107838188b051a160a04c24114823d188b03010040034200f07035188b048200e06281e0c058241007030e1007031160a048200e06242c1409848229047a311607020040068401e0e06a3116070200800503c180b0381004001c200e0622c1407020080048dc4a190903c1a0c05903a1c098481a0c04c220f06831160a346e251206430120883c1c0c05828c0a84c22904723114090401c0d0481400e08039188a048200e0620200c450241007030e1007231140702008004040188a0381004001c723813290349809a441c0d06228c0a850261208a411c8c4501e0c0401000e1c8a038150803c1c0d4622a130883c18e1c89834130803d1c0c05a2a130883c18e0a850261208a411c8c4501c080280800e1c8a038110803c1c0d4622a0f0481400e1d89834110803d1c0c05a2a0f0481400e1c8dc4c2552068329809849220e0602d1478e0481808834180a1c6e240c0441c0b050e150a04c241148239188a03010040034200f07035188a048200e0628200f0602d14090401c0c4838180a048200e061c2a14098482290472311407020040068401e0e06a311407020080050401e0c05a280e04010009070301407020080038e46e2612a9034194c04c249107034180b4520391c090301107034180a24723712060220e0602c144914823d1d0e47037190b45228138843a1c0d8582a140803c1c0d44a210e866c8a411e8e87238190b45228138843a1c0d8582a140803c1c0d44a210e866888401e0ec7437188b05226128803a1a0c85826120803c180b44a210e866874391c0401e0e06824100703163b1d0dc200f0602c120803818b1d8e4200e06028120803818a)) else (if j<10 then (0x4a1909034180b44a210e862c70240c0441a0c05225108743163712060220e05829128843a18b1c09c1e0e06c1e080240c00a1b8941e0c05c1e080240c00a1c8901c0c0541e080240c00a1e8b42c150a41e080240c00a1e0b02c130941e080240c00a1f0ac2a1308c1e080240c00a1c09c3614078381a87422090058e04e1b0a03c1c0d43a1104802c6e250c8481e0c05a1d088240163712864240f0602d0e8441200b1c8903011070301487422090058e4481808838180a43a1104802c8a411d0e4702f170b446221085c2c150a01e0c8441201422100763a1b8d85e2c118802e16098480f0642209009918843b1c8b856220f85c2a130881e0c844120111d0a43a160803d0e8441200a1c8a03815080390e8441200a1d8983413080310e8441200a1b8943212068301687422090058e0481808834180a43a1104802c6e240c0441c0b0521d088240163712864240f070301640e4481808838180a1c88401e0ec74371a0bc5429118783a170b0401f098441e0ca918843e1d8e47033170a850220f0702e150803a130883c1951e0b0401609848200f83c120500307c2b0f85426110803a0f0481400c1d8e44c1a098401e0e06123712060220e058287229047a3a1c8e06e34178a852230f0742e160803e130883c196231087c3b1c8dc54260f0682e1308032130883c1921e8b442160a85026120803e0f0481400e1f0ac3e1509844200c83c120500307228130703415098401c0c288a411e8e87238198b854281107838170a8401d098441e0ca910803c1d8e86e2a1307834170984019098441e0c90f45a210b0542813088401d078240a0070f058200b04c2411080320f0481400d1d0e452260e8682c130803c1c0c3072381b8401e0e06a25108743163a1c8e0200f07035128843a18b1c8dc200f0602d128843a18a1c8e06e100783016894421d0c58e8723808038180a44a210e862c723708038180a44a210e862872381b8401e894421d0c48e8723808039128843a1891c8dc200c44a210e862072381b83c1c0d0602d128843a18c1d0e4700f07034180a44a210e8630723707838180b05225108743161409848200f070350e8441200b0a04c2210078381a874220900585424110803c180b43a1104802c2813090401e0c05a1d088240161409844200e060290e8441200b0a84822100703014874220900585026120803d0e844120090a04c22100721d088240121509044200c43a1104802428130903c1c0d0602d0e8441200c0a04c220f07034180a43a110480302a120883c1c0c058290e8441200c0b054289047a391a090401c0d0481400e0803d1c8d048200e0620200e468241007030e1007a391a07020080040401c8d0381004001c72371409438190a8481e0e468301668582a1409045208f472340f06020080070e0521d0b0401e8e4683) else (0x6a1d088240203c160802c14098481f0c85a1d0882401c3e1587c2a14098441d0c8521d0882401c3f1788c2e160a85026120803d0e8441200f1f0b844170a8502611080390e8441200e1e0b04014098481b0c85a1d0882401a3d1587c281308836190a43a11048034763913490351809c44200f070321468dc4a190903c1a0c05903a1c09a481a8c04e220f068321460e470240c0441c0d060289231087c3b1c8e0662e150a0441e0e05c2a10074261107832a381386c240f07035188b83c12050034782c10050261207a3117078240a0068e04e1b0883c1c0d4622a0f0481400d1e8ac3e14098441c8c4541e0902801a1007036190a44a210e86241e0e06c3214894421d0c48582a140984822074301004002c2c13090440e860200800485426120881d0c04010009098482207020090200202a13090440e040120400483c1c0d0381004001c2a13088401c070200800483c180b0381004001c1c0c0501c0802000e3812060220d060290e8441200b1c09c3614078381a07020080058dc4a190903c180b0381004002c72240c0441c0c0501c080200163812060220d0602871b08c44211007c0e860200a0200307e3e1e8f05e2e1688c44210b8582a1403a18080200263f1e0d85e2c118802e16098480e86020080080f85c2b1107c2e15098440e86020080070d84622108803e070220c0501001836118802e16098480e04012040060d8441f0b85426110381004810018160a8502411080380e0401000b1f0b844170a8502611080380e0401000e0a03c1c0d03810040020240f0602c0e0401000808838180a03810040020763a1b85c2c130902410070321104803876390b8542611048200e064220900683c1c0d048200e061c76390803812080381880783016090401c0c3838180a048200e061c70240c0441a0c0522510874316270d8501e0e0682410070314250c8481e0c05824100703143912060220e06028120803818b1c0903011068301438d84622108803e080381a080240c00d1f8f0763a1b8d85e2c118802e16098480e06422090098f87639170ac441f0b854261103819088240203a1c8e0200e048200e06248c421f0ec7238198b854281107838170a8401c090401c0ca8e01e0e0682410070310370783016090401c0c40e41c0c0502410070310381386c280f07035128843a18b1c09c3614078381a894421d0c58dc4a190903c180b44a210e862c4e1b078381a07434120500284a19078301607434120500284818070301407434120500286e250c8481e0c05a25108743163912060220e06029128843a18b1c89030110703014894421d0c58b442160a8500e868240a0050b04016098480e868240a0050ac3e15098440e868240a0050e8521d0b0401e894421d0c50e4501c0a8401c894421d0c50ec4c1a0984018894421d0c50dc))) else (if j<13 then (if j<12 then (0x481808834180a1c6e250c8481e0e0602c81d0a43a120803c1c0d4622e0f0481400e1e0b040160a04c240f4622e0f0481400e1c8a038110803c1c0d4622a0f0481400e1f0ac3e150a04c220e4622a0f0481400e1d0a4200f8642e0f04012060058e450100743215078200903002c7e2f0b85a27120803e0f04012060068f85c170ac4e22100741e080240c00d1d0a43a120803c1d0c85a1d0882401a290e8401f0c8581e0c8441200b14070200e864280f06422090058401f0c8581c0802001010074321407020080040e4501c088401e0e864290e8441200d2390c763a9b8d054290f074200f03c190882402246210ec7233150a03c1c080380f064220900805826120803c0e040100090a84c22100701c080200123b1507826100783a1887422090060e4501c0883c1d0c85c290e8441200d1d8e4710c85225108743123a1c8e2190a44a210e86246e250c8481e0c058e3912060220e0602872290474391c0c8522813874381b0803c1c0d03a1a0902802a3f1f0f45e2e1688c44210b8582a1403a1a090280244119074381b0803c1c0d83c100481801c2311084401f0b8582a1483c100481801c3712864240f0602c71d0a43a160803c1c0d83c120500307e2f1185c2c150a04c25078240a0068e4501c0a8401e0e06c1e090280183e170882e150a04c23078240a00610c84411a0cc641e0e870368803a1a080240c011208d84622108803e8803a1a080240c00e1a0cc641e0e870370742811060240c00e1b0c84622108803f0742811060240c00e200c43a1a0c83e190b83c100481801a42180703418074321507820090300346c23100783a1a0c85a271283c100481801e361107c3c1c0d0602b1388c1e080240c00f1e0b040160a84c241107c321687422090078b04016098481f0c8581e0c8441200d1587c2a130883a190a03c190882401a160a04c241107c321607020080060542813090441d0c8501c080200183e1587c2a13090441d0c8521d0882401c3f1e0ec75371b0bc58231005c2c130901e0c844120131f0ec722e158883e170a84c2207832110480402c14098482207020080048542813090440e040100091b05c2c150984822108621d0882401a3c1587c2a120883a190b8521d0882401c45208f474391c0dc642d148a04e210e87036160a850200f07035128843a19b229047a3a1c8e0642d148a04e210e87036160a850200f07035128843a19a2290474391c0c8522813874381b0803c1c0d03a1a0902802a3f1f0f474391c0bc5c2d1188842170b0542807434120500548e431f8ec74391c0dc682f150a4461e0e85c2c1007a251087432e46210f876391c0cc5c2a140883c1c0b854200e44a210e8654462210874381b0b8582a1483c100481801e3d168842c150a04c2410078381a87422090080f45a210b0542813088401e0e) else (0x32140903c1c0d0602cc22100783b1d0dc622c148984a200e868321609848200f0602d128843a19a22100763a1b8c452261287434190803c180b03a1a0902802a44200f0763a1b8c4582913094401d0d0642c13090401e0c05a25108743343f1e0ec74371b0bc58231005c2c130901d0d048140132390c7e3b1d0e470371a0bc5429118783a170b0401e894421d0cb8ec74391b8a84c1e0d05c2610062251087432036118803a1a0c85c2c130941e080240c00f1e0b04016098482210078301687422090078d82e160984822100621d088240183a1b8a44a1d0c858241007838180b347639150983c1a0b84c200f07030c1c890301107030160a208c421f0ec7237180ac50261207c381a0c054261108038180a44a210e86688c421f0ec7230158a04c240f87034180a84c22100703014894421d0cc8f8561f0a84c2210070301487422090070f8561f0a84c2210070301487422090070e450240e0602a1108038180a2c7228120703015088401c0c05160f0602d128843a18708031128843a186078301687422090038401887422090030dc4a19090391a0c05903913068260e4683070a8482286422090038552813090450c84412009078391a894421d0c38401e0e46a251087431015090450e8440a0070aa50261208a1d088140120f072350e844120070803c1c8d43a110480201e0c05a251087430e100783016894421d0c403c180b43a1104801c200f0602d0e844120081b894321207234180b207226128683213090391a0c05960e06029128843a1870703014894421d0c3838180a43a1104801c1c0c0521d0882400e3912060220e468301440e570240c0441c8d0602891386c1e0e0681d0d0481400a168842c150a01d0d0481400a1c09c1e0e06c1e080240c00a1e8b42c150a41e080240c00a0b0542812088401e0e0681c0802001a46210f8763984c220f062470270d8501e0e06c1e090280163d168842c150a04c25078240a0060e04e1b0a03c1c0d83c1205002c7a2d108582a14098460f0481400c1c09c3614078381a894421d0c58e04e1b0a03c1c0d44a210e862c4e1b078381a07434120500285a210b0542810078381a074341205003874290e858200f07035128843a18c1c8a038150803c1c0d44a210e86307027078381b07820090300287a2d0b0542810078381b078200903003870270d8501e0e06a1d08824016381386c280f070350e8441200b1d0a43a120803c1c0d8642d0e8441200e1c8a038110803c1c0d864290e8441200e1d0a43a160803c1c0d43a1104803072280e054200f070350e8441200c1c09c3612078381b0c85a1d0882401a381386c220f07036190a43a110480346e250c8481e0d0602c81c89a481a8c04e220e068321458dc4a1909034180b1c70269206a301388834190a28723812060220e068301448e)) else (if j<14 then (0x43141509044200f0721d08824014154a04c2411080390e8441200b1c0dc4e250d8642812078381a0c059a381386c280f0703471b89432120783016894421d0c5894320f0602c0e868240a0050dc4a190903c180b44a210e862c58200b04c24100783016074341205003874290e858200f0602d128843a18c1d89834130803c180b44a210e86306e2507830170782009030028782c0b04c2410078301707820090300386e250c8481e0c05a1d088240163b130682610078301687422090060dc4a190903c1c0c05903b1c8984a1a0c84c241007838180b34723712060220e0602c1448dc481808838160a1c72240c0441c0c05225108743163912060220e06029128843a18b1c8903011070301487422090058e4481808838180a43a1104802c72240c0441c0c050e3912060220e0602871c8dc200f0602d128843a18a1d8e5703708031128843a18a0a848221007830168742209005855281309044200c43a1104802c72371409438190a8481e0e468301668e450260e0682a130803c1c8d06183912060220e0602a130883c18b1c89030110703015078240a0058e4481808838180a1c70240c0441a0c050e15090450e86422090040552813090450e86422090050e4501c0a83c1c8d44a210e862c72280e054200f07235128843a18c0a8482287422090280202a940984822874220902802872280e0541e0e46a1d0882401639140702a10078391a87422090060dc4a1909034180b1c72370803c180b44a210e862876395c0dc200c44a210e86282a12088401e0c05a1d08824016154a04c2411080310e8441200b1c8dc50250e0642a12078391a0c059a3914098381a0a84c200f072341860e4481808838180a1c723708038180a44a210e862876395c0dc200e06029128843a18c0a848221007030148742209005855281309044200e060290e8441200d1c8a0481c0c054220f07234180a3072b81429c481c4d8602a94088401e0e46830148910803c1d8e86e31160a44c251007434190b04c24100783016894421d0cd0ec722a1307834170984018894421d0c70f058200b04c24110803c180b43a1104803c2e13088401887422090048e86e29128743216090401e0e0602cd1d8e454260f0682e13080381858e4481808838180a84c220f062c72240c0441c0c0541e090280163912060220e0602871c0903011068301438f87836170b056221007c2c150984822874321104804c7cbd1e0b856220f85c2a1308a1d0c84412010231087c3a1cae06e33170a450220e8702c150803c1c894421d0cb918843e1d8e872b8198b854281107838170a8401c894421d0cb0d844200f8582a13090450e844120500708942200f85c2a1308a1d088240a00d1f0b844160aa5024110803c1c87422090078f85c220b8582a9409844200e43a1104803c70271286c) else (0x6c2d160ae43208fa240e860220e0501801e411188842200f874381b8b456288803a1a080240c0131b08c401d0d0662d13892200e8682009030040441f0e068311589c451007434100481801e3c0b8582a1309046210c43a190882401c3b5b85c2711080300e868240a0060c84622108803e1d0e06e2d158a41d0a044180903004c6c220f87034188ac4e230742811060240c0101ece04622108582a1403c19088240a00e1f8f26e36118802c130901e0c84412050078fa72220f854261103c19088240a00d1b0802e160a84c2411884310e84412050078d834990b84e22100641e080240c00d1dce42e134904018078321104803070271206c30140883c1c0d06028c1c09c3614078381a38dc4a240c860241107838180b05183712864240f0602c7120601c0c0501d0d0481400a1c89030110703014894421d0c58e4481808838180a44a210e862c561f0a84c22100703014074341205003872280e054200e06029128843a18c1d898341308038180a44a210e86307224070301507820090300287c2b0a84c22100703015078200903003872240c0441c0c0521d088240163b130682610070301487422090060dc4a190903c1c0c05903812060220d0602871b89030110702c1438e450240e0602a11078391a0c05183a5c0a54e260ea6c34164a04c200f072341880dc4a190903c180b1c70271206c30140883c1c0d06028c1b89448190c048220f07030160a308c421d8e4602813090381a0c0401c0c0501d0d04814014231087c3b1c8e0602b14098481f0e068301509844200e06029128843a19a231087c3b1c8dc602b14098481f0e068301509844200e06029128843a19a1f0ec722e158883e170a84c2207434120500408c421f0ec7238198b854281107838170a8401c894421d0ca8ec7237150983c1a0b84c200c44a210e863c6c220f87034180b854261183c100481801e3e1587c2a13088401c0c0521d0882401c360b8542612088401887422090060e44818088391a0c05103a5c098481a0c04c220f468301460dc4a190903c180b44a210e862c76260d04c200c44a210e86286e250c8481e0c05a1d088240163b1306826100621d088240143712864240f070301640ec72260d04c200e06103b1c8dc4c2512068321809848221007838180b0524391b8582a1309045128843a190882401c3b1cae06e170a84c22894421d0c8441200f1c8dc200f07225108743123b1cae06e10072251087)))))
def genIndex9 (j : Nat) : Nat := if 7 ≤ j then 0 else (if j<3 then (if j<1 then (0x3dfc000f0003c000f0001905ff0003c000f000040aff0003d84146169012c8421c81c19079bc000c061344766095ec23d04b91d3ebf000200d2b0cc28961f0003c000f0003c00054ccbc000f0001827746a871061f00031858f0003802c10107c000a0f434c5cf000302b7209cf583ef0197c000207c3c027f000283a8f0003c000f0003c0004412f1bd7d025e016006f7fc000f0002d468009a7c000606c8cc7fa514511bfb07158323605b3c00013003c0000504fc00012f37c000f04c941a4c0d6cc20694173c000f00020c4ce45d49445f0001810050fc29982f0003c00070697430d108a3c000a11a59436602ad1421e0c7e805ec501b445af0003c000b007c8c8320f4fc000c02ab539ee04d31042b0c30827fe711e82a7f0003c000f0003c00030af38c7ef00021c0880be59bd5107e3c000a112080d360df0896840d30546200c78941ff0003c000f0003c00000ce3c000b6e074282f00011c61f0003c0001600700edf000080ccb31e301e3d07f8823e7519c4303e0963daa88415b0315f00035c82e0ff1444040d65004be0517c00080b55803e8029ccbfcd0c668350d6103c00044e83c000568c28c28906eb926ff0003012bf0002940ff00031bfd82f81c00f3087fc000f0002c458703e311f6f0000538a71037c000340fbc00090a37410df6a0bcbda6503b8244749e5d470171d15970f0003c0008320ac33d7105ad8033612fc000b081fc00020ab9c26270ded03947067bc00014e07d2c1f0002497ff00034177146fbc00000f0e044dd30dbc000f31ba817bf0001c404891eb536df00018365f000180e2f00035057540059b4af00034426b0217c000e0b97c000f0003c0008066cc11c50cb7c0009112fc000400ff1187431c50141149db41df90eab0099e01b85c1016ecbc000a6e264109f0000c02520307264f9de4080c600900002f7c41c328a20008208004101200001c0101400091c17461c90001010c144138004a00c1830c21c33c76c330753e14170008501725a10018030620276314100108004000100600800b40b4424a16410423000cf28300e9c00430081625c31c50854463855401860000021802c110004000908a00118126208708900d15904610400004a04b2025004893c300084530310604b2ce5c100404a0011820010401c00cf00034008a00320d143340048a860400800800810060c514504800200001220f1e828518004130518190e1c80084102c834600315318b10118110e28614d0050890440430490050862451410040410412820030423c30820400c33c52420833811c81490410c20414401134401c20400850a300b0441870c50803072041c31c91831400001c70c120201500658200600f0c000c24024110208100508000004f2420402045c224018210100000e04520800c000040000100080) else (if j<2 then (0x8a9af07b592d6f0003c000b01ded412701198c19907efc000503c2c0b910f7bc259f01bc4be8f0003d987b400fc000320d7c000411e7c0006001fc000f00004067b0a52c2fff00018313f498c8c6446e8ec182650d7c000f00034c5330323d372f0001c1e1b0f73c00046710c23a40023c248a03c8c0bb36175815130b724284f000181da050b85b8b509e7c332e01e5c47f34e7fc000f0003c000f00025440f000283da06b985054c0f50c0d440226407df0002832af0003c000f0003c000f0003c00030937c000f0003d182b016ad04900d768367111cfc00040a4adc0ae505142df16754c0fb9105fc00010f9f5189860fe0456f0003c000f0003c000f00020288a094fc000f00019c5df00004222f00009447a4e8e1c3ce002c003ba702fc000100f6d1904084b84777096bc00060da7c000d49d7c000140fc0c24c2f2d01dcf00030397f000393d978f6f53f8111d244025025342d0c0905d38bd30e38a4aa6b5bc000a0bc854821103fc00035047c000f065c8192f0003c0009664ac25230650021b70c8bc000f0003c00050eaddadfc0a15120dd103bc000f0003c000b27d00451502780347f0001d1d5f00019415f00025230f0001cb725314413fdf0003c000f0000c832e0c63c000f00014058525729a74f00004170e0f1583e1f000281c6c27c7c000f0000420b307cc81a0e6142c36b00bc5cbbfb711bc000f000342194070d58545715b1b15f00030c3d46fc9c11f5073c41ea1613483f8f0003c0005036341897011640e370ef01bcc7049640dbb0e57c000f0000842ab706a0111e51afc000c11d7c000f0003c000f6b4c9aa9b012bc000f00039a85f0003c000f0002846816fdadc5c16c0f8386305eb03c9f0000c2d926637c000f0003434d550410396f0003c000f0003407af0003c000f00031989049e3c000f0003c00090737c000f00038b88d0e7e83a4a8f6882cd50e96045b10aec843d20e325282f0003c00023142cbb5f0002012f00c9a5051f0003819800c5bda33f0003846ff0003c00046e6fc000f00004317510b54c1fa0311c436f00035c17e4f554340e11c6984fb0ee68435f0003d35c74c0cc29ad01b7c000d051fc000f00004036f0003c0006094143a6f0003c000f00009315f0000c36c34f08483c51153003840ab4cc5d0710841d390871823904617c00020a5bc000204bac0d9c42a403acf0000005f950e903a3c302fc0002692fc000f00018467210c4036ef0003c00020b07c000f0003c000f0003c000505fbc000f03ce4352f0002dbc7807a75c7cf0000438bf6f05d84c10756038da0ba08247f00028472a4883c000f0000d8a9c70d443dba4e6c01b8e02450075b079f00305042d02767713fc00054ea9944c908d6d88b3045ac148a06ac402390adbc0009031e41f7c00e942bff00020470300afc0009) else (0xf0003c000f0003c000b061e147880406c0a4f0003c000f000282fcf00018078771b2c333d01235adef0c77c00020037c000f0001007cc0347c000302cf8056a31a49c09f0003c000f0003c000709b1831a92a76026df0002dbd6f0003c000f0003c000f0003c000f4b4fc000f0000c0221078892a97259fd39cf0003c00000087c000f0003c000f0003c000f0fb7c000a4f81c32f50e87c000f000101b0d6b860286e68d4c353c053501f5f0001810e2613a945df000103baf00001405f01abc000902814c1db093c0407f0003c000500b49857f057bc000102ffc000f0003c000b6a7bc00090e128bf5f0003c000803d7c000f0003c000c01fd4bd6f0002904fc10310bd9f00034aa580893c00036123419f801c602eee50c7c000a71cd8c2aa4b98837470bac41c7a4631826ac0de8d3c0d0ae5ca9924ecbc000f0003c00020aa19048f0003c000f0003c000f0003c000f0d27c000d270600e9f0003c000a00f3c00062f4ec274e0477c000e000e5a84f0002882cb1157c000b920c409df0003c0006040d8034908585861c6111c466910404291c02605186250f1dabab7075c00cc109481de6720341a9f49d2046d602e2c260791fa811a32f29d2a76664143739037740c530c2a817ce0ac24c2d4015e8b89e074ac2a2468c7d446c463a43e5010a7c000503f4412313137c00080826cc49a1093c000f0003c000f00008aa3f0003c000f0003c000a20f7c000d1088cbe9c01c2422db0c70c13bf000183faf000052dfe0e4bc000e0777c000e05031192307630962f4a13c000b683683b5111f4001190d3883f9d30180839011b98c31441381853a2bd54154d02a1c026a4f70c06370d1bc000f0003cc03f0000842ff000293d4f00015bab10d0fc000d5003c000e6633c000d1167c000505e0841ee270f0becf0003c000f00004012f0003c000f00020c34f00024339c0d3c401df0003c000c0d8bc000f000083886006f916fe0f440240e090d423684a144465310e41af186b03c000f0003c000a3207c000f0003c000c005bc000f0003c000f000142abf0003c000f0003c000f0003c00060ee203b326170c39cd04fbc000f007bc05c100dfc000f000002f5f00028964a2db7c0001505e504d5110fc000f000283c1205bb8150f07b3c000f000142a0b4eadc133f00034376f0ae0917d701a7c000f0000c16536604c0dff00018080609ef5c3fb2f0fc000c011f0062f0002641190e670c2144d33c00040f4bc000f0001d0608309953faf0003c000405cb082de0b9a9bfaf0003c000f00014175606a3c3ae30a2d92f1b05d3c000f000140fef000242a1b2f0a896a14fe48411f000303be003719bf9568f35b9f30a03c000a00254bed80bfbc000f000002e230800198850fffd2a8f00029856006dbc000f0003c00056e70c278f0002541850f7f))) else (if j<5 then (if j<4 then (0x3c000f0000e3c0f00024aa6e11779c0ff001a91c4e67c14325f0003c000e07cacc0d20a8f4104f00021ad4f0002006bf0003018af00024162f0000c32bb10c91c54851f38449f2cf69c0e0463d4c5420287c000f6ff34171f00038387f3157c124f000243eef0002904cb0ff7c000f00010230165bc09f3c02fbc3bbd2aad523ce259b5055f0003c2f602b9f0164b9106cc04c6165c1915487fc000404239991f4f5b8159b06f7c00004bccc364f048bc00094de65a32f0003c000f0000c07374b780270361550115f00014357f25c90c29f0003c000720d85985a256f0039d2f96827d16c0acc668117183279070bc000907f6846cb665bc000f00038aa4f000000043022fc00020ca10bb3f0003c000f0002c04cf0003c000f0001d2e1f00025c07c111fc000241e10060f0001825ef0003c00074f5f02106080b83891311cc17620f281172410ae01a2e1107c000f000142edf000213be86f608c74f00018c2ff00005af644f07c000a7123c00050c8141b4f612a41e5f0003c000f00014029f00002405f0003c000f0003c25bf00021a86f00024179200cfc000f0299d302f411bc000f0000d181a11e9c0f4703c51473c20ea895ef0003823402ef3c00050aa68005f00014203d718d53cdf000380e620b4d4c65f00038321e010bc000e29c24c5ef0000c16a151aac2b5502b3c000f00009c71220d1023bc0cf3c000608a5814b00a7bc000c0f1a421ef00035b79902e81be6a095541db20a7e4c43609850264a05a3c30ea4fb7c000308619c36205194428f0e77c00060b181bd2f00020052f0002828cd687c13bf005584271f00024287c089b443ee4a1b404fd2ebfc000f000202db40b595184f00014220f0003c000f00038211f0003c000f0002443b003ffc000f000213dde6ae7c272f0003c000f0003c00081117c000003abc00090813c000f0001c19050df7c000f0002d05ad054840daa0bcec19c002c3c000d07240281809529052709194342d2e6a4bffc03295bc8506df43e6b04c48be6f0003c000f0000534a00dc3c00016c39c25c42f73c000550094086d106fc000d01a34307607acc40860fb3c00092f17c054230689b77f0003c000f70fb185ff0002402ff00010c6342a79c46a707031c39d0f58141c84216402e93203c000f70de022ab70efc4619042843f330a0f0017771c0816df00014c75f0003c000e464d8378f0003c000f0000543ff0000508bf0003c000b0b7bc0003004fc000f000158b4f0f3c92b9c705bc000f0002c233b2f62c20af0003c3cb60f1fc00021053c0001414e42a5f0003c000d057fc000f0003c000f00004020220cdc112f0000828ed20e2c1b1f0000844f108535403008af5887000c9c960a6f72423204623c000b0b844302b0dfec04932f418a9fa068dc0b6e075e4bb450ed9d3e320213c360) else (0x3e256bc00040b2ec2c2f0003c000f0002427ef0003c000c0337c000f000202d1d0325020fe0e03c000c0897c00024164d3fcf0003c25dd4c07c000a7097c000f0003c000706e701bbb030a03f290e9fc0005000b416ff462f022184b37c000f0003c000f0002c13af00019c6df0001409c4107fd0472270110b4630f3c000f0000d41de31e91983f0003446bd04a3c00050464d8baa111a82aa54fff83d7d4c13c000f0003c000d91ec41a6c04788227302c94335d707a5424703928959e08c700cb90c27c000f00024354f00021096703a3c000e0fbd80c0f00c44293f0003c000f510b445f50d23c000f0003408e14636d98f06e03033e50b63c00030747c0006502b9232f0003c000f0003c000a0b9fc000f0003c000e0857c000f0003c000f0003d886971e684846617bc00030cfd0442a0aebc00014644937797062840181133835a6026b847ce5120cc7c304ff01aec013ac314508310351f0003438ef0003c000809150430f0003407b3064fc00010f37c000d02f7c01550ab3c000c07128153f0003c000f0003c000f00000452f0003c000431e4d407803568093f00004a36f00039971f0000d98b10cbbc0003270ac3b7f0003dbbd108b20305f0000825ff0003c000c046e4b9bf000141881616fd2d730807db88691a7524b810e3123320ef59471203b3c000b4bda0121f000102bdf0001423fd02888bc0d7211c2c4f022bc3e2b4f9e4bf600d9903f6c03184361f0003c40900c1a8358f0001986f72f6f02fdf0003c000f0003c000400a903fe1104b8142c03968383f0003c00076a8fc000b715fc000f0003c000704c3c000204f7c963f00004460f0003c000f0003c000f0003c00041077c000f0002034aa20c7c0002026e429df0001c301a04838c77207dbc000f00011231e308fc000f0002801a80b4883c8405af839886602c1a7245c7da2fc5153c0004113a8478f000293e6d6fe3882b50a9a43a9f0003c000f0003c00080fee409f60a27c00020c465aa5f0003c23cf0003c0002035f9a75e09af9c51f0000800a70c13c000801cbc0001099bc000a05a701cb606068421b4a789c6ff0003c000506d7c000f000283e4f00028136f0003c000c0b6bc028f6e748096f05f5415af0003c000f0003c00036b5fc000f00009174d0fd70355f00034480f00011986f0003c000f00038371f0003c000141794bbef02de40bce698e482ff0002504af0002c82ef016481afb0f5603e3d6f6444811063bcc05b0061c482f000301e0b016fc000e06fe018cf0573c000f000013d8b4c3a543e3519bd885f0001542d74aebc0e1650e58127a0ed382e3f0003c2ce550ee80a3d0834d995f0003c00060dd6024ea6bcf5bde50513c000a0db602cfb0bab9c7290f33c00070a3fc00050ca5539d60f13c000d11ee9993f0001c10765059c40bf000)) else (if j<6 then (0x5c4105f0207004340cefc000f00019984f0003c00060f6090ba909260c45c718bc0005060f42d730ad20114f0001c434f000301ff66e2bc000c4fb3c000a91f7c0002053cc0ebf00014be4f0003d847f0003c000f0003c000d06865183006f25bed202d7027c07073819670a6c0c4090e3c506fa0d7999bea10f0026710acbc000e0793c00000bd10368f0002daf7f0001cc6aa20c30400a06cfc00010053c000f0003c00090a28835cf0000541ef00021180f000181adf0003c00060b2bc00066148d234f0003c000f0003c000f000280ae30242184904f4bc000d120dd277d47c3c95df00022455f0003c00016f53c00032f8b4c13f0003c000f0003c000730e7c000d10298242f0000c2c8911fbc000e08750082f059fc000f00035479309bac14a60abfc000c055c4bc4e0bbe4051608bb8088f0003c000802b6427ae014fc00040b83445014143904140067c000f0c4bc30f8085f19f6f0002083768f9452f7f0003c000505569380f0003c000504ab43bff0003c000f0003c000f0003c000f000189f236d33c000b416f645f42fbbc3d9c2dd3c00050f3bc000d07d39c34f6650c3e0201408139f0000804400ace19bff0002032c10c01c263f00018958f00010444f0003c1d00704f018f7086bc000f00018092f0000d19570e4d4290309d41c19f0001142af0003c00084a87c00066b8200ee00e47c000f0003c000f0001433147087c3afb6c53c000f000013de44f7c0336c7193c00016c3f198e90ba7c000503f3c00083047dbc640fde53e2750ca4bf77109eda77e0c2c5c38a0383c000c0a71dc4ef0003c000e00d51bec84b53c000c0eb7c000152030be3f0003c000f0003c0003073bc000a0afb4a1ec1067c000f0003c000b043cd22ff0000a443507ebc000f00020199f0003c00050ddc13cc50eca8418f0003c42e70f02c31096e6bc000f0d06046460823c000869bc8110f00025388e6b07c000a0bc3c000f000382a4f000052a3f0003c000e30fe424c0094640ded03408be71095b1bdd8101b5c40b07518113c257e540b50996005d82f3fc000a0b268403f0000531410a645845f0002042340cd01a6df0002c0879045e9a3435112d196069d94c7330759c379145c040f6f00000186002c5035fd0b1fc000f0003c000f0002039087113c00056ad882faf0001482af0002c205802a4d2a59043282b1f0003c0009610f8324f0003c000f0003c000803e5db01f30cbc000907a3c000f0003c000005ffc000f000280cef0003439af0003c000105334c02b0bdd02ece4cf501ac34fcbc000709bd414980cdfc000c092fc000b610bc000f0000436aa5013c000f0003c000f000241c870255db04a46511c6086adfc0007020cc3824104c00d64057480e7d0b30542390731818530003c19aa51710237d2fcc13f6f0003c00090090417) else (0xc0a54104016a93c0008106bc000330bbc00054adbc000f0003c137f0003c000250a7c00031055842c86f0b02c3706abc066f046083725083b03f1f0307c000f0003c0009417483f430b9283eba118f413cd255fc000f0002843710e179c3af00034074a6d73c000d04d7c000f000002fbf0003c00070fa3c000f0003c000f4e27c000b2f47c000f0003cae830ec612b7804b60129f0001c08c36a9bc0003410fc000f0003c000f0002c180d07669baa850d383b010294c453d0039d2a4610815044b0d13c000d31c1044ab033fc000f0002c010f00039860f00029a79f0003c000f00031c7810157c000f0003c000f00015a2010f08d846f088f81efc6faec43aa08bf036f90e6fc000f0003d05856b92d30f04b80424aa0fabc00035195c33a411780c3ae0e89818d30c6f8b32b0073418b00e7bc000f000280764056fc000a0187c000b50e3c00017133c2f8f04e3c0004301fc000e48d7c10630b14c213f000252a6a0dfb01f9f1017c000705858238f000600b4f000141021023e8308f00018195c01f9c3a0f0003c000f0003c00056f37c000f0003416680fa7c000020efc00014117c000f0003c000f0001c268b0100d39a14fd05c06c2fee42c01050c80c3b01b28381f00019bf480f76c969307c7c00060a5fc00003033c000a421bda7830677c000f053bc000f0a6100ef810fec0faf00009b9ef0003c00040e2bc000f0003c000f0003c00000193c000f0003c000f0003c000f000393bd0314bc000f0003c000131ad8158d10cfc000f0001d42cb0b53c00032597c000a2bd1834b607f2d2c0f00034c10907bb5c451058d01bef0000041cb072a0345d6145c462f0003c00080d8e0bbb30137c000f0003c000d049bc000f0003c000f00028356f0003c000f0002142f96e81c08d949b682dd411))))
def genData10 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x1d9d1c9c1b8484038302010018767472706e12100e0c49d9d1c9c1b8484038312767472706e12100e0c48b0a8a09890883820100142c2a282624220e08040050b0a8a09890883820100148a827a747270645a52504e423a38362c2a28201e1c1ab22a09e9d1c9c1916949413908e8e0d8b0a8a08078706ac88807876746e6258524c4a403a34322c2624201e1816b0b0a8a098908838302010016747270645a52504e423a38362c2a28201e1c1a12100e0cb9d9d1b9896149312900e8d0c8b098908078605848403832e76726056504c483e3834302a2622201c181412100e0cb0b0a8a0989088382010080168a827472706452504e3a38362c2a28201e1c1a0e080400ba2201d9d1b989493128e8d0c8b098908078605838201002e8c84767260504c483834302a2622201c18140e080400b22201e1d9d1b9896149312900e8d0c8b098908078605ac8c847c76726056504c483e3834302a2622201c1814aa3211f1d9c98159413120f8e0d0c0a8988880706052a7e7c7a780e0c0804004a3a322a1a1209f9f1e9d9d1c9c04840383228e8886807e7876746e12100e0c6a3211f1d9c84840383126c464442403e0e0804020059f9f1e9797169191108b8b0a8a03820100227e786c5e5846402e2c26240e08040079f1715910f8b8a8988838201001a8e867e7674685e5452463c3a2e2c201e823211f1d9c99971514110f0e0b8a88072076544c3c342e26201848b0a8a0989088302010014201e1c1a12100e0c4080786058484038310201c181412100e0c40b0a8a0989088382008014201e1c1a0e0804004080786058382010010201c18140e080400422201e1c9c1b9896139312900d8d0c8a09890787068605ae8a827a74727060564e4c483e3634302826221e1c1a1814ba2201e1c9b98159412920f8e0c8c0a890887870605852c0000e080400203820100094e4a4b51227f53a49a74be248518c86b41e1f74efc72337a1a54c6c5db2c014a49a44ab23210b480c3d71c80d446342d714a09b448421f0fe076435c18b0b405141cc08701600a404c0130003ff63ffd8bff61ffd83ff32ffcc7ff30ffc87ff20ffc43fe63ff98bfe61ff983fe43ff8cbfe31ff8c3fe21ff883fe10ff58ffd62ff587fd60ff50ffd32ff4c7fd30ff487fd20ff443fc63ff18bfc61ff183fc43ff0cbfc31ff0c3fc21ff083fc10fdc43f510fb8cbed32)
def genIndex10 (j : Nat) : Nat := if 5 ≤ j then 0 else (if j<2 then (if j<1 then (0x89efc000e20b5634627b780b4a6de5579a07748409e000f16bf8ad3d52dc19f84474009a80ffe1cdf0005892fc3b5e000f000702371439e0009003889cbc001e000714e99b344261e000f00078003c2a28155272578003c06762b2520678827c001e00e5178c8b67c001e00020c7f8000007ccabcf0006825bc001e000f000089d3c001e000f4b0f8003845f8e54f0005bb7a014c625c4116f8003c001e000007c78003c1b961870575f80008277a6df16af78000c4102e30f00078001c0a7e000f00078003c000c1b8e52f708d7c527eadc70ce18587c001e23e604d78003c001e000415598517c000c28ff0001322a8b2d81af6017707f05023e0007672db80d0a01a101350f938801c3cc0067676d8593c000c05684445a98e040b49fbb70c20a9a081f6df6c205e853bd11be000e07b538d2c315c15fb0c18a8c7c001e0005735887835321c6b3274aa83d7c001e0009443780019b0f66f540cf78002d82de000b0867800245eee988a1302a8cc4278813981436873fc001e00084761030cd9bfe000212768613c001e000f0002876fc001e000f000605fd52bca61ed0ef780000424c06ae02ab024a026220612322508abc50946ef10faf80009505c06d434b53ac3c001e000e562fb23303d5e000005688bc99cf40044f000190d7c0006211401ec2aa24361e000208c8a6939913e1b3f00078000a5d9a620f00052a2701a0c070f6f7082f303a065c811765a61c85600215f000780039bf5e202f4f340914c0a1e221f000686859ac5802730a7b028902750ef640e75074a81a7e00036aef8003c001e000416d5aa0fc001e000f000203bb4321e000f00078003c001e000f00078000d3d1e000f00002ac6d427e000e08050a61c07ead63b0a6bb613c0016067e40a78003c001e000c6f1ba8ebc000e257406d90ba10165c2e7f00062043c001c1f6f0007a69bc0008e9ac0010a57fc00081dcf0002860bc000a6ebf0007896fc001c1ccb4c8c06678073e000910648177c0004232f000705b71cbc62bbf0005858fc0016d83b048e8a47c0018047755b780000b2e0a50f0002b9bdc517c20af00078003823180c6f0006b873006fa200792b1a9280903a413802c100560300b1c33080d11030c020804805414094208f0400412c600f14724174020302c1800724801820439873de0812c91035d804000a04200f08119250412a0c400000108b09b00d0c12430d338500c0ca18701e4c05090174860400001056000840c30010481c02460919c21c01080041c20102020021980015ca14100008204814100901e10308724004a0970500c01c044d1490811042000412c3b4708020124002308808210438d04a0461880c004402e00d0401075854040030c504108220070b00000e0810cd28258704b0012455400811800520c0080001142006044) else (0xc5e000f0005b73680fc80bd906af8003810840afb0e540419811000bbd0b778003c00141108126f80038544c9c4b166f8003d923e000f00000085545d8109c0bf60ab3c105e0000544300590195e0000044b2627c0000105f000780038093e000f00070bd3c001c09d308af800142086ade3027f800284b4c1be3055f800183630e1610abaa7ebc590005cf000380468566c9b030767090b95bbeaf6f0007800040dda00f10d32088f04d7e000f0005b6344b2b7277f0007800105c3e000f0007809041cbe0007020d09dfc0010425f00078003c001c29b56ddf8003c000cab0f00078003c00041a3f00078003441f0a1ef00078003c001e00011189a58312b500c98446780009b0ca08e8772fb3799dc42ceff0001363a91be8280f0007a9bcd3c7cd64816f780000ddc8868f0007800309ebe00066f8f8bafc001e000e12fb08b2825f62035119f0207c000ca4fd14578003c000ae04b018f800119dc8188570bec95440574a49f0001848bc0012ebcc67200b7f8596c5fee157b3bcf858fe000a00668363c000288a009743ba9dc43e000812870b07c001e000f00019813c000ca5df000401afc001a1e2f000238078258c2dc8b4ba8a70022d407870f2405c8c4d1e000f00078003c001e00026de68703c0006e9786b0a02e954400a30b0cd780009b4b0891f10d78002c1a5e000f00078000823980e9f00078002841de000f00078001c17c2c6452794b043c0004865f0004838f158d89fe96fef8003c0000254d14678003c00000b4c146f800343256dfff00030383c0016213f00040bd9c474c0f1a50c780021bcf62f04113f8003c21de000870dca8d3c001ee89f00078003c001a189f0007800304de2a95908578003c001e000f00078003c00121bb7131f8000c282aef5f000081c51d20e11af0007170f0389e000f008604cb816cae4ff0007800165dfe00004487800351c3e000c059f8000c49482ef80aa000b70441c9e590f8f8003c00140fae0a3d88991116821ef000532380ba58166f00028ba411ca2ef1301d780034159e00094c37800243e8804bd0e468b2bc38cedc9f15418afe8547e000e52d380c844f0ed5a2643780019c5c826630cc78003c001a09e81008805393dd811184fbba58d44bae9e9847332b0384e084f3e73a78003425600b5b026f8003c000409350daf8003c0016dfcf53af800101f320b96014819b0046ee0f060de093c343938224b75c78003c00041acc443f8003c1bbe27df00078000c3aec23ff00078003c00000138128b062f90254052909ea01914293e000b091f8000d315e000f00078b5bc001009cf0007033c83fbe000033bcbb33c001e000f00078001c24ca0a0b551e4a5b9d8d40c0315c780009597e000b76ef80039beaeec5f0006263bc001e00010045879e83ffa14aa08f706e7c0018176f0)) else (if j<3 then (0x780008248e00b2079205c241204aea843278003c0016d8a806178001010a6eb142f54ba5bc001c137c0ab4305fc001a69754c678003dcf7e000f0000017bc000a244f00060523c0014c12002b88b388471e000f0000b69b81afe000601ad88f3c001ce2fc028f8000036844344716d86945553e000f447b84a1dbcda06c5744081e6c563e000605fe338bc00100c8a0a83094d413fc1ef3510f800399fd410ff0003902adbd0414b4053b8b0bc000a1148112f8001143aea94b04da836b1de9e9e7f0007810bc0008121c0ca6ba6c5b122e82f00053a3fc001216fe976fabd4c532c009a0b54813b95c568fe113e1a3ad81146180403478003c0012c6d50fdf8003c000604371725b1c31de400ea012c48927c000a02ff0006004bc001e000f175536bfc001e000f000386a3c00122be011863ada19fba2edf00078000c267a2ccf00078003c001e00052c948573c001601ff00030a4a027e8a59f00058b0fc001e000f00060297c000a600070978003c001e00040902a9d3c000a2dda132d039a420400efa15278003438fa1ba84726037fc000619770115256fc0010059f00008aeb5c73e00001633a85bc001e000f2ca0b7c909e8605bf00078003c001e000d751780000c15426cc476927f1d5368207f000396c7cde9e000f0007380bc00160f7f0001b9c41316061ff00028306e5ef6ae5752a7800204fec135d6478a7f68431e000e32b507998ced440db97708a54502d223420202874dc2e6415276d8780000299e00080d70090382b40077f085f800285dde00094e478002802b6271b0c6b89e9403822e07063f8003c001c1e8f0002ba0fc0006048003eb322fc001e000b633f8003c0760e00f00078003c0008a04305baa7d7c001e000f067523ff0061e0005477f80010428e26da5516358201a9e000f0efbaae243374112904aa285fc001e000e0146180c4451e000f00050837c0010e492719780038155e000f0002846fc00082cff000729efc001e000406cf8003c00182196278f03449ca7c9fff000707bbc00101f9f00078003c001e000f00078003c0014e5af0003806f02ea2889f000780029387e000a5487800080316e35f0005823e0453e000a47033b438323e000605778000c81de000f00000920d1c4ac11012b78003dd65ac148769d098a80ec81f2c0b078000c48d2289011cb85088197e0008086f8003c0004a03f0005b9aa02d3ace3f000309fbc0008ea3f00030502855501c346c5c3a50559960ed415ac8af493ede000b6704854dd437ed88c73238a5d8270a959c0257a9ad5c3ae00a603af8001c5404196e039f8002535fe000b0a260757c001cea9267678003c001601aa0af78003c001e95df000682845b2001d8707dd3b078c166d852073805d10146e1ebe16c18b124ded821cc058a3791c477e4263376d36469b) else (if j<4 then (0x1e000f00078000c009e00084f9780020287e000c0e100b47c00169cdd54d4a727c001e00086c6228e6c15001d420433026304d3e29ff000780034593e000f0007800180f5e000f0006a94fc001e000f0002339902cfe000f01c4897bc0008655f000584f803f4018ef0005845e98cbe12a16ff58385c5282165e31af800282f149a5801e78003c001e000f00030ab5046ce2430062a0877c001e00070c348bd65d9742d03096c85b2803ca28ef00078003c001e000f00018adbc0008af4f0005a057c000a1c1f0005bb724507e000f0000b8c450dbe00010c2f800341c921ecf00033243c001e00010db22bc8023fe1292169f8003c001e00030d4f8003c0010813e0f1fa9c79ca1a0605719b8a859bcbe000e09b701be01320264453d2304fc001e0007075f8003c001e000f00078003c0012c15a67543567c001e0000022f8003400be0005089f8003c00120c4916a78003c00162a50547f8003c001e000a321d09e5c12ee21620f8128d4c24a4e5d540bc0aa41bef229e7775f8001456e6a2d6123a81615de1e00060cafb7a780cce000072c80987531eee75916df8a2303272ab2c1376356fc001aa2ff560f8003c001e000f00031bb3c001e0dec0ade2803c001e621211ef80000116c255f0006338554d5e2bcd14b3833790e061340477585dcc16040a42731e835805c62001e03e1049d4055e000611178001c5e7804cd032db84e8bfa225247544807680c780e2f000782e00483e000771d286f79b49e000f00078003c000a210f000603fb411828de594bf8003c001e000076078003c000824c100bd075bc001e000f0000a613c0008217f00071ac88bfe015df00032637c0008ded50d6b8476152ec159907e6018ac2c5e000b6447800053c4617bf000086ded3c9e000815cc81efc001e000f000286c884cf49bb90f2d0b89420e0259f00018563c000a168f5097800005ab80f3f02fb811a59d7e0005012f8003c001e000f0007aaf6c502c17cf00078003c001e000f0007800000e9e00070b8f800085cbe0002135605ebd385e000013b303d303c3cad0f0004357064ede0004643a8767c00101a2f0007887cc3efe02cb2e9d8035c5a4829a20f49170bc001e000f00060683c001e000a13af8003c000c0cc20a34872fc001e000804388083c001ed8f6103689cfc000e21b014178003c001e000c4b14387fc129e000b00cd0200c38be000f000298dbc001e290f000137efc0014867d153e0b150580a22b202a2299385cc4983f0d578003c00109857142f800343e7a9f18011f80d1d379e000067fb02a79abfa07250bcaa570d1d44108f00078003c00082ae707eb05afc001e000c0dff80008b27818c2471e074741fea22ef0000a8c8450fc24ff0005040fc000a1f880bec86af43fce181b569d8691c3da60368646f8003ad2de000f00) else (0x275e88677c001e000a034f800312c9e000f00078003c001e000947ec820c034fe000f00078003c001e000d0746800fc00))))
def genData11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def genIndex11 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x1e006493b03c004a8b4e9b7a95de00f007a23c01e09f00208291c2d9fb0780282be00460f803c01e2b8017803c00680c43f92bc00adf549e05dc18a2a52ab3a69c942274f386fc23481f06da7f00eace38a83a2932e24a752c81129c2d009e87b001a27c147801816aaa70ce853458a1a0857803c0020e707e897c018c9b11f803c01610f00434bc01021f00384bc01e00944f800153e00b50634e0c180ad00831fc002ee26ef80145dc1f202487442de00f0048a7c01e00f007803c00605f006870591e00a047803c01c030137803c00206f0078021a9e005527801431e002707800318e0ce1810000e350310f200042019589)
def generatedLevels : Nat → Packing
  | 4 => (3,7,7,0,0,5,0,genData4)
  | 5 => (77,6,7,0,0,10,0,genData5)
  | 6 => (433,5,7,0,0,13,0,genData6)
  | 7 => (656,4,7,0,0,16,0,genData7)
  | 8 => (1157,3,7,0,0,17,0,genData8)
  | 9 => (760,2,7,0,0,17,0,genData9)
  | 10 => (47,1,7,0,0,13,0,genData10)
  | 11 => (1,0,7,0,0,0,0,genData11)
  | _ => emptyPacking
def generatedIndex : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 3 27 2 9 2 3 genIndex5
  | 6 => lookupWord 58 345 6 14 7 3 genIndex6
  | 7 => lookupWord 273 1639 7 16 9 3 genIndex7
  | 8 => lookupWord 374 2249 7 17 10 3 genIndex8
  | 9 => lookupWord 478 2864 6 18 11 3 genIndex9
  | 10 => lookupWord 307 1842 6 17 10 3 genIndex10
  | 11 => lookupWord 23 139 6 13 6 3 genIndex11
  | _ => fun _ => none
def qF_ : Forest := ⟨509,11,fun i => generatedSamples[i]?.getD (0,0),generatedColumns,[[], [101], [84], [84,101], [100,101], [100]],generatedLevels,generatedIndex⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP4_0 : block qF_ 4 0 3 = true := by
  apply cellsBlock (ar := 5) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB4 : block qF_ 4 0 3 = true := genP4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP5_0 : block qF_ 5 0 1 = true := by
  apply cellsBlock (ar := 4) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP5_1 : block qF_ 5 1 1 = true := by
  apply cellsBlock (ar := 5) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP5_2 : block qF_ 5 2 75 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB5 : block qF_ 5 0 77 = true := (@block_merge qF_ 5 0 1 76 genP5_0 (@block_merge qF_ 5 1 1 75 genP5_1 genP5_2))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_0 : block qF_ 6 0 17 = true := by
  apply cellsBlock (ar := 5) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_17 : block qF_ 6 17 21 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_38 : block qF_ 6 38 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_134 : block qF_ 6 134 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_230 : block qF_ 6 230 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_326 : block qF_ 6 326 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_422 : block qF_ 6 422 11 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 1)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB6 : block qF_ 6 0 433 = true := (@block_merge qF_ 6 0 134 299 (@block_merge qF_ 6 0 17 117 genP6_0 (@block_merge qF_ 6 17 21 96 genP6_17 genP6_38)) (@block_merge qF_ 6 134 192 107 (@block_merge qF_ 6 134 96 96 genP6_134 genP6_230) (@block_merge qF_ 6 326 96 11 genP6_326 genP6_422)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_0 : block qF_ 7 0 1 = true := by
  apply cellsBlock (ar := 5) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_1 : block qF_ 7 1 96 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_97 : block qF_ 7 97 69 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_166 : block qF_ 7 166 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_262 : block qF_ 7 262 37 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_299 : block qF_ 7 299 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_395 : block qF_ 7 395 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_491 : block qF_ 7 491 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_587 : block qF_ 7 587 69 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB7 : block qF_ 7 0 656 = true := (@block_merge qF_ 7 0 262 394 (@block_merge qF_ 7 0 97 165 (@block_merge qF_ 7 0 1 96 genP7_0 genP7_1) (@block_merge qF_ 7 97 69 96 genP7_97 genP7_166)) (@block_merge qF_ 7 262 133 261 (@block_merge qF_ 7 262 37 96 genP7_262 genP7_299) (@block_merge qF_ 7 395 96 165 genP7_395 (@block_merge qF_ 7 491 96 69 genP7_491 genP7_587))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_0 : block qF_ 8 0 11 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 1)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_11 : block qF_ 8 11 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_107 : block qF_ 8 107 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_203 : block qF_ 8 203 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_299 : block qF_ 8 299 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_395 : block qF_ 8 395 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_491 : block qF_ 8 491 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_587 : block qF_ 8 587 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_683 : block qF_ 8 683 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_779 : block qF_ 8 779 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_875 : block qF_ 8 875 68 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_943 : block qF_ 8 943 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1039 : block qF_ 8 1039 58 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1097 : block qF_ 8 1097 60 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB8 : block qF_ 8 0 1157 = true := (@block_merge qF_ 8 0 587 570 (@block_merge qF_ 8 0 203 384 (@block_merge qF_ 8 0 11 192 genP8_0 (@block_merge qF_ 8 11 96 96 genP8_11 genP8_107)) (@block_merge qF_ 8 203 192 192 (@block_merge qF_ 8 203 96 96 genP8_203 genP8_299) (@block_merge qF_ 8 395 96 96 genP8_395 genP8_491))) (@block_merge qF_ 8 587 288 282 (@block_merge qF_ 8 587 96 192 genP8_587 (@block_merge qF_ 8 683 96 96 genP8_683 genP8_779)) (@block_merge qF_ 8 875 164 118 (@block_merge qF_ 8 875 68 96 genP8_875 genP8_943) (@block_merge qF_ 8 1039 58 60 genP8_1039 genP8_1097))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_0 : block qF_ 9 0 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_96 : block qF_ 9 96 20 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_116 : block qF_ 9 116 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_212 : block qF_ 9 212 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_308 : block qF_ 9 308 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_404 : block qF_ 9 404 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_500 : block qF_ 9 500 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_596 : block qF_ 9 596 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_692 : block qF_ 9 692 54 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_746 : block qF_ 9 746 14 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 1)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB9 : block qF_ 9 0 760 = true := (@block_merge qF_ 9 0 404 356 (@block_merge qF_ 9 0 116 288 (@block_merge qF_ 9 0 96 20 genP9_0 genP9_96) (@block_merge qF_ 9 116 96 192 genP9_116 (@block_merge qF_ 9 212 96 96 genP9_212 genP9_308))) (@block_merge qF_ 9 404 192 164 (@block_merge qF_ 9 404 96 96 genP9_404 genP9_500) (@block_merge qF_ 9 596 96 68 genP9_596 (@block_merge qF_ 9 692 54 14 genP9_692 genP9_746))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_0 : block qF_ 10 0 4 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_4 : block qF_ 10 4 43 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB10 : block qF_ 10 0 47 = true := (@block_merge qF_ 10 0 4 43 genP10_0 genP10_4)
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
  · decide +kernel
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
  lower_forest (g := qF_) (i := 0) (hints := 1027)
    (before_sound generatedKnown generatedPrior) genGeometry genTables
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_meta_57158.ForestCore
namespace PEqualNP.Outside.L_meta_57158
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds ForestCore
def graph (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0,3,1,3,0,4,1,4,2,4,0,5,1,5,2,5,4,5,0,6,1,6,2,6,4,6,5,6,0,7,2,7,3,7,4,7,5,7,6,7] : List ℕ).length / 2,(List.ofFn x).getD (([0,3,1,3,0,4,1,4,2,4,0,5,1,5,2,5,4,5,0,6,1,6,2,6,4,6,5,6,0,7,2,7,3,7,4,7,5,7,6,7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0,3,1,3,0,4,1,4,2,4,0,5,1,5,2,5,4,5,0,6,1,6,2,6,4,6,5,6,0,7,2,7,3,7,4,7,5,7,6,7] : List ℕ).getD (2 * i + 1) 0) false = true)
def coding : Fin 8 → Nat := ![0,1,2,3,4,5,6,7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def roots : List Sig := List.ofFn (fun i : Fin 8 => inputs.getD (coding i) zero)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def codedGraph : Sig := 0xfffffffffffffffffffffffffffffffafffffffffffffefefffffefefefeee00fffffffffffffffffffffffffffffffafffffffffffffefefffffefefefeee00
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
def upperGates : List Gate := [⟨.or, [2,0]⟩, ⟨.or, [6,5]⟩, ⟨.or, [7,1]⟩, ⟨.or, [10,0]⟩, ⟨.or, [9,4]⟩, ⟨.or, [12,3]⟩, ⟨.or, [12,7]⟩, ⟨.and, [13,11]⟩, ⟨.and, [8,14]⟩, ⟨.and, [4,9]⟩, ⟨.and, [5,6]⟩, ⟨.or, [15,16]⟩, ⟨.or, [19,17]⟩, ⟨.or, [20,18]⟩]
theorem upper_shape : ∀ g ∈ upperGates,(g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [upperGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem upper_sem : ∀ x : Fin 8 → Bool,
    Circuit.eval ⟨upperGates,21⟩ (List.ofFn x) = graph x := by
  decide +kernel
end PEqualNP.Outside.L_meta_57158
open PEqualNP.Outside.L_meta_57158 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_57158 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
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

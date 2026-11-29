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
namespace PEqualNP.Outside.L_meta_55623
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
  if m.testBit 8 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 0 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 1 &&& x 6) ||| (x 1 &&& x 7) ||| (x 3 &&& x 5) ||| (x 3 &&& x 6) ||| (x 3 &&& x 7) ||| (x 4 &&& x 6) ||| (x 4 &&& x 7) ||| (x 5 &&& x 6) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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
  if m.testBit 8 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 0 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 1 &&& x 6) ||| (x 1 &&& x 7) ||| (x 3 &&& x 5) ||| (x 3 &&& x 6) ||| (x 3 &&& x 7) ||| (x 4 &&& x 6) ||| (x 4 &&& x 7) ||| (x 5 &&& x 6) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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
end PEqualNP.Outside.L_meta_55623
namespace PEqualNP.Outside.L_meta_55623.ForestCore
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
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior506 : Lower true (varsX 506) (qG_ 506) 8 := by
  have h := lift_ok (u := true) (ms := ([16,66,83,84,118]).map swapRows ++ fixRows 128 0)
    (raw := varsX 506) (T := qG_ 506) (xs := [(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior499 : Lower true (varsX 499) (qG_ 499) 8 := by
  have h := lift_ok (u := true) (ms := ([33,67,84,118]).map swapRows ++ fixRows 128 0)
    (raw := varsX 499) (T := qG_ 499) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior443 : Lower true (varsX 443) (qG_ 443) 8 := by
  have h := lift_ok (u := true) (ms := ([33,67,84]).map swapRows ++ fixRows 8 0)
    (raw := varsX 443) (T := qG_ 443) (xs := [(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior442 : Lower true (varsX 442) (qG_ 442) 7 := by
  have h := lift_ok (u := true) (ms := ([16,66,83,84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 442) (T := qG_ 442) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior435 : Lower true (varsX 435) (qG_ 435) 7 := by
  have h := lift_ok (u := true) (ms := ([33,67,84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 435) (T := qG_ 435) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior379 : Lower true (varsX 379) (qG_ 379) 8 := by
  have h := lift_ok (u := true) (ms := ([33,67,84,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 379) (T := qG_ 379) (xs := [(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior378 : Lower true (varsX 378) (qG_ 378) 7 := by
  have h := lift_ok (u := true) (ms := ([16,66,83,84,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 378) (T := qG_ 378) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior371 : Lower true (varsX 371) (qG_ 371) 7 := by
  have h := lift_ok (u := true) (ms := ([33,67,84,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 371) (T := qG_ 371) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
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
  have h := lift_ok (u := true) (ms := ([33,50,84]).map swapRows ++ fixRows 144 0)
    (raw := varsX 504) (T := qG_ 504) (xs := [(inputs.getD 4 zero,64,80),(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,64,80),(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior498 : Lower true (varsX 498) (qG_ 498) 6 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 160 0)
    (raw := varsX 498) (T := qG_ 498) (xs := [(inputs.getD 5 zero,64,96),(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,64,96),(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior497 : Lower true (varsX 497) (qG_ 497) 6 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 160 0)
    (raw := varsX 497) (T := qG_ 497) (xs := [(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior496 : Lower true (varsX 496) (qG_ 496) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84,117,118]).map swapRows ++ fixRows 32 0)
    (raw := varsX 496) (T := qG_ 496) (xs := [(inputs.getD 5 zero,64,96)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,64,96)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior491 : Lower true (varsX 491) (qG_ 491) 7 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 194 0)
    (raw := varsX 491) (T := qG_ 491) (xs := [(inputs.getD 1 zero,8,10),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior490 : Lower true (varsX 490) (qG_ 490) 6 := by
  have h := lift_ok (u := true) (ms := ([67]).map swapRows ++ fixRows 160 0)
    (raw := varsX 490) (T := qG_ 490) (xs := [(inputs.getD 5 zero,8,40),(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,8,40),(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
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
  have h := lift_ok (u := true) (ms := ([33,50,84]).map swapRows ++ fixRows 128 0)
    (raw := varsX 488) (T := qG_ 488) (xs := [(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior483 : Lower true (varsX 483) (qG_ 483) 6 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 130 0)
    (raw := varsX 483) (T := qG_ 483) (xs := [(inputs.getD 1 zero,64,66),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,64,66),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior482 : Lower true (varsX 482) (qG_ 482) 5 := by
  have h := lift_ok (u := true) (ms := ([84,117,118]).map swapRows ++ fixRows 32 0)
    (raw := varsX 482) (T := qG_ 482) (xs := [(inputs.getD 5 zero,64,96)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,64,96)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior475 : Lower true (varsX 475) (qG_ 475) 7 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 146 0)
    (raw := varsX 475) (T := qG_ 475) (xs := [(inputs.getD 1 zero,8,10),(inputs.getD 4 zero,1,17),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10),(inputs.getD 4 zero,1,17),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior474 : Lower true (varsX 474) (qG_ 474) 6 := by
  have h := lift_ok (u := true) (ms := ([67]).map swapRows ++ fixRows 144 0)
    (raw := varsX 474) (T := qG_ 474) (xs := [(inputs.getD 4 zero,2,18),(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,2,18),(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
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
theorem prior472 : Lower true (varsX 472) (qG_ 472) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,117,118]).map swapRows ++ fixRows 16 0)
    (raw := varsX 472) (T := qG_ 472) (xs := [(inputs.getD 4 zero,64,80)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,64,80)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior467 : Lower true (varsX 467) (qG_ 467) 6 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 130 0)
    (raw := varsX 467) (T := qG_ 467) (xs := [(inputs.getD 1 zero,16,18),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior466 : Lower true (varsX 466) (qG_ 466) 5 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 128 0)
    (raw := varsX 466) (T := qG_ 466) (xs := [(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior459 : Lower true (varsX 459) (qG_ 459) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 130 0)
    (raw := varsX 459) (T := qG_ 459) (xs := [(inputs.getD 1 zero,8,10),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior458 : Lower true (varsX 458) (qG_ 458) 5 := by
  have h := lift_ok (u := true) (ms := ([67]).map swapRows ++ fixRows 128 0)
    (raw := varsX 458) (T := qG_ 458) (xs := [(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior456 : Lower true (varsX 456) (qG_ 456) 4 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,117,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 456) (T := qG_ 456) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior451 : Lower true (varsX 451) (qG_ 451) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84,117,118]).map swapRows ++ fixRows 2 0)
    (raw := varsX 451) (T := qG_ 451) (xs := [(inputs.getD 1 zero,64,66)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,64,66)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior450 : Lower true (varsX 450) (qG_ 450) 4 := by
  have h := lift_ok (u := true) (ms := ([84,117,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 450) (T := qG_ 450) (xs := [])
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
    (raw := varsX 440) (T := qG_ 440) (xs := [(inputs.getD 4 zero,128,144)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,128,144)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior434 : Lower true (varsX 434) (qG_ 434) 5 := by
  have h := lift_ok (u := true) (ms := ([118]).map swapRows ++ fixRows 32 0)
    (raw := varsX 434) (T := qG_ 434) (xs := [(inputs.getD 5 zero,128,160)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,128,160)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior433 : Lower true (varsX 433) (qG_ 433) 5 := by
  have h := lift_ok (u := true) (ms := ([16,118]).map swapRows ++ fixRows 32 0)
    (raw := varsX 433) (T := qG_ 433) (xs := [(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior427 : Lower true (varsX 427) (qG_ 427) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 130 0)
    (raw := varsX 427) (T := qG_ 427) (xs := [(inputs.getD 1 zero,8,10),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior426 : Lower true (varsX 426) (qG_ 426) 5 := by
  have h := lift_ok (u := true) (ms := ([67,118]).map swapRows ++ fixRows 32 0)
    (raw := varsX 426) (T := qG_ 426) (xs := [(inputs.getD 5 zero,8,40)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,8,40)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior419 : Lower true (varsX 419) (qG_ 419) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84,118]).map swapRows ++ fixRows 2 0)
    (raw := varsX 419) (T := qG_ 419) (xs := [(inputs.getD 1 zero,128,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,128,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior411 : Lower true (varsX 411) (qG_ 411) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 18 0)
    (raw := varsX 411) (T := qG_ 411) (xs := [(inputs.getD 1 zero,8,10),(inputs.getD 4 zero,1,17)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10),(inputs.getD 4 zero,1,17)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior410 : Lower true (varsX 410) (qG_ 410) 5 := by
  have h := lift_ok (u := true) (ms := ([67,118]).map swapRows ++ fixRows 16 0)
    (raw := varsX 410) (T := qG_ 410) (xs := [(inputs.getD 4 zero,2,18)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,2,18)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior403 : Lower true (varsX 403) (qG_ 403) 5 := by
  have h := lift_ok (u := true) (ms := ([16,118]).map swapRows ++ fixRows 2 0)
    (raw := varsX 403) (T := qG_ 403) (xs := [(inputs.getD 1 zero,16,18)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior402 : Lower true (varsX 402) (qG_ 402) 4 := by
  have h := lift_ok (u := true) (ms := ([118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 402) (T := qG_ 402) (xs := [])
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
theorem prior395 : Lower true (varsX 395) (qG_ 395) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 2 0)
    (raw := varsX 395) (T := qG_ 395) (xs := [(inputs.getD 1 zero,8,10)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior394 : Lower true (varsX 394) (qG_ 394) 4 := by
  have h := lift_ok (u := true) (ms := ([67,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 394) (T := qG_ 394) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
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
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 80 0)
    (raw := varsX 377) (T := qG_ 377) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior376 : Lower true (varsX 376) (qG_ 376) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,84]).map swapRows ++ fixRows 16 0)
    (raw := varsX 376) (T := qG_ 376) (xs := [(inputs.getD 4 zero,64,80)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,64,80)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior370 : Lower true (varsX 370) (qG_ 370) 5 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 32 0)
    (raw := varsX 370) (T := qG_ 370) (xs := [(inputs.getD 5 zero,64,96)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,64,96)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior369 : Lower true (varsX 369) (qG_ 369) 5 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 32 0)
    (raw := varsX 369) (T := qG_ 369) (xs := [(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior363 : Lower true (varsX 363) (qG_ 363) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 66 0)
    (raw := varsX 363) (T := qG_ 363) (xs := [(inputs.getD 1 zero,8,10),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior362 : Lower true (varsX 362) (qG_ 362) 5 := by
  have h := lift_ok (u := true) (ms := ([67]).map swapRows ++ fixRows 32 0)
    (raw := varsX 362) (T := qG_ 362) (xs := [(inputs.getD 5 zero,8,40)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,8,40)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior360 : Lower true (varsX 360) (qG_ 360) 4 := by
  have h := lift_ok (u := true) (ms := ([33,50,84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 360) (T := qG_ 360) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior355 : Lower true (varsX 355) (qG_ 355) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 2 0)
    (raw := varsX 355) (T := qG_ 355) (xs := [(inputs.getD 1 zero,64,66)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,64,66)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior347 : Lower true (varsX 347) (qG_ 347) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 18 0)
    (raw := varsX 347) (T := qG_ 347) (xs := [(inputs.getD 1 zero,8,10),(inputs.getD 4 zero,1,17)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10),(inputs.getD 4 zero,1,17)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior346 : Lower true (varsX 346) (qG_ 346) 5 := by
  have h := lift_ok (u := true) (ms := ([67]).map swapRows ++ fixRows 16 0)
    (raw := varsX 346) (T := qG_ 346) (xs := [(inputs.getD 4 zero,2,18)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,2,18)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior339 : Lower true (varsX 339) (qG_ 339) 5 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 2 0)
    (raw := varsX 339) (T := qG_ 339) (xs := [(inputs.getD 1 zero,16,18)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior331 : Lower true (varsX 331) (qG_ 331) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 2 0)
    (raw := varsX 331) (T := qG_ 331) (xs := [(inputs.getD 1 zero,8,10)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior330 : Lower true (varsX 330) (qG_ 330) 4 := by
  have h := lift_ok (u := true) (ms := ([67]).map swapRows ++ fixRows 0 0)
    (raw := varsX 330) (T := qG_ 330) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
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
theorem prior315 : Lower true (varsX 315) (qG_ 315) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 18 0)
    (raw := varsX 315) (T := qG_ 315) (xs := [(inputs.getD 1 zero,8,10),(inputs.getD 4 zero,1,17)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10),(inputs.getD 4 zero,1,17)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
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
theorem prior299 : Lower true (varsX 299) (qG_ 299) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 2 0)
    (raw := varsX 299) (T := qG_ 299) (xs := [(inputs.getD 1 zero,8,10)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior314 : Lower true (varsX 314) (qG_ 314) 4 := by
  have h := lift_ok (u := true) (ms := ([16,66,83,84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 314) (T := qG_ 314) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior307 : Lower true (varsX 307) (qG_ 307) 4 := by
  have h := lift_ok (u := true) (ms := ([33,67,84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 307) (T := qG_ 307) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
def generatedKnown : List (Nat × Nat) := [(506,8),(499,8),(443,8),(442,7),(435,7),(379,8),(378,7),(371,7),(505,7),(504,6),(498,6),(497,6),(496,5),(491,7),(490,6),(489,6),(488,5),(483,6),(482,5),(481,5),(480,4),(475,7),(474,6),(473,6),(472,5),(467,6),(466,5),(465,5),(464,4),(459,6),(458,5),(457,5),(456,4),(451,5),(450,4),(449,4),(441,6),(440,5),(434,5),(433,5),(427,6),(426,5),(425,5),(424,4),(419,5),(417,4),(411,6),(410,5),(409,5),(403,5),(402,4),(401,4),(395,5),(394,4),(393,4),(377,6),(376,5),(370,5),(369,5),(363,6),(362,5),(361,5),(360,4),(355,5),(353,4),(347,6),(346,5),(345,5),(339,5),(338,4),(337,4),(331,5),(330,4),(329,4),(315,6),(313,5),(299,5),(297,4),(314,4),(307,4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem generatedPrior : Known true generatedKnown := by
  intro e h
  simp only [generatedKnown, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prior506
  · exact prior499
  · exact prior443
  · exact prior442
  · exact prior435
  · exact prior379
  · exact prior378
  · exact prior371
  · exact prior505
  · exact prior504
  · exact prior498
  · exact prior497
  · exact prior496
  · exact prior491
  · exact prior490
  · exact prior489
  · exact prior488
  · exact prior483
  · exact prior482
  · exact prior481
  · exact prior480
  · exact prior475
  · exact prior474
  · exact prior473
  · exact prior472
  · exact prior467
  · exact prior466
  · exact prior465
  · exact prior464
  · exact prior459
  · exact prior458
  · exact prior457
  · exact prior456
  · exact prior451
  · exact prior450
  · exact prior449
  · exact prior441
  · exact prior440
  · exact prior434
  · exact prior433
  · exact prior427
  · exact prior426
  · exact prior425
  · exact prior424
  · exact prior419
  · exact prior417
  · exact prior411
  · exact prior410
  · exact prior409
  · exact prior403
  · exact prior402
  · exact prior401
  · exact prior395
  · exact prior394
  · exact prior393
  · exact prior377
  · exact prior376
  · exact prior370
  · exact prior369
  · exact prior363
  · exact prior362
  · exact prior361
  · exact prior360
  · exact prior355
  · exact prior353
  · exact prior347
  · exact prior346
  · exact prior345
  · exact prior339
  · exact prior338
  · exact prior337
  · exact prior331
  · exact prior330
  · exact prior329
  · exact prior315
  · exact prior313
  · exact prior299
  · exact prior297
  · exact prior314
  · exact prior307
def generatedSamples : Array (Bits × Bits) := #[(BitVec.ofNat 152 (0xff00070076c2133301011c38c004c01308f673), BitVec.ofNat 152 (0xff152052080000000303044940044011005231)),(BitVec.ofNat 152 (0x1801810420cc060603c70407101c34cb9c), BitVec.ofNat 152 (0x5762762a40000047474d4d4405101414c294)),(BitVec.ofNat 152 0, BitVec.ofNat 152 0),(BitVec.ofNat 152 (0xff00e00e09c84c0f0808e007c0980260c70c1f), BitVec.ofNat 152 (0x280980940000001818209280880220410c0a)),(BitVec.ofNat 152 (0x30030021080f0303003f808e02380f80fe0), BitVec.ofNat 152 (0xa89d89d5800000b8b8b2b288a02280e80d40)),(BitVec.ofNat 152 (0xc00c00c210f00c0c0fc000f003c00fff000), BitVec.ofNat 152 (0xc2d62d63c00000e4e4db240d003400bea000)),(BitVec.ofNat 152 (0xf000fff001f00000ff000030003fff000000), BitVec.ofNat 152 (0x3e0555000000001000094a000000)),(BitVec.ofNat 152 (0xffff00003e0000ff0000003fffc000000000), BitVec.ofNat 152 (0x1faaa0000000022528000000000)),(BitVec.ofNat 152 0, BitVec.ofNat 152 0)]
def generatedColumns : List ColumnInfo := [(1,0,506,0,8),(8,0,499,0,8),(64,0,443,0,8),(65,0,442,0,7),(72,0,435,0,7),(128,0,379,0,8),(129,0,378,0,7),(136,0,371,0,7),(2,0,505,0,7),(3,0,504,0,6),(9,0,498,0,6),(10,0,497,0,6),(11,0,496,0,5),(16,0,491,0,7),(17,0,490,0,6),(18,0,489,0,6),(19,0,488,0,5),(24,0,483,0,6),(25,0,482,0,5),(26,0,481,0,5),(27,0,480,0,4),(32,0,475,0,7),(33,0,474,0,6),(34,0,473,0,6),(35,0,472,0,5),(40,0,467,0,6),(41,0,466,0,5),(42,0,465,0,5),(43,0,464,0,4),(48,0,459,0,6),(49,0,458,0,5),(50,0,457,0,5),(51,0,456,0,4),(56,0,451,0,5),(57,0,450,0,4),(58,0,449,0,4),(66,0,441,0,6),(67,0,440,0,5),(73,0,434,0,5),(74,0,433,0,5),(80,0,427,0,6),(81,0,426,0,5),(82,0,425,0,5),(83,0,424,0,4),(88,0,419,0,5),(90,0,417,0,4),(96,0,411,0,6),(97,0,410,0,5),(98,0,409,0,5),(104,0,403,0,5),(105,0,402,0,4),(106,0,401,0,4),(112,0,395,0,5),(113,0,394,0,4),(114,0,393,0,4),(130,0,377,0,6),(131,0,376,0,5),(137,0,370,0,5),(138,0,369,0,5),(144,0,363,0,6),(145,0,362,0,5),(146,0,361,0,5),(147,0,360,0,4),(152,0,355,0,5),(154,0,353,0,4),(160,0,347,0,6),(161,0,346,0,5),(162,0,345,0,5),(168,0,339,0,5),(169,0,338,0,4),(170,0,337,0,4),(176,0,331,0,5),(177,0,330,0,4),(178,0,329,0,4),(192,0,315,0,6),(194,0,313,0,5),(208,0,299,0,5),(210,0,297,0,4),(193,0,314,0,4),(200,0,307,0,4)]
def genData5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x8818200000000000000000000000000000000000868100000000438088881e1dbd5cfc9c3bdb7b1aba59f99938d87817b756f69635d57443e38322c261300f882ecaba40b2a64887a41865498059532443d20b42a6902ca99221e905a1524c1654c910f482c6a9300b2a64887861685d52741952443c30b42ea902eca9221e185a1574850654910f0c2d0aba408b2a48878616849d5141952443b20c92cea82ca99221d9058d52641654c910e4c2d0a9320b2a64887251865619059532443928b42a6c82ca99221b9069957481654c910dc834ca9a40b2a64886e41a65498059532443720d32a4982ca99221a9869958481654c910d4c34ca9300b2a64886a51a66158059532443528d32b0982ca99221a9469953601654c910cf0768d4a40b2a64885741b2e6150595324429e1dc32e902ca992213d0ed5a25d9054c9109cc361d3aca932a48847c3b26a580595324423e0dd72e902ca992211f06cba8641654c910)
def genData6 (j : Nat) : Nat := if 4 ≤ j then 0 else (if j<2 then (if j<1 then (0x10dcc6554141954443671656416354910d9a65562419524c3669955890654910d9a5959241952443665955897654910d996556245952443665955852654520d99595925d952443665656491654910d9665563419524c3639955910655110d8d595945d954443635656511655110d5a6552741952443569954817654910d5a6495741952443565955c97654910d596552745952443565954857654910d5964957459524435399551d0655110d1b655625d95244346d656497654910d0f595945d9544433e198499054c910cf866120595324433e192619054c910cf864980595324433e120e4d8654910cf466136415324433d1984c1654c910cf464d86415324433d193601654c910cf462586415324433d189601654c910cece91984195244337198541654c910cdc56190595324433715064b8359510cda54990e0565482fc1a9481654c910bf06897641532442f61a5481654c910bd4e8d8754165442f51a5601654c910bd46953059532442e71a65416354910b9a6995241951482e67a75952654910b99e856549952442e39a65150650550af4e8d9760165442bb3a46498059510adc6958059532442b6ba36095059520abce998741954442af3a661d0654910abce8d6841952442a7ba361560589509f8e8997595024427e1a9481654c9109f868b97595024427e1a2e4d65409109f868b91595024427d3a8641654c9109f4e9998415324427d3a365d65811109f4e8d97595024427d3a3641654c9109f46a580595324427d1a94c1654c9109f468397595324427d1a0e4d654c9109f168b97595324427b3a465d65811109ec6939759604442771a0e5d565491099e68b93595065423f3a865d65811108fcea190595324423f3a6661054c9108fce8d98419524423f3a26610654d108fce81985d9544423f3a066176549108fc6a580595324423f1a8e5d65811108fc6a397595024423f1a8e4d65409108fc68f92601654423f1a2e4d80595108fc68398595744423f1a0e61655c9108fc68397619544423f1a0e5d86549108fc68393619524423e7a266176551108f5ea197595324423d7a366176551108f5e8d985d9524423d7a365f84595108f5e8d97e09654423d5a2e4d87595108ede91985d9524421f7a7661654c91087be89985d9544421dfa36617655110877e8d985d9524421dfa3647845d950877e8d91e09765421dda2e4d875951086fe91985d9524421bfa465f815952086fe9192e0d76543e4162541654c910e8c597805195444374192541654c910d986556241952443661656490654910d9465563419534436516564d0654d10d8c6556441954442f41a5481654c910b8c69b40559544427c1a9481654c910c6151d92a0e14c42b81a2a4e84dc1109d069494481324425c1a2a4f415c24196168a93e1d74c42391a8a5370cc910) else (0x4910f9458d5059532443e4563549654c910f8c6816551954443e3165d017655110f8c5954741954443e31655050655110f705c97641532443dc1205d9754c910f585d52741952443d61754817654910f585c9505d952443d61574850654910f5855d2045952443d61514817654910f5849d5141952443d61275411654910f58485505d952443d31745417655110f4c51d5045954443d31415417655110f1c5d95760165443c717655d6581110f1c5d95759502443c71675456540910f1c59d5059574443c7167541655c910f1c59d5059514443c71675416544910f1c5855059574443c7161541655c910f1a5952741952443c69654817654910f1a5895741952443c65755897654910f19595725d952443c656549d1654910f19595215d952443c656255d1654910f155d95759532443c396551d0655110f0d595745d954443c356551d1655110f0d595415d954443bc1804d9254c910ef04c18649532443bc120619354c910ed85612641532443b6158481654c910ed85498641532443b6152601654c910ed46158641532443b5185601654c910ed45613641532443b51584c1654c910ed454d8641532443b5153601654c910eb85a12741952443ae1684850654910eb85a1205d952443ae1684811654910eb85898741952443ae1626050654910eac5a14741954443ab1685050655110eac5918741954443ab1646050655110e9c5a15759604443a716855d0654910e9c5a15141952443a7168541654c910e9c59d50e0965443a7165e017655110e9c5958741954443a716561d0654910e9c5958141954443a71656050654910e9c595805d952443a71656016354910e9c5958045952443a6568549654c910e955a153595324438e96849d0654910e3a5a1205d9524438e96261d0654910e395e1625d9524438e5685c97654910e395a127459524438e5684857654910e3958987459524438b96851d0655110e2e59187419544438796855d0654910e1e59587419544438796561d0654910e1e595805d952443875785957655110e1d5e1655d9524438757655f8259510e1d5a1755d9524438756855d1654910e1d59587459544438756561d1654910e1d595815d954443875656057654910df0e5d20595324437c393481654c910df068990595324437c197481654c910df064d26415324437c193481654c910df064990595324437c192601654c910df064976415324437c1924d9054c910df06493059532443763974815654910dd8e4520559524437619549d0654910dd86552141952443761954817654910dd865520459524437619255d0654910dd8649514195244376192541654c910dd8549905953244375398541654c910dd4e4d505953244375198541654c910dd464d505953244375158641654c910dd454d90595324437319551d06551)) else (if j<3 then (0xa0c0a8302a0c09420310809094420407206404c190a0285208120609090200042408000001420200000120c080006610a041980814820520a8302a0c080000002582096080074c06101d30184000086c061021b0184000000000000030182c06080428080000000000000834090a02000001c8190131054818a474018148302001482052080000000000000000000011102000001052080000444428100000000000000000000000444428100438091102009102000430090e020000000000000000000000000000019243c818616816215c20c40628194830420606510e20c508806281c8194050831422018c07806a05220c806281e01a814c070832018c06a06405f02c20c80630190131054832c10a16816215c52a20d006301c81901310d4834818c05482e027224020417e0de07e00481540b4ca809909008205e04f03701f001604c22c72a024019a0c908a06401561248a809808205e048e05502e026624020817e0de07e004c1380f14ec06405c84f43e83742681f40971a08c745f22d51588a9453228d12887f43e21cd0e086743221850bc85b429212508083741a20ad050819408201cffc7ef3f31f5cfa87d13e71f2cf907c53e11efcf6c7b33d81e84f187773ba1dc4edc76b3b41d94ec475f3ae1d64eac7533a81d34e9474139f1cece707353991cbce587293931c8ce4071d38d1c5ce287113871c14e046f937b1bb4dd46db3691b24d8c6bd35a1ac4d5c6ab3511a64d2068734219eccf0675336198ccb4657327192cc9064532118fcc6c62d312186cc2460930017dcbe85f12f71794bb85d32e51704b6459d2ca162cb1057f2bb15ccae05672b21584abc55b2a9153ca985492a314f4a74537294147ca2c50d28213ec9f04f527913bc9cc4dd26d132c9784b925b129c930495249123c918489243120c90047d23a11ac8d045f22e11648ac453228113489444722210ec86442f21610a48103f91f80fb47c83db1ec0f547a43cf1e60f2478c3c31e00ef47743b71da0ec47503a51d10e7c7383931c80e3471437b1bc0dd46e436f1b60da46cc3631b00d746b43571aa0d4469c33f19e0ccc65432718f0c6c63030f1830c0c6002fd17d0bdc5e82f11770bac5d02e51710b7c5b82d916b0b4c5a02cd15c0a5c50426111d08643e41cb0d5060c2b812306f02ac0fc0450003f4192541654c910fd055d2059532443f4153499054c910fd054d2059532443f4152601654c910fd05497641532443f41524d9054c910fd05493059532443ec1625d9054c910f986816549952443e616549d0654910f985952640d52443e61654850654910f98595205d952443e61654816354910f985952045952443e616255d0654910f985895141952443e6162541654c910f945a15059532443e5167541654c910f945953654d02443e51654c1635) else (0x420320c0a148320c090902000009c0060420d1084061808060805080800000481820780c818280608007808020c406115702a0c0a830227001812818204a01810000000000005018200080d006101c012c018607004b006180000000000000000000001206080000000000000000000000001018080508080a0c081031806160182a0c08104a0a4382000015702a0c0a8302a0c0805080800481832060c0602028302000000040c02a0c0a4382a0c0a83025080c830250808)))
def genIndex6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x17289d2ef00be14e7800e7e01f4012d6be03c032cf01e01da78010c54bc0780f005dbc0119f011bbc07803824fbc06ed055a1fc013c8745b34ff80237877c0524f777afd8216f0077a00d70e80563488caf0125596c4e2d3461d9e0a617e03c063df01e03c0780d63e03c4f80f01a3fc0366f01e01c2982385ba97a3abd2fe01d7f80f01e0002390911aa3c06dbc53832faf80a1d4df2331e36de019c780707e03c0594d35bc6b7e801c870f46addf01b4833c50908200216000000840)
def genData7 (j : Nat) : Nat := if 9 ≤ j then 0 else (if j<4 then (if j<2 then (if j<1 then (0x15059540d9caa300b2a81af168419544435e2d0832a6886bc5a10654910d3cc2ac0b22a1a7985581635434f30ab02c4a861fe1d8459465c3eca70eb28cb7e19241952442fc32482a64885f4661054c910be8c9a0ca9a217d19341532442fa320b2e64885f4641654c910bd8cb680aa2217719541954442ee32a832a6885dc6550654910b3dca2ca832a167b9359506542cf724b2a0ca858fe416551954b1ecb4caa32a959d9459573d068ff2ec22ca32d1f65387594659f9c9b00b2a213f392601654427e720c32a8884fc66165811109f8cc20ca9a213f198419524427e33082a64884fc65b80551109f8c870eb2a213f190e11654427e321c1aca884fc64382595109ebc9b0eb2a211df9361d6544237f28c3aca907e0d0a044c910fa0a920a99221d9143451700c7a2a86baa2818ef0a4d8201110de0c9b0402221bc13060a4344378240c1ca4886f04818390910dd1a3b0402221ba341608044437428ec1008886e85058201110dc9a3b0602221b934160c0444372527426e0886e464e84dc110dc8c030999221b914760c0444372282c1808886e44c184cc910d99a3b0a02221b3341614044436628ec2808886cc5058501110cd9bc68e022219b347603140c73650fa06868866c61e84c4210cd8c02e839e219a57460873c4334ae8c10278866551e8385310cb8bab018a063935855d073c4326b0aba0278861d21d6545951c1e43acaa32a97c39548132442f872502264885f0e49804c910be0c984e812217c192dc132442f832582a64885f064a804c910be0c9440992217c19241532442f83241ba06885f064804cc910be0c9008992217c09448132442f432813a04885e4a5370cc910bc94a6e099221791940dd03442f0b2541e8320de164a839d310bb0ca84e81221751950dd03442ea32a02664885d4654044c910ae949e82b84835c992cd1700c6b65298ba200856c652815c031ad8c86e93a6215b190a06740c6b2d27c3ae98856364a839d310a3cc80ceab2a94799019d565468eb2233aacaa51b6486755951a2ec98ceab2a343d9419d565467c32440686884f86488050d109f04c240a12213d39260c044427a33002664884f4660044c9109e8c9d09b82213d193211024427a32640684884f464c80509109e84c260a1a213c592a0f4190678b2541e82a0cf164a839d3109e2c95073a2213c592a0e14c4278b2541c28884ece6147011109d94a50f82a213b294a1f034427652943e04884eca5287415109d94a50e81a213b294a1d024427652940e0a884eca5281c0d109d94a503812213a9922014350272b313a665884dc65484409109b8ca901a1a2137195203424426e32a40286884dc65480509109b8ca9003a22133995201435023e52fc06868847364a83dd7418e6c95073a6211cd92a0e7494639b2541ce88846d65e84ccb10) else (0x88857d65d6544910afac8acaba2215f59159572442bdb24bb2a488577e4d815d950adfca30eb2a415bf9460976542b7f28bb282a856f6517655110abecaaeca92213fb92601654427f722c02ca904fee4186551109fccc20ca92213f990e05655027f321c0aca904fde61655d1109fbcc2cab92213f797619544427ef2ec32a4884fde5987551109fbcb30ea92213f79461d654427ef26c32a4884fde4987595109fbc8b0caa2213f791619524427eb30bb2a8884fd66176549109facc2ca992213f598459544427eb308b2a4884fd65f84595109facbf04b2a213f594e1d654427eb29c0aca884fd64b87595109fac9706b2a213f592e05654427db25c0aca904ef65381595409bfc9b0ab12a137d92e0d565423ff30bb282a847fe5d86551108ffcbb0ca92611ff97619524423ff2cc3aa88847fe5987549108ffca30eb2a211ff9261d654c23ff24c3aca8847fe4587595408ffc8b0eb2a411ff9061d655063ff20c26e2b2c7f66176551108fecc2eca92211fd97e05655023fb2fc0aca9047f653815d9508fec9f04bb2a11fd92e0d765423fb25c0aeca847f647845d9508fec8f04bb2a11fd91e01765523fb21c0aecaa7f04c1254c910fe093a0a99221fc12641532443f8240baa64887f0481654c910fe09026a99221f615748152443ec2a482a64887d85452054910fb093aa0a9221f612154152443ec240ab2a4887d4561054c910fa8a9a0a99221f515059732443ea2a0b2a64887d44c15654d10f99a02acaa221f314754154443e6282a82a8887b85890654910f68b1a0ca9a21eb16441954443ce2cea82ca8879c5950655110f38b2a0ca9a21e716541952443ce2c2a82ca8879a5895059520f3492ac0b12a1e656549952c43ccaca932a48879658d5059530f2c9aac0b1aa1e55654d953443c72c8a82caa078e5156059150f1ab2a8caa621e356551954443c6ac8a8acaa0f715c9754c910eb4aba40a9221d69525d905483ad24ea82a4887595d52754910eb2aba42a9221d652754552443ab2a6bb20a9874e5517641540e9ca3aa0aa221d1d5459573d078f328b2ae032f1e59d5059540e3cb3aa0b2a61c7967541654838f2cea82ca8871d651655c465e3abb2aeb2a21c7567545655078eacea8aca8871759d5359530e2eb3a6ab1aa1c3d985957419787aceaa2cba0f0f59d5459740e1eb3aa8b2a83c3d675516550387acea2ac9a870f59d4559150e1eb2a8db8aa9c3d6551b7055387a8eb2ac9a8f0f51d6559350df0c024a99221be120619524437c240c2a64886f4601354c910de89830ca9a21bd1306153244376700a32a8886ecd018655110db9c02acaa221b7180559534436e300ab2a4886dc5616581110db8ac20a99221b7150e11654436e2a1c1aca886dc5438259510db4c12a0b2a41b5983541654c36b2a6c02ca986ce61)) else (if j<3 then (0x7acaa32a2a078f5915650550ef8bb2eb02221df1765d502443be2ec8aa048877c5d9055d110ef8bb20ab9221df17641514443be2ec82a248877c459055d110ef88b20ab9221de92741952443bd240bb2a4887795c97654910ef293a2ca9221de5215d952443baaecbaa648876e51d0655110edaba2ecaa221db54745954443b6a82bb2a88875e55d6540910ebcaba0ca9221d79505d954443af2a0bb2a49875e5417654910ebca82caba221d795059572443aeaeabb2a48875d55d655d110ebaabacab9221d755759514443aeaaeb2a248875d55d1654910ebaa8aeca9221d755159574443aeaa2b2ae48875b5497654520eb693aaca9221d3d4755954443a7a8abb282a873b5897654910e3fcbb08b28cbc7d655d9544438facabb2a49871f5957654910e3eb2aeca8a81c7d655d9514837e720c32a8886fce017655110df8cc2cb02221bf198595024437e32ec02ca886fc6518059510df8c9b00b2a21bf192601654437e320c32a4886fc61d0655110df8c3a0ca9221bf1865d6044437e30c82a64886fc6190354910df8c0a0caa221bf181419524437e300c22ca886fc6018259510df8c02eca9221bf180595324437e300b1aa4886fc6011654910df4c1300b2a41be920619524437cb0c92a64886f949d8654910df290b0ca9221bd79361d654437ab0c9aa64886eee418459540ddcc2300b2a81bb7916116550776a8ec32a8886ed5058655110dbdc830ab22a1b7980559524436eb0eab2a8886dd61d5654910dbac0aacaa221b7581559524436eab0b2a64886dd55f8259510db6a9702b2a41b3d45619415435f2d0832a8886be5a10654930d7cb420ca9221af5685d9524435ead08b2a4886bb5a12654520d3eb42aca0aa19fb9061d655033f30e832a88867e61d0654910cfcc02eca92219f79161d655073eb0e8b2a88867d61d1654910cfac0aecaa2219f5815d9524433eaf0bb2a88867d5e17654910cf693b0ca92219df9361d6544337f28c3aca9066f51d8655110cbec3aacaa22197d87559524431fad0bb2a4885fce5d6581110bf9cbaca812217f39359502442fe722b2a04885fce418459510bf8cbacb022217f19759502442fe32ca9a04885fc6456540910bf8c82caba2217f19059572442fe320b2a64885fc6416545110bf8c82ca892217f19058d52442fd324832a4885f96497654910bf2c92ca992217e59245952442faf2eb2a64885f5e4d8759510bebc9aca992217d59759532442fab26b2a64885ed6517655110bdaca22caa22177b9061156542ef32a832a8885de6550654930bbccaa0ca92217779755952442eef22ab2a4885dd6557654910bbacaa2ca922176d9549951482e7b28ab282a859f6595258550afdc8308bb2a15f99759502442bf320b2ae88857e641655c910afacbacaba2215f59759572442beb2eb2a2) else (0x55db557d551454ab543753b8534f52e6525c520951ab514250d9507b50074fa94f4b4ee24e6e4e054da74d494ceb4c8d4c244bbb4b5d4b0a4ac24a7a4a1c49be495548f74883481a47a6473246ea468c464f45fc45a9456144f8449a443143d34375430142ae424541f2417e411540c240593fe53f923f343ed63e833e043da63d533cdf3c8c3c2e3bdb3b7d3b2a3ae23a9a3a5239ff39ac3959392738d43881382e37db3788372a36cc3663360535b2356a352234cf347c344a3439341d339332fe327f320031b8315a30d030672ff32f952f2c2ece2e702e122da92d142c692bb32b552af72a4129e3297a291c28be2860280d27a4273b26d2266926002576252e24c5245c23fe239523162297220221a42104208520111f9d1f081eb51e571dee1d6f1d111c711bbb1b681aff1a6a1a0c19b9196618fd1889182017b7176f170616b316291594153614d8147a141c13be136012f7128e122511d21174110b10600fe10f780f0f0ea60e3d0dbe0d290c9f0c0a0b750b0c0a980a2f09c6095208de085407e00777070e06a506050586051d04b4044b03e20384031b02b20233019e011f00a00000ff0c92ca81221fe12741952443fc24c82a64887f84990354910ff090a0ca9221fe1205d952443fc240b2a64887f84816354910ff09022ca9221fd19059532443fa30c82a64887f4601654c910fe8bb20a99221fd13654d02443fa26c82a64887f44c1654c910fe8982c6a9221fc53649532443f6680bb2a8887ec6516581110fd8a3a0caa221fb14141954443ee320ab2a8887dc6415654910fb8c3aa0b2a21f715760165443ee2aeb2c08887dc55d6540910fb8aba0ca9221f715654d02443ee2ac81aa4887dc5456540910fb8a8a0ca9221f715061165443ee2a0c12ca887dc5417655110fb8a82eca9221f715059574443ee2a0b2ae4887dc541654c910fb8a82ca8a221f715059512443ee2a0b1aa4887dc5411655110fb8a822ca9221f698254165483ed2a4832a2907da4815654910fb2a92ca99221f652755952443eca42ab2a4887d65413654930faaabaca99221f555359532443e7308a82caa07ce5518059540f9ca2a0ca0aa1f354755954443e6a8a8b282a87cd5055655110f78b02c6a9221ee962419524c3dd2c4832a4887ba5890654520f72b12eca9221ee56245952443dcac2932a2907b658d0654930f5cb220caa221eb96441951503cf328b2a0ca879e6496541950f3cb2a0caa221e7965419524c3cf2ca832a48879e5950654540f3cb2a0ca8a41e796541941543ceacabb2a88879d5957654910f3ab2ac6a9221e756545954443ceaca8b2a48879d5951654540f3ab2a2ca8a41e756155941543cdaca932a49879b5952654910f36b2a4ca8a41e6d2654961543cbaca9b2a49878f6416551954f1ec3acaa32a9e3d6551954443c))) else (if j<6 then (if j<5 then (0x842c03e0700c21602703603281281842c0408780b013a1f03684c07a04c02c0420700c01301b42403d05000a02c03e0700c8140260340380048160210380580980d00f40c00240901001c4308510920c40c801309c0f09d81902f05509a11a1f83684e07a07801c0980b19502403005687c0ca1101e812c0901001c4308510920c40c80120488700c01442483103d0240090240400710c21442483103200481221c0300510920c40f40900240810e0184280490620640080240400710c21442483103200482b12a0500840e21842683503241502182f05a0a91422644087e83d04582a82d2540991202003d05e09c11c1b81f00341541792a04c0800f41782704703e04582b82d2540a11202083304f06e07c00b85206c8bc1281d23505e0ad0fc1b42703d03c00e83c583a9838283718355832382fc82e082cf829d8281824f821d820c81e581b38197817b8154812280fb80d480a280658033800c7ff07fd47fad7f9c7f8b7f6f7f537f167efa7ec87ea17e857e697e377e267e157e047de87dd77db07daa7d997d727d617d507d4a7d2e7d127ceb7cc47cbe7cad7c9c7c8b7c6f7c697c4d7c317c207c0f7c097bed7bdc7bcb7b8e7b5c7b407b3a7b297b237b1d7b017ae57ac97ab87a917a757a4e7a277a1679ef79b279ac79a679a0797979527915790f78fe78d778b078aa78787851784b7845783f78397833782d78277821781b780a780477f377ed77e777e177db77ca77c477b377a27791778b776f77697763775d775777517740773a7734772e77287717771176ea76d976c876b776a676957663763c760a75cd759b7574754d751b74de74b774907474746374527436742573fe73d773bb739473787367734b732f731e730272e672ca72b9729d7281727b7254722d7211720071e471c871ac7190717f716e71687162713b7135710e70f270d670d070bf708d707c706b705a7028701770066ff56fe46fd36fc26fb16fa06f8f6f7e6f6d6f5c6f4b6f3a6f296f0d6ee66eb46e8d6e5b6e3f6e2e6e1d6e0c6de56dd46dc36da76d966d7a6d5e6d426d316d206d046cdd6cb66c9a6c7e6c6d6c516c4b6c3a6c346c2e6c126bf66bf06bdf6bd96bbd6bac6b9b6b8a6b636b526b366b256b146b036af26aec6adb6ad56ac46ab36aa26a916a8b6a7a6a5e6a4d6a3c6a366a306a2a6a246a0869ec69db69ca69a36992698169656949692d691c690b68ef68d368c268a6689568796868685768466840683a6834682e68286822681c6816681067ff67ee67e867e267d167cb67af6793678d677c676b67656749674367326721671b66ff6680660c65a36519649a63fa639c632862a9624b61e2618f611b609160285fbf5f6c5f195e9a5e1b5dc85d5f5cf65c985c3a5be75b9f5b2b5ae35aa65a3d59d459765918588e583b57e8577f56f556a25644) else (0x980d00c80210380640a01301a01c00204a81041c0310500940c80c804805d4a80f61a02c048e0ac4a81402103886109a0d40c902c03d0700b41402503203400482402e8394680b012c1981b00241201781d23405809e0dc0f80120900bc0e91a02c04f06e07c00905405c0981001f4390620b411c1b81f00301201701ec3405809181201741ca3405809e0cc0f80120900ba0e51a02c04f06607c0090604b81512804841081902201a03005c4a89412420840c81120e40d01201802a83084206e0a40d002ce09ae142460ca81402403005506a06583c0520780d0121220400700ca0d40d40d00340800a01221f03084c06204807409c0d9170260480600b21242283503503400e22c0480600a21241842103b04a0480164580909101802884906206a048014458090910180288490620620480140c8130220380680a01201802a83084207608d04a0600700c01381b018e0380600a21241881a8120041950240300510920c40d40900241c82622ce540900c01541a81c81a00581001402443e0610980c409009c0d11601f0380600b213a1e83684a07a06801c0e81381a22c04e0900f01802c84e87a0da1281e81a00802503003806009c0d80c70558920a81302003d05e09c10482a82d2540991202003d05e09c11c1b81f00340800a01221f03084406204804a0600700c013819018e0380600a21241881e811cca81201c0300510920c40f40920aa1211502604007c0c81702604140a31241702203c0720bc13820902c03e0700b81402603403800482402f03b0680b012302402d2540780b012c1981b00241201792a03f0680b012382a02e04c0800f61d03205c08e0dc0f80180aa0b4950264480800f41782704706e07c00d0680c01708710c21702203201802a04821c43085c0880c80680c01708710c21702603201802a04821c4308540980c80600a81208710c21702603201802a04821c43085c0980c80240400710c2144248310320048120200388610a21241881900240910e0180288490620720480120380600a81301a01b811c0700c01442483103d02400832a0480700c01442483103d02484205e078ce81a030058ca80f81902e04c08c0d80cf04c058ca81201802b43e06d0980f40960488700c01442483103d0240090244380600a21241881e8120048120200388610a21241881900241562482a04c0800f41782704131061702a04305e0b41502804c0800f2c1541692a04c8901001e82f04e08e0dc0f801a0f815c1692a0508901041982783703e00602a82d2540991202003d05e09c11c1b81f00341f02b82d2540a11202003d06609e0dc0f801a2540820e01882804a06406800902c0420700c01301b42403d05000a02c03e0700c8140260340380048160210380580980d00f40c00240c21602043c06009c0da1201e82281281)) else (if j<7 then (0x20c10e4184220360040ac0440500909141821081d8260050290440500900e41882a4210324660bb06a0ac148a842041901b0028560a80440500909141921081b00285a0b115c0588320318270c11682c45721820c80c81682c45710690428350560a50710600720870640990510610800e410e2d0588ae52b018c10c2b05402202804a0608420740091940d41902f23081901a8220650350560a51291040c80d4112330650322188184220350440ca06409903c0600900e80101306523b06a0ac1482880d00e80143281a82b05243a030031c6524106a0c81782e80d00e80123281a83205e45a030031c650c106a0c817aae83041a01d0028660ca1760d41582982100e80123281940c10ea1201d001c250c106a0c817a2e80c40e8012130250bb06a0ac14a2880c40e80141281908780c81081d001c250340600b91422440880c80940d01802e85109202403201c8320144194240350238260440680a01201802a83103b04a04b05208a0d01402503242103201e0350560a407106806382904407a0d01402403a0648420650320528690610690840c70644bc14a1a41841a4210320608b41622b84a906806384e06a0c817c1620c00d41101381a82b05241801a821c2703220ca1001a8218250350640be0340318250350560a603403182604b0940ca03104806384a06a0c817a1610c40c70680c01708520840c810e1041882f05c204a0680c01720440680870940d01802e80900e010e13814c2523c442034031c270322344320328480638350640bd0c106406c0071822d0588ae43101a01e00202703c06a0a60f41020d00c809c0e41902683503083284806482904c08a0d01281921081902d0588ae83041a01d001c2702b23081901b00181a83223081901b00182702944a4788820640638cc0644688620690880c7897097036031301838130184704d70a12306540a01201941a81a81a0060320440700d0140240328308420660940d00341842403a06c0c01741b03205c0981058308480740d81802e4360640b813020b01c0300540980d00c692a0480700c01502603403201e02903c8580909102003c0708d60cc0cc0242440600a10ec1901e821024a160242440600a10ec184230310250950210380640a01301a01902540840e01902804c06807000912a0420700c81402603403200840e01902804c06807000812a0420700c81402603403204a81081c0320500980d00e00120a80b19502604007a0e81902e04e06c07800d0840bc0f19d0340600b19501f03205c09c0d80f001e0f01481e13a0680901001c2350668760da1181e8160080950210380640a01301a01900420700c81402603403800403c0520784e81a0240400708d41882b43b06d08c0f40a02540840e01902804c0680640950210380640a01301a01c00244a81081c032050) else (if j<8 then (0x2818580c1c06084b240104b228160304186030b0182a13018580c1c060e0304000000000000050809140400141820420838141c8281004701c0608048982040120048a02011860610220340500909141c03242103902c00b0384600a01202003084d03503400a0640680900c50e41a81a81a0049250384600a2120184258308420760940980c8978264348490620a20d61481d822c1482203c8680a0121220390620a60c40ec1281381281c0280308488450520480440680a01201941842103304a04a04a8900e01401902884884006a0a40960700a00c21221201c82502401c0280310590910900e4128124190264144184248250238ac0520880a01281821081982a0050291500880f01402403a0608420660a80180c81582941841842103304c0090644bc14a0c20c2108198260048350560a45420e20d20871682c45729520c00e410e0bc5702003c0700c01621300e415002c178ae0400700c21702c42601c82a00583210e418c2a84806a0470782ec1a82b0520388318580648c106a0c817aae02c418c2c03246503805609484a8580720881940d41902f55c418c2a8220650350560a48318550438ca064418c2a84504304b1940e11b82b04a42542c0390450ca06409885207806303210f01902103141902d04e21cc2884406a0a40920c85882710e6144220350520491940f11d8350560a487403201e0bb06a0ac14a2880c40c81980f01a8b40560a814c0e20c61501a82306524106a0c81791680638c106a0c817a2e80c40c706a0c81802f82c418c2a0350448421820d41903005e2ba0b10630a80d4118329208360660c2121171c9281c02884806109a06a04804a8900e01401842442003902483906402883c0640880d41100700a00c41602884884807208904a0700a00c21221101a8290248250480700a00c21221101a8290250250380500600b41442442403904a04b0784ec1a82b05203a0320350448422820d41902f02d01901a8224178ae0400780e01842e05884c03905400c0680c41802f05c854c10e1281a03005d0a21240480640424820d41902f22c01a01c82241e23b06a0ac1490e00d00e41120e41910a40e01a02403904404b1940e11b82b04a42403403904504a0680c01742884901201900e01582521281942c0390440434820dc1b0330610908bc82242583806e0ac1290940ca1601c82281e03b06a0ac1490e40d00e41121281e0350560a607206206404a0680c01742884901201900d01883005e0ba1211590440340620c01711540d00e411010c20a3706c0cc1842e22f20890841041a83205e4590340390448340600ba0b20620840c81101281a83205f059031031c5b8340620c01782e181a0310600b8432031a1b8340600ba4290420640880680c01740690a4108190220110140248380600a90840e40920c813) else (0x8710900d40880320184048835030e018203201844e006284406221220c40c3024a102406090690840d80080f281840a5094842062138019212818900c107921281860a509484206213c024123ca06113855c06031822b94ac03100c5068061818a0d00c31940bc8300310270ca20d210018a8dc15825212202580c00c304b018204b018204a03142068181508082580c102550810ca9820bc572031465084089c22f03080c4270031420686083048308304330149062062106048302a10103080c250808ca00900c300830284a831030c138209c10013d060814d06086502e80618ca05e00c3001802c0c1060093c024100a12018403083040e810740804f009040bc1030084a1820bc97403142508720900c405e4182014202000418818410d17840e94204a1010860c117860e942040e012a030c1c0254061d030443884406184b04e21c422031400000942188186854429020c218420600bd018a0503041c025806183804b00c3001c01820d40c407003242060000000000000503040c06080000022f0405080a1805060202182061000000008601000000a0c080128172020d1782a1015080a2505128330657203600213855c06031822b94ac03101c83204c82a018a0e015825212204205e458309c0f014861381c83204c204e0720c8133001518018a0c1a27019418384a0602a060c1205185060913820bc8b2030c272036001938508121290840c344ca1022700a04806110640615030413a0c0813a0c0a259100a818310617040be0184003043180c3060863018712a17044181061418204f4182061418204f4182a0c08270400017c18806181031424030c1d284081d284080a06084e0840bd80094181a0c0a84042584306045c4a0c0d06068302a101a0c0a8405060244012340a1806830341815080a1806420284a4204832424030e60cae22c80c404a8810c0652c12a149082412908114b050c02830105241881868601418093c0241403041d6030909503081d6030a420380c190940c22968524206332425030c21e030821e030a17020bc830402840400025a840825a84080a06080139800521014300a0c0510218a061c8405102180a420286014180e03040c060808601c060a840486020218060e40c088c03810100000086180c284f80c2c060e030625914c061e030701830820e050720a0485)))))
def genIndex7 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (0xf1605e00383b330af000604ad847800a00d02d844a6eb1f001e00103ff8005190426b039f800f000a18fc497800f000739fc007800f001d1d7c000ecaf0008b6081a50cfc865138e672780090ac0950d43e047e1794c372460cdb30d3c2398727800f03be003c0042a7f001e000568f800f001e001f45f80080b0eb1bc007800f001e003a208089949be003c006aaef001e003c001895f001e003c007800f001e003c00780078e1e003c002040f001e002635251d7554b41fd64f800f000897bc00445411b9e0000186cd3f000a457c0062eaaa37e001f367800f001e3e243c7800350be003c0020a8d561e003c007800b4b32afbb6ac20f05ffe002016f800b106036fc007800f00023bfc00404cf0018aebc007800b875e003c004a0af00069c17267800f001c25bc00780064dfe003c007800f001e000083f05c921fe00280c88fbea3070bb80ac8b8f000238fc002085c103e000f0712fe3014612af52780018ffa9fec6d288c94af2123129f2cef00082a4103f916f000a46bc007046c045e001803f800f001e003c006aa290d462359087800f001e0030537800b58bb2bc0697eecf087e003c007800f001e000946f71df000c2ec01898df04cacaa6606f8003dd3e00268f780021afe003c000033a1efe003c006c9cc5a6a177c007800f001e002e3d0010f001e003c007800f001e003c007800214a695bc007800f0010aecd3678001057e001080f800f00102b7d047800d9d3e001d7dbc64f000e423c004c66f001e000e38f80025dfe003c00104b085be00061b102ca18fa30705386ce54f7518d56b8aacc1ece27798e806718b0e069882f800c0a86a6e228b100815e82aed68107c71cde0e6f48f2a8f001e003c00143df001e003c001a71207beadc91b1020f0004c5c00c48ea22120acbc0052d2d115e000d624ef9a407e003c005423617fe0019739710e071e003c00780058b7e002c58c864692cea2f555e0d0f0018284c22b81ef0000a459397800f57f8b8f619e00d8df98b23d2e8282b5e163cbd5b7800f001e00358978005d55f219e26c506861de00298620e53225e002c7e7800819490aa639d861f0015a1581a803a1985f10ab505cd5159f20b8f2cd066e1da63828215c9d10056bd68346ab998aca0ec81fa103156aba2364040d3f000ac05a409258f00001eb28cd04980deea92843b28f788c8433c436465f0d651bce8584b4e583b0f282f2af8c1844b35d3a282931d8fb8c0048c0050710954033a008010824280481960f00101003600600080c18a060800a065c10702002110e0c0063a0c4001a24000005c0860e0c18a3624005062c10110186091030202020410000046840204394041c4900004087010020d10004a402000050a0000c5a183820e14683088c1830800180020c2001c240820a001001c001131c1410e) else (0x307eb2ebf000d189c0654daf0016b8bc0012a3f0e1209f75a780041d1a3304560c4c99aea0f803bcee7209fe0014587025f0010a43c007800f001e003c007800f001e003c0030e7b2321a2a44c1c95f1bbec73e074c6085948ac5888f800b155f348c6208c5e1fd483bc00780054dd528bc007293d2092b1fc006255755b22dfc00425bf00020bee4df800a227a9cc5837ebaf0019ad9730c0f45051a09b45f7800813c145c463780004ea6155f3ae899c05589e60873a84f0ae818bc007800f001e000d6ff800f001e003c007800e5ad61b656da294f001e003c004286c01250ef976aa6b9935ea3805d185af00000f095c1292a0fb51a480bf400d02de002544e8bd562063a7c007800f9a3cb97c0012e0a239208c33830aef00020c982cf800f000e9dfc0022ecf000543100ff80021a2eb3304e4a9630a1e003c006014d0fc725fc002914d1ff447bc0030444607a17fc007800c0230327574f80029d00830c28f800f0015365a7530d474b8527b88b8aa0f001e003222290b18e9c073c006f0bf0e3c0d9070a8b381870c6e40598fa61471091044543118d1ec53e713c6ca87de002c6cf800c62cb3b18777ae8300831f60592a7a31d64be7c00780048ce622d41be091a4d051b7c001897f001e000839780040d9ca33c001cb84a13027f486c85269302c4616f38cec141e003c007c5ee90fe003e7c491bc0dc4af2078a8825cbac1ed56e74f75215e003c0014d445f5cacc4812a97b027e002d50f800f001e003c000eb04049e9abc007800f001e0006445ad9e109e003400f80019ac6b91f437800000b0c6ba55784d44c7e003c007800d036423f55a40b94010013a45ad3075d440b53c00780051bde003c00187491e711e487cbc89f0c1e002630f800f001e003c0078003a35e00286c045fc57be003d65d841f0019c7b4831cd8f0016337c007800d5f83bdd4484080f001e003c00780069b9e00105230c0f00101e7c004cb71a393155141f800f001c28b6457800f001e00016ef800f001e000524f800f001624f20d3aeeed5f6b0948ef800f001c3d7d3b780062311af2c07f8005168a16fc0056e2f0a7e0004882ac338f92389432ac9ff000bc5825278002a2be001987f800d1e1e003c0068d5f001c087c00080ed0eb6359c6582dae608c00de680800d818dc4b44d9aa))
def genData8 (j : Nat) : Nat := if 22 ≤ j then 0 else (if j<11 then (if j<5 then (if j<2 then (if j<1 then (0xd821d4419ed821cf109ed821cd519ed821cd109ed821c5659ed821c3419ed821c0419ed821c0319df874c4319df825cf419df825cc409de83dd7419de839d3109de839d2519de839d1109de839cb419de839cb409de839cb109de839ca419de839ca409de839ca109de839c9419de839c9409de839c9109de839c8419de839c8409de839c8109de831da519de831d9519de831d7419de831d6419de831d5419de831d4419de831cb419de831cb409de831cb109de831ca419de831c9419de831c9409de831c9309de831c9109de831c8419de831c5659de831c3419de831c0419dd87cd3309dd83dd7419dd839d3109dd839d2519dd839d1109dd839cb419dd839cb409dd839cb109dd839ca419dd839ca409dd839ca109dd839c9419dd839c9409dd839c9109dd839c8419dd839c8409dd839c8109dd835c8309dd831da519dd831d9519dd831d7419dd831d6419dd831d5419dd831d4419dd831cb419dd831cb409dd831cb109dd831ca419dd831c9419dd831c9409dd831c9109dd831c8419dd831c5659dd831c3419dd831c0419dd829cf419dd829cc409dc874d1309bf87504419be84dd7109be84dd4319be84dcf109be84dcb109be849c6509be849c6309be849c6209be849c4109be841da519be841d9519be841d6319be841d5319be841d4419be841d4319be841d0319be841cf109be841cd519be841cd109be841cb109be841ca319be841c9109be841c5659be841c0319bd87d1a549bd87d0f409bd87d0b409bd879d0319bd84dd7109bd84dd4319bd84dcf109bd84dcb109bd849c6509bd849c6309bd849c6209bd849c4109bd841da519bd841d9519bd841d6319bd841d5319bd841d4319bd841cf109bd841cd519bd841cd109bd841cb109bd841ca319bd841c9109bd841c5659bd841c0319bc87519549bc87515419bc8750d409bc875094097f875505497f875445197e85dd03197e851d43197e851d12097e851d03197e851cf1097e851cd1097e851cb4197e851cb4097e851cb1097e851ca4197e851ca3197e851c94197e851c94097e851c91097e851c84197e851c34197e851c04197e851c03197d879d43197d85dd03197d851d12097d851d03197d851cf1097d851cd1097d851cb4197d851cb4097d851cb1097d851ca4197d851ca3197d851c94197d851c94097d851c91097d851c84197d851c34197d851c04197d851c03197c875595497c87559518fe86dd4318fe861d7418fe861d6418fe861d6318fe861d5418fe861d5318fe861d4418fe861d4318fe861cd518fd86dd4318fd861d7418fd861d6418fd861d6318fd861d5418fd861d5318fd861d4418fd861d4318fd861cd511fd878c431fc1204c910c79655c065c75655c465c3d655d065be18201110bd18301110bb284dc110b7185011109cd829cf4187f8759465) else (0x310b10bd58310910bd58304b10bd58304910bcd82cd330bcd82cd231bcd82cd130bcd829cf41bbb8050640bba84c4210bba84c4110bba80d0f40bba80d0b40bba8090541bb88050d40bb684dd710bb684dcf10bb684dcb10bb684dc110bb684ccb10bb684cc910bb684c5641bb6841cf10bb6841cd10bb6841cb10bb6841c910bb68404f10bb68404d10bb68404b10bb68404910bb681d1741bb681d0f41bb681d0d41bb587d0641bb584dd710bb584dcf10bb584dcb10bb584dc110bb584ccb10bb584cc910bb5841cf10bb5841cd10bb5841cb10bb5841c910bb58404f10bb58404d10bb58404b10bb58404910b798501110b7685c5a51b76851cf10b76851cd10b76851cb10b76851c910b768510b10b768510910b768504f10b768504d10b768504b10b768504910b7587d4651b75851cf10b75851cd10b75851cb10b75851c910b758510b10b758510910b758504f10b758504d10b758504b10b758504910b3e85d1a54b3d87d52549fb87500409fb874c0309fb87440109fa87811109fa80dd6419fa80dd4319fa80dd2319fa80dd0319fa809c6549fa809c4419fa801da549fa801da519fa801d9549fa801d9519fa801d7419fa801d6419fa801d6319fa801d5419fa801d5319fa801d4419fa801d4319fa801d1659fa801d0319fa801cd519fa801cb419fa801ca419fa801ca319fa801c9419fa801c8419fa801c5659fa801c0319f980dd6419f980dd4319f980dd2319f980dd0319f9809c6549f9801da549f9801da519f9801d9549f9801d9519f9801d7419f9801d6419f9801d6319f9801d5419f9801d5319f9801d4419f9801d4319f9801d1659f9801d0319f9801cd519f9801cb419f9801ca419f9801ca319f9801c9419f9801c8419f9801c5659f887411209f88740d109f887409109f787504419f687d0f109f687d0d109f687851109f68784d109f687849109f68710b109f687109109f681dcd409f6819d3309f6819d1309f6811da549f6811d9549f6811d4419f6811d4319f6811d1659f6811d1209f6811cb409f6811c9409f587d0f109f587d0d109f587c5a519f587c53109f587c50319f587c4f109f587c4b109f58710b109f587109109f587053109f58704f109f58704b109f581dcd409f5819d3309f5819d1319f5819d1309f5811da549f5811d9549f5811d1659f5811d1209f5811cb409f5811c9409f487459519f487455419f487455319f487451109f48744d109f487449109ee82dd3309ee829cf419ee829cf409ee821da519ee821d9519ee821d7419ee821d6419ee821d6319ee821d5419ee821d4419ee821cf109ee821cd519ee821cd109ee821c5659ee821c3419ee821c0419ee821c0319ed82dd3309ed829cf419ed829cf409ed821da519ed821d9519ed821d7419ed821d6419ed821d6319ed821d5419e)) else (if j<3 then (0xd310dad72d0440dad7250440d9f47cd330d9f455cf41d9f37d0f40d9e839d310d9d839d310d9d73d0440d9d7350440d9d455cf41d7a759c031d7a755c031d79759c031d79755c031d79545c054d79405d440d79305d430d7757c5641d7757c5631d76315d431d7575c5031d757545031d6d515c851d5d515cc51d5d315d431d3f57d1741d3e759d031d3e755d031d3d75d0440d3d759d031d3d755d031d3d7550440c7f8759465c7e769d431c7e765d431c7d765d431c7d655d065c7d655c465c7d545d854c7d515d851c7c6755954c7c6755951bf38540d10bf38540910bf38340910bf38240d10bf380d0d10bf380d0910bf38095110bf3805d510bf3805d110bf3805cd10bf3805c910bf38055110bf38050d10bf38050910bf287c1510bf287c0d10bf287c0910bf28781110bf28741510bf28740d10bf28740910bf28701110bf284dc110bf284c1510bf284c0d10bf284c0910bf28401110bf281c1510bf281c0d10bf281c0910bf28101110bf280cc910bf280c5310bf280c5110bf280c4f10bf280c4b10bf28090d10bf28090910bf2808c910bf28084d10bf28084910bf2804c910bf2801cd10bf2801c910bf28010d10bf28010b10bf28010910bf28005310bf28004f10bf28004d10bf28004b10bf28004910bf185dc110bf18581110bf183dc110bf183c1510bf183c0910bf18381110bf18301110bf182dc110bf182c1510bf182c0d10bf18281110bf18201110bf181c1530bf181c1520bf181c1120bf180dd710bf180dd310bf180dcf10bf180dcb10bf180cc910bf180c5031bf1809d110bf1809cd10bf1809c910bf18094d10bf18094910bf18090d10bf18090910bf18090441bf1808c910bf18080d10bf18080910bf18059510bf18054d10bf18054910bf1804c910bf1801d310bf1801cf10bf1801cb10bf18010d10bf18010b10bf18010910bf08781110bf08740d10bf08740910bf08440d10bf08440910bf080d0d10bf080d0910bf08050d10bf08050910bf08045110bf0801d110be98201110be68290f10be68290d10be6821cf10be6821cd10be68204f10be68204d10be58290f10be58290d10be5821cf10be5821cd10be58204f10be58204d10bda80cd330bd98301110bd7814d231bd683d0641bd683d0541bd683c5631bd6839d310bd6839d110bd6839cb10bd6839c910bd68394b10bd68394910bd68390b10bd68390910bd68385310bd68385110bd68384b10bd68384910bd68380b10bd68380910bd6831cb10bd6831c910bd68310b10bd68310910bd68304b10bd68304910bd587cc631bd5839d310bd5839d110bd5839cb10bd5839c910bd58394b10bd58394910bd58390b10bd58390910bd5838c910bd58385310bd58385110bd58384b10bd58384910bd58380b10bd58380910bd5831cb10bd5831c910bd58) else (if j<4 then (0x50b7f8055954b7d8595954b7d8591954b7d8559350b7d8559150b7d8558d50b7d85589509ff87597409ff87595409ff87595209ff845d9509ff835d9509ff825d9509ff815d9549ff815d9509ff805d9549fd87597419fd87597409fd87595419fd87595409fd87595309fd87595209fd87595109fd87593519fd87593509fd87551109fd87549109fd87519549fd86dc5549fd86dc1549fd84dc5659fd84dc1659fd82dc5659fd82dc1659fd80dd1659fd80dc565fe22740910fe12094910fe12090910fe1208c910fe12054910fe12050910fe1204c910fe02740910fd370cc910fd3704c910fd310cca10fd305cc910fd3054c910fd280cc910fd2804c910fd23740d10fd230cc910fd2304c910fd220cc910fd2204c910fd204cc910fd2044c910fd180cc910fd1804c910fd130cc910fd13094d10fd13090d10fd13054d10fd13050d10fd1304c910fd120cc910fd105cc910fd1054c910fd03740d10fd004cc910fd0044c910fc7328c910fc5204c910fb34701110fb3419c241fb3415c241fb34101110fb340d0d10fb340d0910fb34095110fb34055110fb34050d10fb34050910fb284dc110fb284c4210fb24781110fb184dc110fb184c4210fb14701110fb14101110fb04781110fa94241120fa74290b10fa74290910f974390f10f974390d10f9684cc910f9683d0641f96839d310f9674ccb10f9584cc910f9583d0641f95839d310f9574ccb10f954345031f725741510f715059510f715055110f715054d10f715054910f695241520f595341530f555345531f395441540e796541950e756545951e3d6551954df3415c241df3405c640df31744010df3155c241df3145c031df2819c241df2819c031df2815c241df2815c031df2315c031df187c4210df1315c031df1305c430df1155c241df1145c031dea729c031dea725c031de9725c031de9405c840de7729cb10de7729c910de727c4b10de62784910ddb345c031dd987cc230dd9345c031dd7739cf10dd7739cd10dd737c4f10dd7378c431dd671cc810dd6714c810dd63784d10dcf274c810dce839c840dce839c830dce835c840dce835c830dce829cf41dcd839c840dcd835c840dcd829cf41dcd274c810dbb419c241dba749c031dba745c031dba4781110db987d0240db9749c031db9745c031db7875d310db7755d310db7749d310db7749d110db747c5310db747c5031db74790441db74745310db74745031db717d0640db717d0440db71750440db7155d310db6849c650db6849c630db6849c620db6849c410db6819d310db6819d031db64785110db587d0641db5849c650db5849c630db5849c620db5849c410db5755d310db574dcb10db574c4b10db5749cf10db57484f10db5745cb10db57444b10db5741cf10db57404f10db54785310db5155d310db4815) else (0xfbd4654540fbd4650550f7d8455954f7d8455950f7d8255950f7d8055954f7d5655110f7d5654930f7d5654910f7d5654540f7d5654520f7d5650550f7d5458550f7d5258550efd6258550dff815d954dff805d954dfd8759740dfd8759540dfd8759520dfd845d950dfd835d950dfd825d950dfd815d954dfd815d950dfd805d954dfd7655110dfd7654930dfd7654910dfd7654540dfd7654520dfd7650550dfd745c165dfd725c165dfd655d110dfd655c910bff8159540bff8159520bff805d165bfd8655110bfd8654930bfd8654910bfd8654540bfd8654520bfd8650550ff18059510ff17641510ff17581110ff17540910ff16581110ff16540d10ff16540910ff15340910ff11641510ff11540910ff10655110ff10654d10ff10654910ff1055d110ff1055c910ff1054c910ff10545110ff10544910ff10354910fe92641520fe92054910fe52754910fe52654b10fe52654910fe5254c910fe52154910fd93641530fd5754c910fd565cc910fd5654c910fd53654d10fd5354c910fb94641540fb54755110fb54655310fb54655110fb54645541fb54155110f795059540f795059530f795059520f795059510f795055110f795054930f795054910f755759510f755754910f755655310f755655110f755654d10f755654b10f755654910f755159541f755159510f755154910f6d5254520f5d5359530f5d3558d50f3e6551954f3d65d1954f3d5459741f3d5459740f3d5459541f3d5459540f3d4559350f3d4559150f3d4550550ef96059150ef96058d50ef96058950ebd6551954e7d8459465e7d6591954e7d6559351e7d6559350e7d6559151e7d6559150e7d6558d50e7d6558950e7d6558550e7d6551954df97641540df97641530df97641520df97641510df97540910df9055d110df9055c910df5765d510df57645541df57645510df5755d110df5755c910df57545110df57544910df5155d110df5155c910ded2754910ddd764d530ddd655cf41dbd7651741dbd7651740dbd7651541dbd7651540dbd4759351dbd4759350dbd4755110dbd46dc554dbd46dc154d7d7655350d7d5759741d7d5759740d7d5759541d7d5759540d7d5759530d7d5759520d7d5759510d7d5754910d7d56dc554d7d56dc154d7d565d351d7d565d350cfd6759351cfd6759350cfd6759150cfd6758d50cfd6755a54bf98059540bf98059530bf98059520bf98059510bf98054910bf78759510bf78459510bf78359510bf78259510bf78159510bf58759510bf58755110bf58754910bf58655310bf58655110bf58654d10bf58654b10bf58654910bf5854c910bf58159541bf58159510bf58155110bf58154910bdd8359530bbd8495954bbd8491954bbd8459741bbd8459740bbd8459541bbd8459540b7f8455950b7f8355950b7f82559)))) else (if j<8 then (if j<6 then (0x2522528f3146c4a3025147288914374a146506e281c93ffc9f764f7c279493b309d2e4e5d2711937cc9b864d8926a01344099ac4c8326271303c97c84baf25ba92cc495ee4a9a251e9282093a649a324b9924f891f448ca24481216c906a480023e311e6c8ed6473b238091b308d10465d2311917e08b86458e22af114b889e844b0223d910c8880443c821d110ddc866642fe216490a1484a0422020f3106c482d0413320841037481504073201f100387fbc3fa91fba0fd247e3c3ed51f500f9847c4e3df71ee10f6207ab03d0f1e748f2d079083c5e1e1e8ef8077603b801daa8eca876123ae81d638eaac751e3a6e1d268e75c736239771ca60e4ac721438da1c5c8e10c700837c51bc80dd086df236ba1b450d97c6c7235fa1adb0d5f06a7034f91a648d25068e6345219eb8ce3866a8331a196b0ca3464d83241190b0c7ac638a319018a88c49861f630d5184b0c10c5ffe2fb617c30bd6c5dca2ea617360b8c85c182de616e00b6545ad42d44167b0b2c858c82c3916020af3c57482b7915a48ac7855b42a96152b8a81053b229ae14c40a538522828d014500a1d450a82833140909fd84faa27a013b089cc44d7626901332898fc4c2825c612cd8955c4a1c24ca124589180484c23e711de08e5846e02345118588b44454c2280112d088a843f421d410d98864842e2214610860835c416c208b10288805c3fce1fc60faa87ca83dfe1ecf0f4d0791c3bde1da60ebb074dc39f01cc80e4e871c8388e1c0d0de986e7836d21b3e0d8706b7835661a920d388695434681a090ce78667c32fc19530c8c863b8319a18570c16060042f52176f0b9f85c502dbe16af0b3a858c42bee15c20ac6855742a5a14fd0a6e052ec293414790a298506427be13aa09bd04d64265c12bd094b849d82482121608fa84700232011560889043602146106e081f040381fc60fc207d303e141ea00f16077303ad81d2a0e6a06fa037381b460d7d06a40347419e40cc7064b831d818820c0c05eb82e8816e40b3d058902b9c15780a8c052b828b0140209d104d0825d8128c09250473023001116085b041801fc40f8207a003bf81d3c0e2006e5036201a640cdc06480307017500b2a056f02a48148c0a0404e1025d812540898041c01fd80f680772039d01c080d80067e0305015e009b8046801fa00e000604028400d10049000e80000ff98059540ff98059520ff96540910ff90655110ff90654930ff90654910ff90654540ff90654520ff90650550ff58759510ff58459510ff58259510ff57655110ff57654910ff5655d110ff5655c910ff5654c910ff56545110ff56544910ff56354910ff51655110ff51654910ff51654540ff51654520ff51650550fed2654930fed2654910fed2654520fdd3654930fbd8551954fbd8459740fbd8459540fbd4655110) else (if j<7 then (0x304d181fec0c56045b0159804cbfdd5fd6afdf57e9abf1d5f76afaf57cfcbe4e5f11af7cd7b86bd935eb1af4cd7a06bcd85e51af1b9787cbc135def2eeb976fcbb4e5d8f2eba57568ba845d2a2e89173b6b98d5cac2e43d7182b8785c1a2dffd6f94b7955ba8adc356d7eb6805b20ad7cd6b72b5755a9b2d3c9697ab4925a312d0c96804b3cd59ceacdb56684b31259712cadd650eb252590eac78d6366b16f58982c3c56164b06e581a2bfe95f80af8b57a8abc5d5dd8aeb7573eab90d5c1cadde56d22b5bd5a6aacfb5660ab21d5890ac0955e2aae195684ab035564aaa5154b4aa2054e92a5fd526ca90654572a145504ca7f153d929df54e7ca709536a29a554ccaa62652e7295d94a50a4e9524da91854844a3cf51be28cb945d4a29c51272888d43e6a1b950bd285014220a0db50582820140789fee4fdca7dc13e4e9ed44f4d279a93c749e054eeaa76813ae09d404e76a72cd38de9c354df8a6e5136be9b164d61a6999344499cf4cb9264cd31fc98b54c312603d2f96977d4b9525b0d2ce096224adb255292a0294c24a46a51612864940749ee24ed92720936f499d24bd92582925f490b2475d234e918648a12444921c490b24843a413520308fd947d223dbd1e748f19477723ae51d088e4f4714a380d1bb08db246b7234e51a088cca464aa318118568c0a45eaa2e4516c28b404576a2ae115068a4e450ca27b9139a897a4493a23c9117a88884429a20650fc887af43bfa1d3d0e4886ef4350a199d0c6485fd42e6a15e90a6c84f24257211a9082e83c441c520d4105fa82aa413d20929042a81e040d5a05c5025080d54052a01d500307fe83fdc1fe20fece7f3c3f7c1fb0cfd447e813f301f8e8fbe27dc63ecd9f5c0fa9e7d1f3e779f2fcf93c7c7d3e241f024f7947b9a3dbc9ed10f61e7ae43d5c9ea10f49e7a1a3cf01e670f2a679143c631e258f07277f03bd61dd78ee2076c23b379d8e8ec1475da3ad29d598ea4e74de3a571d158e81a73c939c29cd18e61872d739511c9b4e470720d38ec1c6c8e30e714838899c38ce1667088382c1c0a0dffa6fbe37c99bd78de666f0837699bab4dcfa6e1136e19b5d4da6c6cfc36571b1d0d8426bdd35d19ad40d62c6adc354e9a98cd45269ef34da9a5c4d24668f834579a1acd05867e833d219d80ce4266fb335e199f4cc8665ff32d8995a0ca3e64ea325a99214c882640731e198e24c6a86324317798aacc4ec624131061875cc34e617730a1183bcc124604e300517f18bef05f392f7817aecbd0c5e512f0697774bb505d692e9a173d4b9805c772e1c16fe4b76a5b852da596c58b5ae5a8e2d251682cb38e59a12cb8964f0b20e58d22c4996178b04857f92bd315d60ae3256d52b52959acac6255ed2ad215544aa0654c42a4015154a84053f029e014e2ca698531c297114aa0a4d) else (0x490f83206c11038010078120410e42306c11024020470180490cc2106c1100481e470160410cc2106c1100481a058104330841b0440101202e06816048104210641121202e0681604810304c0b12a090180560f8320881e0380181202e4a81a05812040e1202e0711a058120460c81e00504a0c01c4681804e0c81e00482648818059144390840900a824488184581443e0c4220640e00601e0481043e0c4220640e00481e0481043908408c078120410e42102302e09922060164510e42102482c09122061160510f831088190380180801243e0c4220640e00401e0481043908408c0811c061140490c41900401e4701645010431064010068164501043106400e1723e8ea2e8a90e4310b0240701161223e8ba1e8410e4310b0240701161202e0681604810c3b0cc2d0941d04603a0b82ac290841904382e07810c290841904382e07810c290841904383e0bb0a42106410c0f81ec290841904302a07810c290841904382e06810c29084190438480f93a098200791c46b0ec330b82607811c1202e06816048114250741120e82e0a90841904302e0781042106410c0b81e0410841904303e0b90841904283e0790841904282a0781042106410c0b81a041084190430480f93a098200791c46e0981e0458480b81a058120430ec330ac2306c1302c01c228721904c110380d028090180520c81902801e26096250681805c1505012008019626096250681805c1505012008019626096250681805c150501200801964e9320c12a09020070180501203006613a4c8304a8240801c060140480c0198258841e8741c05e1504e1283c0d0300b0260801e0601604c0d01c00b13a4c8304a8240801c060140480c019826c822007c1ec5c16856150430bc2d0a8280982007a226096250681805c15050120080197ba9add2c6e88373f9b9e2dcda6e66b72edb95cdc886e33b712db85edc0e6dfbb6f6db774db9e6dbeb6d99b68adb246d8936c01b5d2dad76d5db6aa5b52eda806d323690db44eda1a6d04367c5b3aad9b96cceb662db2fcd9676cad36535b280d9336c9336451b204d8e66c67b62e1b138d8856c34b610db058d80b6bf7b5f75af96d7af6bceb5e19aef2d75d6b9e35c95ae12d6f76b7035b11ad5ad6a06b42359c9acb6d6496b053572dab18d5486a82352d9a8d0d41569e8b4e0da67ed300696334a1da490d1ff68e0345f1a27ad112686734279a0d2d03467f333eb19ef8cf33677033a499c9ccdf166e0b36099a90cd09666cb325598cacc30660032ef196f0cb4d658732b799552ca6f651ab27c59378c98764a93246191a8c89f6435320d59014c7da63d2b1dd58e80c710637031aad8ce2c6416308b17ad8b80c59062b0314ad89ecc4c6624b311998880c41061eb30e8586d8c33c6183b0b358530c25e6119b080d83a6c19e60b7))) else (if j<9 then (0x2a0781042106410c09922060164510e421024024488184581443e0c4260640e00581e0481043e0c4260640e00481e0481043908408c09922060164510e421024024488184581443e0c4260640e0058200490f83109819038010078120410e42102306e180541384a1213e4d9304b9264811e461164491183e0d82e0981e04b82047018450124310640100791c059140410c4190040801e85a150330a828099244882007a1885b0ec23028c2a09122070180541303406c0c0058240801c8621484a0c81a00486e1202e0a81e0581204100ba2c078160460d424074160050480b81a058120450941d0448480ba2c07c1c058120460d81e0058480ba2c078160481143e0d4260740e00682c0841c060124440d8240781400582c07c1c06414049110340700140b02107016049110340780c00502c07c1c05c140440d01c00482e078104390c42e0981e0448488fa2e4390c42e0981e04482e0781042106410c0fa2e0790841904302a0781042106410c0b81a041084190430480b92a068160481038480ba2c0711a058120460d81e0058480fa2e098200791c46e0981e04584a0c22c0711a06013836078014078120410f83109819038012078120410e4210230200490f83109819038010180541384a1213e4d9304b9264811e461164491183e0d82e0981e04b01a059140410c41900382e0a90a82206810c090200711a8621484a0c81a0050248701884a0c8190280101202e0681604810306e0b81e058118350901d0580141202e06816048114250741121b8480b81f07016048118360780161b8480b81e058120450f8350981d03801a0b02107018049110360901e0500160b01f07019050124440d01c00502c0841c058124440d01e0300140b01f07017050110340700120b81e0410e4310b826078112150484390c42e0981e04402e0781042106410c0f81e42106410a0b81a041084190430480b81c46816048118360780141203e4e8260801e4711b826078116128300711a06013836078012078120410f83109819038012078120410e4210230200490f831098190380101b8601504e128484f9364c12e4992047918459124460f8360b82607812e068164501043106400e172549424842a0881a04403e0ba1e841084190438240801c46a18852128320680140921c062128320640a0040821703a0b82a0200601101b8480b81e040080180440480b81a0581204308c1b04482e0681042106410c0b12a090198320881b0580e0050480b92a0681604810c2306c1140b81c468160460cc2206c160050300711a060138330881b058014099220601643908c1b044092091220611643e0c81b0440e00501e0410f83206c11038010078120410e42306c1102401e0481043908c1b044090099220601643908c1b044092091220611643e0c81b0440e00502) else (if j<10 then (0xa1213e4c12e4811e4491083e0d82a0981e04c0a00811c0601243106c0900401e470160410c41b024010068160410c41b02400e1d8500ec2c0881e0701b8360780161e8545403b0a826488200791c46961e0520ec2a091220811e0711b83607801a0b81e0410e4310a826078112150484390c42a0981e04403a0b82a42106410c0b81e0410841904302e0781042106410c0f82e42106410a0a81e041084190430480b81c46816048118360780141203e4e826488200791c46a0981e04604a0c01c4681804e0d81e00486e180541384a1213e4d9304b9264811e461164491083e0d82a0981e04b82047018450124310640100791c059140410c41900401a059140410c41900386e1202e0781a058120410220620e8360d0330bc2d0a82686216c3b08c09e070180541303406c0c0040540e8320b82c0aa2889a2087d0941d0468540b12a0982007a1d0641704c1183607801c1502e4a8260801f0641704c1182607811a1582c4a8280821e8741904e0d81e00602687818059144390840900921c061160510f8310981903801607a1c0581504c1043e0c4260640e00601e0601704c104390840900701904c0d01903000e0701704c0d01903000e09a1e060164510e421024024870184581443e0c4260640e005820870160541243e0c4260640e00581e0601704c104390840900701904c0d01903000e070170440d01903000e0b81e0410e4310b8260781121223e8790e4310b8260781120e82e0aa1e42106410e0b81e0410841904303e0ba1e42106410c0a81e0410841904302687818059144390840900921c061160510f8310981903801607a1c0481043e0c4260640e00501e0481043908408c09a1e060164510e421024024870184581443e0c4260640e00581c868184581443e0c4260640e0058208701243e0c4260640e00481e0481043908408c180541384a1213e4d9304b9264811e461164491183e0d82e0981e04b02047018450124310640100791c059140410c4190040220781a8621484a0c81a0048821703a0c82e0b02b4250741142105e0f13a0d02e0b12a07c1905c130460d81e0080861703e4e8360c02e4b12a07c1905c130460981e0488841783c4e8340b82c4a8210641383607801d0a82648818059144390840930a824488184581443e0c4260640e00602448816054130410f83109819038018099220601704c1043908409209122064130340640c0040244881704c0d01903001009922060164510e421024024488184581443e0c4260640e005824488160541243e0c4260640e005c2a099220601704c104390840950a8244881c064130340640c005024488170440d0190300110b0220681904c0d0190300120b81e0410e4310b826078112150484390c42e0981e04403a0b82a42106410c0b81e0410841904303e0b9084190428) else (0x430821a0621805e171424f93c4e9364d1324c12e4b12b83a0d82e0881e04b8480b92a068160481038480f93a098200791c46e0881e0458264881805914439084090078120410e42102301e0481043908408c0b8264881805914439084092078120410e42102306e180541384a1213e4d9304b9264811e461164491183a0d82e0881e04b82c09222062160520f0320901a030018128308b81c46818858128440d01c006020878128410f031090190300142085c1203a0c82e0b02a098200781805812041e1502c4a8260801f0721885a128460d81e00707c1582c4a8280841c862138360780184a82087018850128320680120711a0621404a0c81a004020870128320640a00382487816052128410f831098190380184a82488018058148490f8310981903801a1582c0a02047c1c862138360780161502c4a8260801f0741a8621383607801a1582c4a8280821f0721884e0d81e00603a0b82a4390c42e0981e044a549223e8b90e4310b8260781140a81e0410841904302e0681042106410c1a0621805e17254921424f93c4e9364d1324c12e4b12b83e0d82e0981e04c04c0b12a092200601484e0f8360981e03801c09220060148490f8310981903801609220060148490f831098190380162105e0f0340b82c4ac2407c1d83607801a2105e0f0340c02e0b12b090210760d81e00701e0410a82206810c07a1c05a140420c81a0040480b92a07a1a0581204100711a05a140420c81a00401e870108320640a003824488160510f831098190380144a824488180581443e0c4260640e00601e87016850108320680100711a05a140420c81a00401e870108320640a0038841783c0d0300b4240841d8360780182105e0e8340c12e0b12b0942207c1d06e0d81e008086180540e8360c02e4b12a0a0260801e68841783a0d0304b82c4ac240841d83607801c0e82e0a90e4310b8260781121805c4390c42e0981e0440821a0621805e171424f93c4e9364d1324c12e4b12b83e0d82e0981e04b84c0b12a090180560f8360981e03801809122061160510f8310981903801609122061160510f83109819038016152501210a82206810e0fa3a0ba2a42106410e0fa3a07a1a42106410e0821c0621404a0c81a00401c46818850128320680100821c04a0c81902800e140350b0220781c06a188530f8330981b03801e150330a8260801e4711a86216c3b08c09a148330a8240801c46a188530f8330981b03801e078104310a826078130242468da268590c42a0981e04c0940e82e0aa2685b0e4210641302502e07810c390841904c0900b81e0430e4210641302403e0ba2685b0e4210641302482a07810c390841904c0901202e0711a058120430f8330981b03801a0fa360801e4711a86216c3a0981e04c09a128300711a06012c3e0cc2606c0e00604))))) else (if j<16 then (if j<13 then (if j<12 then (0x4260740e0090480b81c46816048118360780141c04a0c01c4681804e0d81e00501e0481043e0c4260640e0048300801243e0c4260640e0048480b81c46816048118360780141c04a0c02e0711a060160481183607801a078120410f831098190380120b820078120410f831098190380160b92a0801c060140480c01800502e0781142a0881a04382e0711a058118330881b0580141c0300711a060138330881b0580160781043e0c81b0440e0040300801243e0c81b0440e0048244881643e0c81b0440e00492a091220601643e0c81b0440e00582e0711a058118330881b0580141c0300b81c46818048118330881b05801a0781043e0c81b0440e00402e0801e0481043e0c81b0440e00586e1202e078100200601101202e0711a058120460c81e005070128300711a06013832078014078120410f831088190380120c0200490f831088190380120b024488160510f831088190380160b12a09122060160510f8310881903801a1202e0711a058120460c81e005070128480c02e0711a060160481183207801c078120410f831088190380120b820078120410f831088190380160e82e0ad0a82206810e2085c0e82e0a8080180440320b82c0a8240801c060140480c0180068220781c06818050120300600140b01e07016050120400c0180050701282e4a82087818858128440d01c00682e8b01e05810c350841d04c0140b81a05810c350841d04c0121202e4b01e8701604810c3306c0161202e4b01a058120430cc1b00503c0d02e0b42a4991e45910c360881e04c01c1202d0a81e058120430cc1b00502e0a90e42e0881e04c010078104390b822078130042408f2308b10e42e0881e04c01490230882124390b8220781300503a0b82a88212c310841904c0140ba2c07810c310841904c0120b81e87010c310841904c0120f82e8b22084b0c4210641300503e8c01e87212c310841904c0140a81e0430c4210641300402e06810c310841904c010189424f93a4d9324b92a8360b822078130070480b92a0681604810c3306c0140fa300981e46a1884b0d822078130060268801805a1243b0c4230640b00581e0481043b0c4230640b00481e870120410ec3108c1902c01409a20060168490ec3108c1902c016078120410ec3108c1902c0121393e4d92e4991e459108360b8220781300701a059140410c41900386e1202e07816048114210741141202e06816048114210741121b8480b81e05812040e1202e068160481030861203f0e8360c02f0a9264811e46116449118220781240e82e0a90e4310b8220781120b81e0410e4310b8220781121805c4390c42e0881e0440541210e4310b8220781100e82e0a90841904302e0781042106410c0b81e0410841904303e0b90841904283e0790841904282a0781042106410c0b81a04108419) else (0x7801a07a1c0581504c1043e0c4260640e0061320821c060160541243e0c4260640e00681c05c130340640c0039320701805c130340640c00481e870120410f831098190380140c0208701243e0c4260640e005024870160510f831098190380144a824870180581443e0c4260640e00601e870120410f831098190380140b820870120410f831098190380161b8480b81e068160481040841783c4e8340b82c4a81f0641704c118360780202105e0f13a0d0300b82c4a8210641383607801e091220581504c1043e0c4260640e00613209122060160541243e0c4260640e0068244881643e0d01d0440e004932091220601643e0d01d0440e005c2c091220581443e0c4260640e0059330b024488180581443e0c4260640e0068344c8244881c060160510f8310981903801c2105e0f13a0d02e0b12a07c1905c130460d81e0080841783c4e8340c02e0b12a0841904e0d81e00782448816054130410f831098190380184c82448818058150490f8310981903801a0912205c130340640c004132091220601704c0d019030014078120410f831098190380120c0200490f83109819038012091220581443e0c4260640e00512a09122060160510f83109819038018078120410f831098190380120b820078120410f831098190380161d8500ec2c0881e0701b8360780161e8559242e098220801e06a1784e1060781483d0b024088200781c06e0d81e006c821ec5c150430bc2d0a8280982007980b82c0821c0621404a0c81a00502c07c1c05c140440d01c00486e1202e0b01e058120440d01c00582a0902007218852128320680140a82487018052128320740a00506e1202e0b01e058120430cc1b00582c0902007218852128320680140ba2c078160460d424074160050480ba2c07c1c058120460d81e0058480ba2c078160481143e0d4260740e00682c0801f0701805c1404811034070018148348b0240781c46c1905c1543e0d4260740e008078148344ca2c090200781c46c190550f8350981d0380241202e8a81e058120450941d0450480ba2c0711a058120460d81e005870128308b01c4681804e0d81e00581e0481043e0c4260640e0048300801243e0c4260640e0048480ba2c0711a058120460d81e005870128300ba2c0711a060160481183607801c078120410f831098190380120b820078120410f831098190380161203a0c82e0b02a89a2087a1885a128450941d0480549202a0982007a1885a1284141e8549202e0a8260801e8621684a10606e1202e0a81e0581204101b82e078160460d4240741600506e1202e07c1c058120460d81e00586e1202e078160481143e0d4260740e00682e0b02107019050120440d01c0058781483c4e8340901e0711b064170550f8350981d0380241e0520f13a0d0240801e0711b0641543e0d)) else (if j<14 then (0x58120420d4200741200586e1202e0b01e058120420c81a00586e1202e0781c058120420c81a00586e1202e078160481143a0d4220740a0068781483c0d0240801c4681943a0d4220740a00786e1202e07e1a0581204102105e0f0340c02c4a8280801804a0c81a0070781483c0c0240801c4681804a0c81a00683009020060140490e831088190280181e03c4e8240801e0711a8350801d04801a0d13209122060160510e8300741102801a1e0520f02c091220801e0711a83206801a0b024488180581443a0c4220640a00606e1242a078160481039320901c060160510e831088190280180f02c090200711a060140480c0180060340b02407018050120300640800589c6506a1905e158521280d42d0801d04686a15852540441003c0a0240801c8350801d047864130440e0340a024060148310801d05409c110340a02448820070180550e8350881d0270480b12a07816048108320680141202e0711a058120420c81a00501e0481043a0c4220640a0048781482c4a824488200781c46a0c81a00682c091220581443a0c4220640a00582c4a824488180581443a0c4220640a0068701292a0821e0621604a11034065870128300711a060130340700140c0200490f031090190300121e0520b32a090200740d01c0050721302cca8240601543c0d4240740c00692a0902007218852128320680144a82487018052128320740a00502c0902007218852128320680140b02487018052128320740a00502c0821c0621404a0c81a00492a0821c0621404a0c81a00482e4a8200701805012030060014148350b0240781c46a1885a14c3e0cc2606c0e008078148344cc2c090200781c46a188530f8330981b0380241202e0711a058120430f8330981b03801a1c04a0c01c4681804b0f8330981b03801a1202e0711a058120430f8330981b03801a1c04a0c02e0711a060120430f8330981b03801e1e0520f42c091220781c46e0d81e0060781483c4ec2c091220801e0711b83607801c1202e0711a058120460d81e005070128300711a060138360780141202e0711a058120460d81e005070128300b81c46818058120460d81e0068220781a8621484a0c81a00482e4a8200701805012030060014218609203a0d8300b81e8621684a1060551202a0982007c1905c1304142085c1503a0c82e0b02a0a0260801e60480b81e86816048114250741141502c4a8260801e8741905c130460d81e00707c1582c4a8280821d0641383607801807a1c0581504c1043e0c4260640e0061320821c060160541243e0c4260640e0068248701643e0d01d0440e0049320921c0601643e0d01d0440e005824870160510f831098190380144c824870180581443e0c4260640e0060540b12a0982007a1d0641704c1183607801c1f0560b12a0a02007a1d064138360) else (if j<15 then (0x450780f0240801d0330801b0500141c834090180540c42006c150300161c84c0d024070180550f0350901d03001a1e0520f0340902007018c3c0cc2406c0c0071825713a4c8304a828090200720c81986095c4e9320c12a0a0240601543a0d42207409e6093a4c8304aa0d420074112258601504e12848100380c0280801804a0d420074120090861803e0d8300b82c0a0200601283206801c1e8540f830098200781c0601283206801a1d04e0d830098200601604d0e8350881d02801e5a162570441003c0e0340c02c8350801d04801e63968508404e8340c02c0a0240801c83206801e62162508384c8300b0280901943a0d4220740a00802c0801c060120350801d0400140b01e07018050120300600120b020070160480c01d0200121c04a0c12a0801804c0d01c0050700c22e0821e060128440d4200741181c04a0c22e0781c0621604a11034066070128308b8208781604a1143c0d42407409c4a82007018050120300600122105e0f0340c02cca8260801e06016048110340700220f0340b32a09020070180480d4200741000713a0d02cca8240801c060140480c01800683c4c82cca8240801c060120300740800693a4c92a0902007018050120300600180b0200701804a100350801d0400160b01e07018050128400c01800502c0801c058128400c01d0200144a82007018050128400c0180050340711a0601484a0c81d02801407a1c05a140420c81a00402c0821c0621404810832068014070168501083206800e07a1c050108320740a00402c090200781c46a18852128320680180b0248701805a128320640a0051320701805a128320640a0048300711a0621404a0c81a0048300821c04a0c8190280100d01c0601484a0c81d0280120c01c46818850128320680120c020870128320640a00412a090200781c46a18852128320680180921c05a128320640a00412a0921c0601684a0c81902801407a1c05a140420c81a00401c46816850108320680100b81c46818850120420c81a00501e870108320640a00382e0821c048108320640a004896180541384a1203e0d8300b8260801e060120440cc2006c1400a9685895c508404e8384c8304ac0cc2006c1400787a1503e0b8260801e07018058120440d01c00783c0b0240801c060120350801d0400180f02c09020070180480c01d02001663968508404e9320c12a0a0240801d03407001e4e92a0902007018050120300600161d04e0d82e0981e0601604810c3c0cc2406c0c0080340b02407018050120310801d04c080068340b024070180501203006c08005988589420e1320c12a0a0240630f0330901b0300204c92a0901c060140480c01b0200160f0240801c060120350801d0400160d02407018050120340801d058080060340b02407018050120300780800586e0b81e) else (0x141202c4a81e058120460d81e0050480b92a07a1a0581204101202a078160481030841783c0d02e0b12a098200781805811836078020218601203a0d8300b92c4aa228721a0601604810802c0821c06214049108320680140a82087018850124420c81a00502a0821c06214049108320680141b82e078160460cc2206c1600502c0841c060124440d8240781400582c07c1c06414049110340700140b02107016049110340780c00502c07c1c05c140440d01c00482c07a1c05a140420c81a0048480b92a07c1a0581204101c04a0b12a0801804e0d81e005082170480e8320b82c0a8260801e0601604810782c0841c060124440d8240781400582c07c1c06414049110340700140b02107016049110340780c00502c07c1c05c140440d01c00489618054138480f8360b826078118330881b0580201b8480b81e058120450f8350981d03801a1b8480b81e058120450f8350981d03801b1e4520f82f0941d468180581183607801b1e4520f82f0941d468180581183607801a1d04e0d82e0981e060170501143e0d4260740e008074138360b8260781805c140450f8350981d0380201b8480bc1d46816048118360780161b8480bc1d46816048118360780162105e0f0340b82c4a8260801e060160460d81e00809618054138480f8360b826078118330881b0580200b01e87016850108320680120a82087018850128320680120b82a0821c0621404a0c81a0050500b12a0881e0701b8360780142085c0e8320b82c0ab08c1b0450520a824488204781c46e0d81e0058540b12a0982007a1d0641704c1183607801c2105e0f13a0d02e0b12a07c1905c130460d81e00802a0821c0621404a0c81a00482a0821c0621404a0c81a004868188601785c920420f83c0e8360d0300b82ac2306c1240b81a058114330841b0540121202e0681604810c2106c1121202e06816048114310740121202e068160481030821703a0b82a0200601100c82e0b02a09020070180501203006001a0881e0701a060140480c01800502e0781042106410c0b81e041084190430480b81a05812040c1202e07a1a05812040e218601203a0d8300ba228721a0601604810706e1202e078100200601101b8480b81e0400801804406e1202e0781a0581204100e82e0a9084190430480b81a0581204308c1b0448480b81a0581204308c1b04482a0821c0621404a0c81a0048480b81a05812040c1202e0681604810302e0a820870188501283206801426096250681805c15050120080180460480b81a058120430ec330b4250741181202e0681604810c3b0cc2921202e068160481030941a0601705414048020060114258941805c15050120080180450821703a0b82a0200601101b8480b81e040080180440941a0601710e4310b02407011425060150484390c42c0901c0)))) else (if j<19 then (if j<17 then (0xa0c82e0b02a07c1905c13041a2105e0f13a0d02e0b12a07c1905c130460d81e008074138360d22e07c1c06017052128450f8350981d038024218611203a0d8300ba1b0641704c1060700c0200601303108019050014661941a864178561484a0350a4200641200706a1905e570441003c0e0340c02c831080190480201a85614950110400f028090200720c42006412008064110380d02809018831080190540a006864130440e0340a02406015030080190480c00786a15852140441003c0a0240801d031080190500202686c16856150521404e12848118400f828098200790841904a06a1905e170441003c0e0340c02d03108019050020260962506a1905e158521280c42a0801a05001e26896250861e8741c06e1b0661805a158541384a1210a82206812a260962508e22086210821b06a1a066190621805e1710a82206812aa0a5c1223a8c8308a8260801e0601604810723a8ca2a0902007018050120300600180b01e07016050120400c01800506e1202e0781604810c2106c1141202e07c1a05812040e0791c059140410c41900401d06816450104310640101b8488a81e05812040e1202e0741a05812040e1202e0681604810302c0781c05814048100300600141d8501203a0b8220781c0681805812041a0881e0701a060140480c018005096180541384a1203e0d8300b8260801e060120430841b049886180480e8360c02f08c1d0681805812041c1202e0681604810c3d0cc2506c0d0060480b81a058120430ec230248480b81a05812040c0c82e0b02a09020070180501203006001a078120410f831098190380120c0200490f83109819038012078120410f831098190380120801243e0c4260640e0040511202e0881e0701b0641704c1058220781c0681805012030060014218611203a0d8300b81b0641704c1060480b81c46816048118360780141c04a0c01c4681804e0d81e0050480b81c46816048118360780141202e0681604810301c058148420c81d0280108b02407016052108320740a005070128300711a060138360780148b0244881c05a108320640a00501c064130340640c00381a064130340640c0038320701805413034070010068180541303407000e150330a8260801e4711a86216c3b08c09b0a8244881c064130340640c0050330a82407018054130340700141e8545403b0a826488200791c46968b02407016052108320640a0050480b22a07816048114350740141202e4b01a058120450d41d0050480b81a05812040c1c04a0b92a0801804c0d01c0050320b82c0a8240801c060140480c0180068480b81a058120450d41d0048480b81a05812040c2105e0f0340b82c4a8260801e060160460d81e00806e0b81e058118330881b0580141202c4a81e058120460d81e0050701282c4a82006013836078) else (if j<18 then (0x320901c0601443a0c4220640961904c110380d028090180520c4200741102801e22864110380d1320c02c0a024060148320640a0080440f0340a02448820070180520c81902801c0c0200501243c0c4240640921d04e0d8348b81e0701805a128450e8350881d0280221d04e0d8348b8260901e0601684a1143a0d4220740a00901c058148420c81d0280100d01c062128310881b0540a0050348b0240701884a0c42206c150280180d01c46818052128320740a0050348b0244881c0601484a0c81d0280181c04a0c0200701804c0d01c0050340711a0601484a0c81d0280140d22c0912207018052128320740a0061320701805a128320640a0049328b0244881c0601684a0c819028018621624e8384ca30ca8240801c0650e8350881d028022621625093a0e1328c32a0a0240650e8350881d0280221e0520f034090200711a0650e8350881d02801e110340a0244881943a0d4220740a0060781483c0d0240801c468180550e8350881d0278780f13a090200711a8350801d0458781483c0b024488200781c46a0c81981a85614950110400f028090200720d420074120080901a8441003c4e8340c02c0a0240801c8320680201103c0d028091220801c0650e8350881d02801e0d1320901c060160510e8310881902801a190561483c0e0340801c0620c42206c1502801e1925e148440e0340a0240620c42206c1502801e1c04a0c01c0601303406413207018052128320740a004932ca82407018052128320740a0059320711a060160510f831098190380180d22c0901c0601484a0c8190280164a82107019050130340700121202c8a81e058120450d41d00506e1202e8a81e0581204104a82107019050130340700126095c4e9320c12a0a0240801c83206801a6095c4e9320c12a0a0240650e8350881d02801e6093a4c8304aa0d420074120051685895c508404e8384c8304aa0d42007411c63968508404e9320c12a0a0240801c832067188589420e1320c12a0a0240601543a0d4220740a01b8480b82c07816048110340700160b01f07017050110340700121c04a0c12a0801804c0d01921b8480b81e058120440d01c00502c07c1c05c140440d01c0048304a82107019050130340700140b82107019050130340700121c04a4a8200601303407001222864110380d0320c02c0a024060150340680c00802c091220581443e0c4260640e00582c4a824488180581443e0c4260640e0068520b12a091220781c46e0d81e0058781482c4a824488200781c46e0d81e006878148344ca2c090200781c46c190550f8350981d038024154480a8260801f0641704c1050540b12a0982007a1d0641704c1183607801c138348b01f0701805c1484a1143e0d4260740e0080781483c4e834090200781c46c190550f8350981d0380242085d1203) else (0x271941904c0340801e02801227194178561484a8c2120350b4200741200704c0e0348c02809018052128310801d0540a0079941584a8c2210350b4240741146506a190601795c8f2310350b424074160071941a9681585414c4a8f2210350b42407416007998650645884e8d2248640c4240741303801c650601584a122308840d42d0901d05801a259941c05612a308840d4240650605704a100380c2218350901941384a0e2300a2200660c4240651946086a190601795d0f42e8350901e0069946086a190601795d0f4308350901e006998651761a96815854149510f4208350901e0079941905a13c350941643a0c424078018650645884f0d4250610e8310901e0061585404450c340a026091230660c42206c16007896650861b86c198601223e8bd0658966506e18056128488c2210350901e00686057048100380c02e8860d424078018138480e0368c0288801805e0c42407801a261941d86a158521440d01e0050821a0601710b024070110208681805c0a90e4310b8112258821a0621805e1722f4192270821a0621805d034078012650862086c1a0661805c8bd0651942086a1905e1740d01e0048962506a1905f034070160048941a85614c0d01c05801026096250650300901c058012258941a86417a2c430070112250681805c428080180440941a0601742a4390c42a044894210681805d0320881a058014251821a8641785d03206816005098251761a856148510320681600589e2506443c0c022068160049941a0621805c8ea2f0350b424074160069966506a1905e8f2310350b42407411866196650648d2248640d42c0901d04609c1a86417a3c8c40d42e0901e0580182706a1585312a3c8840d42e0901e05801a270648d2248640c824078130380162186c198611723e8bd0b8260781162705612a308840d42e0901e0580161a86417a3c8c10d822078130050821a0621805e1723a8ba2b4250658821a0621805c8ea2f0350901e0058962186c198608fd094190270841a86417a3c8c40d42406509c260781a85614a3c8840d42406589e270721904c8d2248640d02406589c258701584a8c221035090194250681805d0fc2e822068112250681805d0f4310320881a0580161805e128400e0308860d42406504e1304a0e2300a2200660c424065894208681805d0ec2e42a0881a045868188601785d0fc2ec2e0981e045868188601743d0c10d824078150058942186c198609713e4be0b826078118258941a8641793c4c40d8240781500609e250661684e4d92683e0a826078130268982589419134491190320901e054018258941a8641793c4c20d82e0881e04c01a270941584a4c1208360b822078130060701283008018050130340640c005834091220601443a0c01d0440940d02c091220601443a0c4220640960d1))) else (if j<20 then (0x742c8330a0190459986506a5a056150525441c8330a0190469941905a13a0cc2908019054094650645884e8330a42006415025096650861b066180488b906411425994180561284884c0d4280641161384a120380d828060168490801905409a129480e02806214020064120250986506a158521421d0300641141e1761a856148500740c81a0450821a0601710a822068110250681805d0a90e4310a8112650821a0621805e170488a90451941a0621805c8ac0c019044896650861b068198601722e41146506a1905e1722d030064112608681805c0b40c822068112211821a8641785c0b40c81a04505e170400f0380c12e0b2068160058846086a1905e0310a81a0048785d86a158520310a81a0048644380c42c0881a0038821a0601710a822068110250681805d14449024070112250681805d0a90e4310a8112251821b8681805c42a0881a045094608681805c0310a822068114250866086c198609210a8112250846086a1905e42a068112250785d86a1585242a068112250644390a02206810e258941c16e1584a42a06811225068188601785d0a90a822068116212821a8641782c034074140050789d86a158520700d01d0500141c8640520e0340901d0500121c26e1584a0480cc2c0741400504a920380a0180490801b0540c0058400f0380c42e0b01281b0480140e028064160501242206c150280161c056128128330b01d044086a086e1b066184480bd0448701b856128128330b01d04484a100380c42c0801281b058014128380a0180490881b05409212848100380c42c0801281b058016128480e0280601242206c1502504a100380c02f0b02004a06c1600584a0e028060170501242206c150258380a018058148490901d0440941e0761a8561481c834074112a58821a0621805e1743b0bc2ac2b08c1b0470821a0621805e174480ad0448821a0621805c0aa0d01d04488620a6e1b0661845c0bd0448842086a1905e0b20d01d0448861a0601702f42a0881a0448681805c0b40d42a0881a04485e570400f0380c02e0b21301d0580182196e1a0621805e1702ec2921a0621805c0b10cc2c0640941a0601742c830080180448821a0621805e1722b429044868188601722b0350a0190448861b0661805c1222f42904486a1905e1722d0350a01904486a158521421d0350a019044864132150350a020064110259941584a122130350a01904504a120380a018849080190540942196e1a0621805e1730a81121a0621805c4330a01a04409421a6e1a0601730a020060114250681805c8330a020060112250681805d0b90a822068112250681805d0b10a822068112270941a86417c2c0310a8192270941e06a158530700c42a065094208681805c8a90b024070114271941a86417a2c030068012271941a85614a1c030068012) else (if j<21 then (0x5c8b40630862106017c06283101840c20d81862505c8a90a20946085e17406289e2510e02406289c2505e43006286017a0c1a0c42042584e83108204a830412a0c120c81840c206120881841c0188207250608b872548317206c00a2085c8ac06208417a2d01881c86413215018a2708417a2c209c2607814a1c289e270721904c823023896218608b88270961c05612a12309c2105e81b002a71178301a78095081a700620d424062a85128301a731281901890c206109c1792d01d00289e2720901b03400ca5c308320622970620c4220629948c406199486409018920c5c4b206c00a1805f0c4062424420413c1883109018a6584b0c066584b0640621860c606189c66194178521280d42d0801d0480181c05612830080120330b4240741400604a100380c52a080130330801b050018128380c0280801804c0c42006c1503001a5a1625704b4ec314a80cc2b0801b05001a6606a178561484b0f4210700cc2b0801b05001e1905e1304b0d425064140330a42006c1503001e148440f4340a0240801d064150310801b0540c0080709b85612830080120330b4240741400684a920380c02808019050130310801b0540c00786a1905f5703c0c02c8330b4200741200686a158520f0200720cc2d0801d04801819034090188330b420074150280161003c0e0300b02004a0cc2206c120060380c0280801804a0c42206c15028018148440f0340a024070188310881b0540a0070400e0310b82c080128330881b0480180e0300a0200641604a0c42206c1502801a110340a024870188350801d0540a006064130148380d01a0300100e0340a0240601484a0c4200741102801a138380a0188490901d0440921905a1390e8330a424074110250645884e43a0cc290901d044094111420d0280982448c1c0660c42206c1103801e138380d828060168490901d0440961e2761a8561481c03407001213a4a0e2300a4240801884e0c42206c15027198191621585213c35074188330a42206c15038020191629785213c35094188330a42206c1503801e1e1761a96815854149500720cc2c07411a14950111420f4340a02609122074198310881b0540e009084a086a1905e0b00d01c0048601795c1003c0e0300b21301d0580186086a190601795c0b20cc2c074116211821a8641805e5702c8330b01d046086a086c198611203e0bd0648601795c1003c0e0300b82c84c074160069941a86417a2c030064120048986506a158528700c01904801465064132140300801904801225994178561484a8480d4290801904801a1795c1003c0e0300b2128310801904801a110280921c420064120040380d0280901884a0c42006415028018259941584a84c0d4280641121384a0e02806212420064150251941a8641805e5742c8330a0190459941a8641805e5) else (0x1941780c01a0029941300d02006800c12c1803108018a1783083060920c10188350801880c20c1018834081a0c8184259941c05612a13018e651821795c8b40631944390901b0228869c45e0c40628749c01883509018c1843083206204f0620c42206299814c2483108818c258610c20c818a2584f0620c42206327809509018821a701845e0c40630749c01883509018c1c04b01861c04b01861c03083606210e42406184e43a0c424062818834061a780940618821710a8108650821722b018a65082178))))))
def genIndex8 (j : Nat) : Nat := if 4 ≤ j then 0 else (if j<2 then (if j<1 then (0xe45719c4e8a08206ffc003c003c000171ea18dc667c0015885a7669899c6e7170ac176686345c2c33d6242c08fc003c003c003c002840c881e587b053fc000c1e7c003c003c001861bc003c0011629e1e687c50297c003c001180bc003d5f3c002060c18c7c003c003824bc002d31e64a4d27fc003c0020591525304a7c0e8046fc00363251867c003c003c000e725608b93c7c003c003c0031733a2db538bc00280b8873546f3d17f38e3c003c0014386d8cf8825c617c00113ac0646c5bfc003c00210e048da800cd86842cf8468a80bc00023b4c23266ed87434098969fc003e793c002004fc003c003c000431fc002280d01d3c003e37bc003c00065f3c003c0028007c00152efc673c003c000d73cd357c0039782379ae65553dfc000668140a7d8926248c7d7c27007a4c75005de4502972806ba08d708216797878ed5bbc0009539842082afc003c003c00208f7c003c003c0028017a2bbe56fc003c002e01a8407c00248afc0038637c002e4fbc001057715ffc703c003827aa41f2368530bc002815743cbc003c000d60101efc003f2eb406d0548e66bc003c003c003c003c0038427c0009743c02eb84bc00086b3c31bc002838a93f1c6be8183034fc001416d82bf963367b611463674752a449602f3c75cd8a784cd8243c000802415b7c000c283c003c003c003c000865e48bbc003c001a44945b1c09164dd382fc003c000d717e33fc003876042c522e1d2928780029f8187c002c259033bc003c003c003c003c003c000d7f6c63bc003c003c003070fc00206b50883c00187abc147c002850786c50037c3d9183fc003c00040cbc003c003c00158afc001c68bc000806bc001661fc002c308554596d7c001954141fbc003c42fc000602ac713c003c00267a0427e851882a6c403c003c003c0034837c003c0031767c002e0a4d60958f7c00023f3c001c3fed6f796ebc001a595052913e48605877d38efc002a577c00197cc88d1c31183bc484fc00083ae80f9a123c003c00296fbe2c4972cc80ee389087548ff081488dff28fc003c003c00353b7525487f1a110f352c71b2223c00166970201415bc002c043c003c003c0021238275bc003c0000625c3dd819bc003c003c003d89fc003c002a244181bc003c003c0025a4c1090c0240300ae38c920a04129d84000001c8c464044d0090405870d89407d504a040008e064801835061830010e3b911c834638202d0830400121c01053cd00820004610125004a0a20000492c40052c011b38010e0910c36c129c0880191000821c02402820002031400c53000410402192081162c20002003000ce1872800410832470c00001861431c83470021801020c830e0410420010020831c42002040040012cc0031cb0051c00821042400000840000c00940091c10003030c00041000451f9) else (0x12e42840151553fc003c003c00166e22023c003c003c003c003c0000196835bc0014893c63fc00246f8814a92e9436967d7c003c003c00085a61748c5ab44add024420c41f11622c415d863c001e74ce8f788cca08541bfc003c00145b806cfc002f2ed085fc003c000864bc00307845607c003c003c003d52692c3c00118800447569bc000e557c29bc0024463c003c003807c05c7055001b12799c206e3ec8487c00273b653148162074f123265230023c21184358849034605db464e6033a37583a4137023014063c003c0000327c000d803c00283f735e3c0020353c001c2d20633154c438d45f4c52207b1013a25cfc000c50bc002c57a93e9c0d161cbc00388b1044b86ae7303c0d8c4b3c003c003c003c003c0000141e255818a45cfe258a0dbc0018793c003c00023dfc00244a3c002982cc2aa8457c0031394c4ef461fc0009118850d41232789c3cfc003c003c0028808d1c680b7c003c00380a29297c00084df0603c003c00393b09613c00216fe06a2c05fc003c0004560114eb7f7c0011827c00298efc0028115c1b7c001c4b7c003c0035173c003811bc003c00182d4c51d06dcd6f3c0014053c0008655c3bb030657567602c6e30663c001e29fc003c003c003c003c003c000837d8813c002049e81c506efc003c00242232607c003c001e2cec28fc003c000180fc003c483c000e0e5e7fb07f442dee3e7018c58e3c000c2fbc003c001c14e007683c3c003d7f2e52b64cc574e56e595d85021181f816718e8c1dbc000c2b3c001453005ad407bc000c4e7c003c000172787ffc003c003c767e82aa3c3c003c001976fc001062fc003c029c83bc0019836c2e3c003c00201d425aa83ed8361c12702c3c00342eea63bc003c00098b42564253582ffc003c003645aa5bbc00220bd577314f79654436e954ae7a701ba6017c00181df68c6987d517916d3c00384c3c002024dc8ec6103037a12da36cbc003c000c683c001c15f8413c003c0000269648fc003c00067bec09fc002d797c00028dbc003c003c00317be5282c72bc00102e7004bf2d98113c003c000477b609d472de67bc00163a263d784768513982373ec2757c00020caa82cc1a4841a168a079ed706113bd570d2c475f30065d7c3c002055a003f401a03f2774a768a96951534d7f98431a45c57b8076888e6451696708684283448638870035dc438a6f0d307c003c0010133c00050e815d1c6d8d4e3c003c0024845d14ad2f3c003c003c003a586088e6124d033d284188aa8d3c5e7c002452505d280cfc003458940d7c00307ca82b788a00103a2fc1237c002465005fec0f197d4246c653c01cfd303f803c001c22e88bc84f1b318210e63c4c253c001479b058fc003c003c002e6d0c01fc00288969877c000c557c003c0036091d5e5d843c0019553c003c003c0038)) else (if j<3 then (0x1b0557744d700f7c003854691f7c003c003c001175f10288070688b013fc003c000082dd27bc003c000924bc003c003c00397ebc003655de027c39d039ac6ebc001e7d8a1fb855d40111333e80763390357c001e0b4d763523f0316585b501cc58056e103c7c003c003e703c003c003e2ebd6dbc003c000042b433210e5c4c9841cd89643371847c003c5f3528ad7a86313c0038276449951754238524e125bc003c7754478968fc003c19fe2a5466c029185ec81a9966440548173a857c00068a3c000575bc003c003c003c003c003c0034697c00187ebc003274900c7881bc003c00215efc003c39428e7e83f88c157b6016bc0020538869e9786449147dfc0017767c00263cbc00283d7d2bbc001563fc001c0bfc0020749961ec7cfc00100ac167640b3c000e84248b42350410540ed17fc97c5c43fc003c003c003c003c002467fc001887fc003c000c7fbc003c001c64118fbc00242eb66f6985f95e2d4dfc00244bc779dc3e3c0014303c002d67c61e0284ba57fc56fc00215d7962e8179529bc00183b7c0030857c0029737c00348e3c003c002e487c002c833c003c000901b56efc003c00256270393c0031323c00284aa531a03b2c7e3c001252cd32bc003c0018246089fc00142a3c00008abc003062bc003c003c003c00003fbc003c00066a64717c003c001e133c000d8079533c003c00057df875b22ee476d97d9a230183bc003c003c00318bbc000470687e7c00387d112a381c088f32181054fc00166d7c00225e384fa883ec567c0000466685bc0030543c003c003c002444cc5e98471c6c9b45a077081c84569f8d68451e02f445fc00048fbc000445bc5cb44fd9774a0a24757c003649bc00207bfc003868fc001c797c383c002c033008206105739c2dbc003c00293a1d7edd5f7c00245b5c678e8fde12bc003c000a347d2aa13920720459fc003c003c003c001628f01af53ba823fc003c8c7c00360e2e0979723c003c001410e4038b6f3c003c7a0c853011fc001570fc003c00318a934f78084865bc003c0011713c003c003c0030747c003c00087099857c0000264e44ff45fc00344bb92f4089ac86d9639e513c003c003c003c00296a3c003c003c00308ebc00341ebe628c7dbc000880341e3c00245e373e604f79398c192539fc003c003c000a8321578c25cc48fc26c0584c85885a1a1b4052fe65fc000d5bf06a706098377c003c001847cc789d8a3c1fee0ffc003c003c003c001c21fc003c003412a844106d3c003c000a500432bc0fe1276d82962dc8731008bc001c28880c316c8134bc003c7b8a719502ca35ce54352a54342873e1813d6cd017d47af40e2c573c00343eae664570342bbc003b5dbc00222ca888bc0025337c003c003c003c00196368234a34e0227034a44e004d343d286f5c7c2a5b7c000d569c) else (0x1603ba7070726471fc0010261a2c3c00092cd0058887968cbc003059a480584dbc00392dfc003c0029387c003c003c001188fc003c00043e6025766bbc0028536552dd366e7f08668560fc003e8c3c0034867c73bc000275c61f4d814138fc001e8d6048ac32ec22b1768821a08cbc0028623c003c003c0000693c37104c7c003c00383a815dfc003c003c003c003c003c003c003c003086bc003c001c594857e01f707b7c00286741617c00008a7c003c000635bc003410bc00b430ce6fe17d232de81a347ef420bc00292b403a3662646c1c32245d563bbc003655bc00223be06d4e8b8c6abc003c001c2f541361273c00242cb484200dc869bc003c00285fb58bfc0012251482bc001c40bc000a847375bc003e569e4f500abc002c885409698dea42f4215404490efc000c3649753c0016)))
def genData9 (j : Nat) : Nat := if 14 ≤ j then 0 else (if j<7 then (if j<3 then (if j<1 then (0x1906ff38c817f9c631bfce3185fe71882ff388cb7f9c454bfce228dfe71142ff388837f9c440bfce218dfe710c2ff388417f9c410bfce1a0dfe70906ff384637f9c141bfce098dfe70106ff380637f5db54bfaeda8dfd76d42febb4cb7f5da54bfaed28dfd76552febb2a37f5d950bfaec2a5fd76146febae837f5d740bfaeb985fd75c42febaca97f5d651bfaeb20dfd758c6febaa837f5d540bfaea98dfd754c2febaa417f5d510bfaea20dfd750c6feba6a37f5d350bfae9985fd74c42feba4cb7f5d251bfae9285fd74906feba4817f5d231bfae9185fd74882feba4217f5d131bfae8985fd74482feba2217f5d065bfae828dfd74142feba0637f5d030bfae8105fd74042feb9ea37f5cf50bfae7a0dfd73d02feb9e217f5ce51bfae7285fd73906feb9c817f5ce31bfae7185fd73882feb9c217f5cd10bfae628dfd73142feb98837f5cc40bfae6085fd72d06feb96817f5cb30bfae5885fd72946feb94a17f5ca41bfae5205fd728c6feb94617f5ca20bfae5085fd72442feb90837f5c840bfae4185fd72042feb8ea97f5c750bfae3a05fd71cc2feb8ccb7f5c654bfae3285fd71902feb8c617f5c620bfae3085fd71196feb88a97f5c450bfae2205fd710c2feb88417f5c341bfae12a5fd70946feb84837f5c231bfae020dfd700c6fe3b4a97f1da51bf8ecaa5fc76546fe3ae837f1d641bf8eb18dfc75506fe3aa637f1d441bf8ea18dfc74cc2fe3a6217f1d231bf8e8b2dfc74546fe3a2637f1d130bf8e8905fc74442fe3a0637f1cf10bf8e6a8dfc73506fe39a817f1cd10bf8e5a0dfc72d02fe396617f1cb10bf8e520dfc728c6fe392837f1c940bf8e4985fc72442fe390837f1c565bf8e2aa5fc71502fe38a617f1c520bf8e1a0dfc70906fe384637f1c141bf8e098dfc70106fe38063fcdc110fe621087f305443f981a21fcc0910fe408887f105443f881a21fc40910fe008887eb20883ed98461f5ccb10fae64887d7318c7ea99221eed0240f6e8320fb674c43daba621ded4250eeea328f3f549533fb2ccb9f59465bf4e120dfa70196fd380a97e9c051bf4e018df970906fcb80cb7e5c054bf2e028df9700c6fb38ca17d9c640bece3185f671882fb388cb7d9c454bece2285f671102fb388617d9c420bece2085f571942fab8c817d5c630beae3105f571842fab88cb7d5c454beae2285f571102fab88617d5c420bdce428dee72142f7390817b9c830bdae428ded72142f6b90817b5c830bbce7a0dde73146ef398a1779cc40bbae7a0ddd73146eeb98a1775cc40b7ce9885be74196df3a0a36f9d050b7ce818dbe740c2df3a0416f5d310b7ae832dbd74146deba0a16f5d031b7ae8185bd74082bf3a8815f9d431afcea1857e75082beba8815f5d431afaea1857d750827f3b0a93f9d8519fcec284fd761527ebb0a33f5d850) else (if j<2 then (0xfd90d10fec85887f642443fb20883fd8c910fec6218ff614c43fb0a221fd84f10fec26887f612c43fb09221fd81310fec08887f603c43fb01a21fd80b10fec04887f575c43fabaa21fd5d310feae8887f573c43fab9a21fd5cb10feae4887f565c43fab2a21fd55310feaa8887f553c43faa9a21fd54b10feaa4887f543c43faa1a21fd50b10fea84887f541107fa99221fd45951fea2b887f515907fa8ac63fd45541fea2a98ff515443fa8a621fd45110fea2818ff513c43fa89a21fd44b10fea24887f504c43fa82221fd40f10fea06887f502c43fa81221fd1d310fe8e8887f473c43fa39a21fd1cb10fe8e4887f443c43fa21a21fd10b10fe884887f414c43fa0a221fd04f10fe826887f412c43fa09221f7cd730fbe6a987df34cc3ef9a463f7cd130fbe65087df32443ef99021f7cc631fbce7a0fde314c7eeb9e83f74d730fba6a987dd34cc3ee9a463f74d130fba64087dd310c7dfa34a9efd1954f7e8ba0fbf45d03dfa2a83efd1540f7e87a0fbf43d03dfa1a83efd0d40f7e85a07bf42503dfa0c83efd0640f7e8220fbf41103df3a621ef9d031f7c82a0fbd74c43deba063ef51954f7a8ba0fbd45d03dea2a83ef51540f7a87a07bd43507dea1a81ef50940f7a83207bd41107dea0881dfd5954efeaca8f7f54953bfa9aa3dfd4651efcea18f7e54553bf28aa3df5d431efaadaa77d56d47beab6a1df55954efaaca8f7d56543beaa6a1df55150efaa82a77d53d43bea9aa3df54d50efaa4a877d51146ffbb4a97fdda51bfeecaa5ff76546ffbae837fdd740bfeeb985ff75c42ffbac837fdd631bfeeaa0dff75502ffbaa637fdd530bfeea905ff75442ffba8837fdd431bfee9985ff74c42ffba4637fdd165bfee8a8dff744c6ffba2617fdd120bfee8885ff740c6ffb9e217fdcd51bfee6a0dff73502ffb9a217fdcb10bfee4a8dff72506ffb92817fdc930bfee4885ff71596ffb8aa97fdc540bfee2985ff71482ffb82cb7fdc154bfee0a8dff70506ffb82637f9db54bfceda8dfe76952ff3b4a37f9d954bfceca8dfe76152ff3b0a37f9d741bfceb20dfe758c6ff3aa837f9d531bfcea20dfe750c6ff3a6a37f9d350bfce9985fe74c42ff3a4cb7f9d251bfce9285fe748c6ff3a4617f9d220bfce9085fe744c6ff3a2617f9d120bfce8885fe74196ff3a0a97f9d051bfce8285fe74106ff3a0817f9d031bfce8185fe74082ff3a0217f9cf51bfce7a85fe73d06ff39e817f9cf10bfce728dfe73942ff39c837f9ce40bfce7105fe73842ff39a217f9cc51bfce6285fe73106ff398817f9cc30bfce6085fe72d06ff396817f9cb30bfce5885fe72906ff394817f9ca31bfce5185fe72842ff392837f9c940bfce4985fe72442ff390837f9c840bfce4185fe72042ff38ea97f9c750bfce3a05fe71cc2ff38ccb7f9c654bfce3285fe7) else (0x18e08bf545c622cb115988a6c450f226b1126288b6441921de10e0c86c1432c2184d0b548541426321175083083b841b520c050566824a40f520629025480b840279ffe0ff547f2f3f5e9f89cfb227d043e449ee88f5647a013c9f1e2e8f0a277e83b8e1da18ebce75483a6f9d1b4e75472e739241c6c8e214707437f39bd68dd1c6dc236b59b3e4d8906ba035a01aa84d43a697534789a16ccfc06765337519974cb8e651f325219110c7da638d317b989f0c43861a130a098318c03c5f7f2f7917994bbe65d782e8797208b8205ba72d9f16b0cb4d85a152ccd164c4b19058322bc095b40ac6255ad2a99152dca89c53d329b514c04a530521428cc944c0a18e505e27ff13e0c9dda4e692704936389a4a4cbc262e12ff097144b33256e12a14944a49c524b7123a890de47f423af11b8c8cd045db22bd9146c8988446d221410f8c873c4362219310b848538423320e5105f0814e40351ff80fe407e2a3eb51f338f7f87b183d2c1e5d0f16878063b911d940eb2075063a3e1cf38e5d4721838b51c380de6c6e0a36931b108d6506a7a34e61a4c0d10467e6339c19a70c99c63d8316818768c1c85fb82f73176e8b8f85b862d6316740b07056c42a8d15000a614516027db138309a984c8c25e612c309450487e23d611b208bc84428214810740822040501f530f67879503bb21d5e0e7f07278387c1bc30da406ba034da19e90cb7063cc30f017fd0bce85cf42dba16620af38561c2a2a14ac0a1884ed826ac12f6093d8480022b010f8084c040741eb40efa074d0387c1a940cea0645030a816aa0ada053d02694128a08e5044281ec00e6a06d50328815cc09de0486020580cd80576025b00f900624024000c0003000003ff3b2a9ff9d165ffcacaa7fe46553febb2a9ff5d165ffae0b2ffd65d07feb2e81ff59541ffacaa07fd654c3feb2a41ff59510ffac9a8ffd64d43feb22a3ff59150ffac6a87fd62543feb0aa1ff55a54ffaacaa7fd54443fea9261ff54910ffaa2a07fd51483fea32a9ff50550ff681207fb40503fd98461fecc130ff621087fb10443fd82a81fec1530ff60a907fb05443fd82241fec0d10ff604887fa70907fd38063fe81210ff408887f970907fcb8063fe50040ff260187f910043fc832a1fe41540ff20a987f905483fc82a21fe41220ff208907f903843fc81a21fe40a10ff204887f804443fbbae21fddd510feee9887f774443fbb9e21fddcd10feee5887f772443fbb8221fdd0f10fee86887f742c43fba1221fdd0641fee82a0ff732c43fb99221fdc5a51fee2ca8ff715c43fb8ac83fdc5631fee2aa0ff7154c7fb8aa21fdc5310fee28887f7140c7fb89e21fdc4d10fee25887f712443fb3a621fd9d110fece7887f673443fb39621fd9c910feca9887f654443fb29e21fd94d10feca5887f652443fb21e21))) else (if j<5 then (if j<4 then (0x141d0c85c2a12080381809032100682001c4b218ec74381b8c050240e86c30170883c1c0d0602c12084220d04c07434180b0441e0d060240c8401a08007078301608038120601a0802002c3a190b85424100703014090300c00692c863b1d0e06e301409c4a240e86c30170883c1c0d0602c12085c3a1a0c058220f0683014090300c00687830160803812060180400511c86410f8742e154281006022c863d1b87c2e0f04214080301161e0c058200e048190a0401000b2390c821f0e85c2a0401808a218f46e1f0b83c100401808a0f0602c10070240c0401000aa18e50a62848341cfa0b3503f681053fda9fa24faba7c313d799e6d4f0ee77a53b4e9d6e4e96273a939629c73ce18e7007376d9b794d94e6b9f35429a63cd13267a3337199844caa2649131e898b24c3ee6113302097dbcbd5e5def2e8e97174b6aa5a292ccf96454b03e575f2b46956a4a91e5375292d944bca0724ee9270b933f498564aff251f925fc917e47ed23969196c8b3644a521e090ae4833e40851f9a8f79479723c2f1d788e684715637011b208d6046982339519468c65c618a2fbd17908b93c5ab22c6315a48a82c51e227d7135e896d4493623b711608877441ce20270fa18797c3aae1c730db586b8433d619610c1185c242bde14d509e684acc2356106d07c483a041b820cdd05cf82a5c128e086303a4819940a4e043101708071c0111ff4afefd7f2abf721fa76fc9c7dfebed31f536fa0e7cb33e245efe4f7387b3f3d735ea38f48679ef3cd8de5bef25278e73c4bde144f02777d63bd0dddb4ee7177043b67dda7eecd6763b3b059d77eeb4d75693a9a5d3dce98574853a285d04ce7c673aa39bd1ccf2e61072cab9469c974e41271ddb8db5c5e4e2ad713438725c266e0827003b7dc5be10deba6f1fb75cdba26dcb36e20b6f19b6a8dad06d2636721b252d88a6c1e35f95af40d7496b7035a6dacacd5f66ad8b53b9a856d395697234939a35ed122684633f919f08cf36676b339d99c2ccdd166bd334d599aacc75660ab2f419674caa4650bb25519122c80463c931bf18d5cc63362bcb138d88d0c41a61cfb0c918576c24960f4b06258252c0c96034b00257f64bf525f7dafa6d7c64bdd25eb92f4497952bc405dfdaece17532ba545cfa2e5e57220b8cb5c312df0d6e90b6cd5b36ad7c96aa6b4d85a212ced56686b28058ec2c57561d6b05e57e8abced5d38ae0f56ca2b465593cabff55b02ab7154b0a9ef54c32a4515144a83053e829dc14deaa67a5316296e94a36a47c51fc28d1d4574a21b50cba844d411ea00b4fc3a7ba13cc89de94ed22751139b69c454de526c89353c9a354cd8a658d31e298884c06a5e012dc296664aeca559d29ea94834a0424ea1269092bb4924a478122dc910e4849a40851f3a8f34476a239ad1c168dab46aa23389) else (0x1c0903010040028863d1b87c2e0f040100602288e432087c3a170a8100602286830170a8502402810060228984b250d0602e150a0480401808c259087a3a1b8bc54271207834170b04c200f0602c12084320d00b8d0602e150a048050200c04802c8e432087c3a170aa18080301200c218f46e1f0b83c10860200c04803096431d8e86e301409c481d0d8602e11078381a0c05824108641a0182590c7a3a1c0dc602a13894481f0d8602e130803c180b0482161a0c05c2a140900a0401808a2390c821f0e85c2a0401808a218f46e1f0b83c100401808a2590c763a1c0dc602813894481d0d8602e11078381a0c0582410b87834180b048200e060240d0401c0800707834170b048200e06028120601800d0f06830160903c1c0c050240c03001a1e0d0602c120803816090300e0200346830170a85024028100602288e432087c3a170a8100602283c180b0401c09030100400283a190b85424100703014090300c00687434180b0441e0d06028120601800d0f0602c10070240c0300800a0f0682e160903c1c0b050200c03001a1e0d0602c12080381809034100702001c1e0d0602c1208038180a048180600343c1a0c05824100703014090300c00687834180b048200e060240c0380800d0f0683016090401c0c050240c03001a34180b85428120140803011447219043e1d0b854080301141e0c058200e04818080200141d0c85c2a1208038180a048180600343a1a0c058220f0683014090300c00687830160803812060180400510c7a370f85c1e0843810060240981e0c058200e04818080240800b0e8642e15090401c0c048180681001a1d0d0602c110783418090300d020034863d1b87c2e0f040100602283c180b0401c09030100400283a190b85424100703014090300c00687434180b0441e0d06028120601800d26904803e1e8b85a2b1507432170b05428130803d2218f46e1f0b83c100401808a0f0602c10070240c0401000a0e8642e15090401c0c050240c03001a472210c84411a0c4602f170843e1e0e86c34190c05c2c1554863d1b87c2e0f040100602283c180b0401c09030100400283a190b85424100703014090300c00692c843d1d0dc5e2a138903c1a0b85826100783016090441a07005c6830170a8502402810060228863d1b87c2e0f040100602283c180b0401c090301004002896431d8e87037180a04e251207436180b8441e0e068301609042e1d0d0602c1107834180a048180600343c180b0401c090300c02002896431e8e86e301509c481f0d8602e130803c180b048220d03802e34180b854281201408030114431e8dc3e1707820080301141e0c058200e04818080200144b218ec74381b8c05027128903a1b0c05c220f07034180b0482170e86830160883c1a0c050240c03001a1e0c058200e048180601)) else (if j<6 then (0x8e04a160a8401e0c05824108641a00d1c0dc4a240c05c1c0d0602c12084320d0078b83a170aa1d0c858240e0450902e0f0421d0c858240e0450d0602e43a190b0481c089180a848874321609038112410e85c2a8441a0871b85c1e084220d0438dc2e0f0421106821c861f0ba110682187a1f07a110682186e15078210883410e370b834108441a0871d8a02c950883c1c0d8340e0058dc48164a83c16090441a07002c6e240ba541e0b048208208d06230178b9429f4f275369a4ca612e964ac1e0d058240e04b90c481f4e86c30174b256090381183d1505d2a130803c71e0a42c95090401d0681c00a1c8982c95090301507834120701801a38128592a10060260d038014371205d2a0d058241040dc48170723416090441a07002c7a240fa74261007a391b0481c08c1e8a9501709a44200f47234a1e0a42c12488411e0e46c1a07003070250c0391a0c04c1a0700282a1348830168a43a1102485424910622c148783212068180181a06831160a43c19090340c00b0b83c120843c19090340c00a0b83c120843a1102385c1e090421d08811c2e1348830168a43a1102485824910622c148783212068180181a07031160a43c19090340c00b0c04012878321206818012150782410874220471b8c05427128913e9b4c25d269047a3116894441e0d058240e04b90c481f0d8602e934823d188b44a22090381203812858208f0622c12888340e0060e04a184b838188b04a220d03801838128612e1047828128883c1a090380c00f0a8411c0c450250c8340121607a38168a042190680242e0e05a28108641a0080b0411c0c450250c834012180703114094320d0040541e8e05a28108641a0090b834168a0421906802096431e8e87037180a84e251207c36180b84c200f0602c12080300c00c87834170b0481e0e05828100601800d0f0683016090401c0c04819080341000e0f0683016090401c0c050240c03001a1e0d0602c120803818090300d0200358ec460ad162ae508813a1c4c8612a060180101a8c85e2b148940c8401a080059207c3c1a8ac5222100782812080380c030020451c8c84c220e0682812060290e064200d0200453a990c25424100703014090300c00687830160803812060180400507434180b0441e0d06028120601800d26914783a190a44e1e0d868240f07030160a43c19090340c016228f87832158a43c1c0d048200e060290f064240d03005096431d8e87037180a04e251207436180b8441e0e068301609042e4519088381a0a048180a43c19090340c00f0e8642e15090401c0c050240c03001a4b208f474381b8b85427128903a190b8582a130803c180b048217259087a3a1b8bc54271207834170b04c200f0602c12088340e00b92c863d1d0dc602a138903e1b0c05c26100783016090441a07005c3c180b04) else (0x23d1b0a846200f87436180b8502610079e481a888401e0e86830160a048200e8340e00811464220e06832180b050240c0541e0d0481c060090803c1c0c05c2c1408030130681c00d1a0c05c2a140900a0401808a218dc3e1707820080301121e0c058200e0481808020014431b8c0481d0d8602e11078381a0c0582410807434180b0441e0d06028120601800d0f0602c10070240c0300800a0f0682e160903c1c0b050200c03001a4c1e8d054280f83c080301144c1a0a850200f0401d060200c0500348e411e8d05c2a1087c3c1d0c85c2c150a04c200f488e341087c3c1d0c85c2c150a048200e8340e0088f4541f0b84c200f0703016090441a07003c7a371507c2e130803c180b048220903811e1e0b048200e060240d0401c080060f46e2a1207c2e130803c180b04820d0f05824100703014090300c0058f46e2a1207c2e130803c1c0d0602c12083c3c16090401c0d06028120601800c0f058241007030120601c040058782c1208038180a0481806002c7c2b1006028100783818098340e0068f46e1f0b83c10040180890f058200e04818080200123d1b8a8481d0a84c200f0602c1208343a15090401c0c050240c0300161e0b0481e0e05828100601800b220c4421b0d0642e160a850260c05a1d08814088311086c34190b8582a1409030148783212068180263f160843a1a09848220f07034180a43c19090340c0131d09c36170983c180b05024108783212068180223a0d85c260f0602c1208438120702409c1a0b0481c0c050240c0401c0902003474270d85c260f0602c120843a110268682c120703014090300d02002c74270d85c260f0602c120843a110268682c120703014090300d02002c341609038180a04818060100161a0b0481c0c050240c0340800b0e06028100602c140943c19090340c00e1d09c32150983c180b048210e84409a190a8481c0c050240c0340800b0d058220d06028120601a040058682c120702c14080300d02002c9643180a8481f0b8100602289630150904018080260c040180a00690c601f0e86c30170b0542810060260d0380203d1507c30130803c1c0d060260d03801c4b180b85428124140803011443208c03e1d0d8602e160ac1207023430160803818090341007020016180b858200e06028120601800b0c058200e06028120601800a0c058200e060240c0380800a0c05c2c1007030140904018060030602e150a048050200c04490c821f0e85c2a040180890c058200e0481808020012170a8401c0c050240c030014180b03c1a0c050240c030014180b0401c090300c020024842f0f06830160a850200c04a19068038841e0e86830170b0550d0401c090068e030170803c18090421a080381200d1c0dc4a240c05c2c100783016090421906804070250c05c200e0602c12084320d006)))) else (if j<10 then (if j<8 then (0xc1609040e170b0401c0c05025100601800b1b8902e0d058241038602c0f0703014094401806002c3016080381609440180701001630170a850244fa5d1e880281006023486410f8742e1547a2008030116370b83c10040180870c058200e04a200c0401000a1b8902e150782c1208202e1508038180a04a200c030016371205c1e0d058241040602c0f0683014094401806002c30160803812880300c0200282e1607838160a040180600282c1508238188a04a190680282c1007a38180b45024108641a00c0c05c1c0c05a2812084320d005858208e06228128641a0090c038188a04a190680202c150803d1c0c05a2812084320d0068602e0e06830168a048210c8340184c259288e43208d0602e150a048850200c048130964a218f46e34180b8542812214080301204c259286830170a8502403214080301400f2612c9434180b85428120140803011a472210c84411a0c05c210f8783a1b0d06430170b0550e8642c1207026496431e8e87037180a8481f0d8602e130803c180b048210e8642c120702689447219046c351a0cc6431180bc5c8743216090381264d25928863d1b8d86630168ac5427128910e8642c120702549c4a1a8c85e2b148940c858200e0500388e432087c3a170aa1408030116431e8dc3e17078210a0401808b208d06230178b854241087c3c1d0d86832180b8582a8441a0961a0c4602e1087c3a1b0c85c2b064200d0500409834160a850210f8742611078360c8401a0a00892c602a138903e1b0b84c1e0b044190803414011208d0602e0f8742e150200c04592c6e30150903e1707820080301184b1b8c05427128903e1b0c05c2610078301609042110682549637180a84e251207c36180b84c200f0602c12084220d04a90c6c33180b85424118803e1c0d8602e8441a0911a8c85e2e110803c1c0d0602d064200d0500409a3d1b0b4562a1409046200f850261007a110682486a2b148a044200f050241007419080341401019098441c0d050240c054180803414060078ac4a241007030140803013064200d05003c9637170a84e251207432170b0542610078301609042110682589637180a04e251207436180b8441e0e068301609042110682588634180b83e170200c0448d0602e1007830168301006028018471a0843e1e0e8683016098482210078381b0681c013218c03e1e0d8602e16098401e0c05824110681c0121a0c05c2a140920a0401808a218dc601f0d8602e130803c180b04822090381221e0d0602c12080381809034100702001c431b8c0481f0e86c30170b054261007830160904241e0d0602c15090401c0c050240c03001c431b8c0481f0e86c3017098401e0c0582410807834180b048200e06028120601800d0f0683016090401c0c048180701001a1e0d0602c1208038180a048180600349) else (if j<9 then (0x8c050240e85c1e0d04211068234861f4e85d2a04018088210793a184b8592b060200c050030842f0e86830164a84c24110803c1c0d8340e0089085e1e0d05c2c95098401e0c05824110681c011208d0602e140913e9d4ba560a0401808e218dc5c1f0d8602e964a84c200f0602c12088240e04987834180b25424100703012068200e04003c8637180903a1b0c05d2c95098401e0c0582410887434180b25424100703014090300c00707832180b254241007030120601c0400707834170b25424100703014090300c00710c7a301507436180ba592a14098401e71085e1d0d0602c950a048200e8340e0071085e1e0c8602c950a048180a83c1a090380c011210bc3c1a0b8592a1408030130681c00e1a0c05c281227d3a974a8140803011a410e85c2a04018087218dc3e174a83c100401808a0f0602c95080381206020080059046e2e1207432170b054261007830160904201d0c85c2a1208038180a048180600348637180903a1b0c05d2c950883c1c0d0602c1208483a1a0c0592a1107834180a048180600383c180b254200e04818060100161e0d05c2c950903c1c0b050200c03001c3d0fa741e8d0200c0440f03c9d0823c1c8d83010060280183d152a03a1509a44200f47234b1e0a43a1509244208f072360d03801a3c148782e12078391a0c05824110681c00f1e8dc501f0b84c200f47234180b04822090381221e0b048200e4683012068200e0400347a37150903a17098401e8e468301609041e1d0b048200e4683014090300c0060782c11080391a0c04818070100181e0b0481e0e4683014090300c0060f0521e0c0481e0e46830130681c00d1e8dc3e1707a34100401808a0f058200e468240c0401000a1e8dc54240e854261007a391a0c058241078742a12080391a0c050240c0300181d0b0441e0d06028120601800b0f058240f07234160a04018060030321509a44180b4521d088128321509244188b0521e0c8481a06006868220d0622c148783212068180181a0b8481e0b050241087832120681801c190b84c1e0c05824108742204b0c858240e060240c0340800a0d85c220f0602c120843a110258682c1107030120601a040050682c120702c120601a0400506426910602d14874220490c849220c458290f064240d030030341107031160a43c19090340c00c0d0602410058281287832120681801a190a84c1e0c05824108742204b0c854240e060240c0340800a0d058220d060240c0340800a0d058240e058200c0340800a2187c2e8f4401006022070184b8411e0944418080301400c1c0942e150823c188b04a220d03801a38128612e0f0683116094441a0700346e30170a850244fa5d1e888281006023886411207c3a1b0c05c2c1549a411e8c45a25110481c0940c058200e0602510068200e0400306e240a83) else (0xa170a8100602209834150a0401e0803a0c040180a0069346c2d158a852281389448231007c28130803c0803012835158a450221007828120803a0c040180a0080c8441c0d050240c83010060240c00d1b8902e0f04010060220822e0e8642e160aa1d0c858240e0468dc48170782c120843a190b0481c08d1a0c4602f1721d0c858240e04592c602a1389448874321609038118411707432170b05508834114410e8642e1583210068280143b0e8441e0d8321006828014370b83c16088321006828014371205c1e0b0482108834114371205c1e0b0482108834114431807c36180ba11068224841e0d0602d064200d0500287a2a0f84c200f4220d0448f03c120803a0c8401a0a0050e434120602a0c0401a0a03002c70180803013064200d0500286e240a83c1609042110682286e240b83416090421106822876280e858220f070360d038016371205c2c0f05824110681c00b1b8902e0f05824103930964a2390c82361a8d06632188c05e2e83c1a0b0481c0952590c602a1389448231007c381b0c05e090381223d1507c2e130803c71e0a43c16090401d0681c00a1c8983416090301507834120701801a38128602e1608030130681c00b1b8902e0d058241038dc48170783816090441a07002c963d180a84e251208c401f0a04c200f8240e04890c7a301507c3a1b0c05c28130803cd210bc3c1a0c05828120803a0d03801a3812860200e060260d038014371205c1e0b048210f064240d03003496301509448230e06c28130602d0e0481c0902890c601f0d8602e1409830168742204d210bc3c1a0c0582812060290f064240d03004078290f0682410070301487832120681801e3812860200c04a1e0c8481a06006130964a218f46e36198c05a2b1509c4a2483c1a0b0481c095218d06230178b85424118803e1c0d8602f0481c092210bc3c1a0c0582810060260d03801a3c1487830120803818098340e0060e44c1a0c048200c050260f068240e03003c984b250d4642f158a44a0682c100702401e34188c05c2210078381a0c0590d0401c0900812c602a13890401c0c050200c04a1a0803812011218c03e1e0d8602e160a04018094320d0078f4541f0c04c200f07030128641a00d2390c8234180b85428122140803011a431e8dc6830170a850244281006023494472190468301707c3a170aa1d0c858240e048928863d1b8c054240f85c1e0843a190b0481c0912511c86411b0d0602e43a190b0481c08e2510c7a371b0c0542443a190b0481c08e2390c821f0e85c2a850200c04590c7a370f85c1e084281006022c9641170a8481f0e85c2a8441a08c258dc5c2a1207c2e0f042110682309637180a0481f0b83c108441a08c2590c5c2a1207c2e8441a08a258f460281207c1e8441a08a258dc5c2a120742e15078210883411a4b1b))) else (if j<12 then (if j<11 then (0x83a120803c1c0d832100682801a3b140742c11078381b0681c00b1e8aa4817098401e0e06c321709841a3c148782c12088401e0e06c1a070034340e0602c15098340d0300287c2b0e06c351808038180b054250f064240d030048340e0582a110681a060048dc48170783416090410411e8b8541d0c85c2c150a04c200f346e240b83c1609040e411707432170b0547260d0582a140843e1d098441e0d832100682802235158a450221007828120803a0c8401a0a00811c68210f8783a1a0c0582612088401e0e06c1a07004c86309207c3a1b0c05c1f0c85c261069206a22100783a1a0c05828120803a0d0380201a8b0481c0b054220d0340c00b1b8902e0f0682c120820822e0e8642e160aa1d0c858240e0468d06230178b8421f0f074361a0c8602e160aa1d0c858240e04b1045c1d0c85c2c154220d0451043a190b8560c8401a0a00510c601f0e86c30170b05508834118420f07434180b8582b064200d050034822e1507432170b05428130803cc208b83a190b8582a14090401d0681c00e218c0541f0e86c30170b05428130803ce210bc3c1a0c0582a14090401d0681c00e208b83a190b8582a140903014878321206818022421787834180b0542812060290f064240d0300446e240b8541e0b0482080b0421c0c850260d03801237120541e0b0482070a8421c0c850260d038012371205c2c0f05824110681c00b1b8902e0d058241038dc48170782c12081c6e240b83c16090441a0700286e240b8341609040e4a239108642208d86a34198c86230178b90e8642c120702546831180bc5c2a120843e1e0e86c34190c05c2c154220d04a8d06230170843e1d0d8642e158321006828020431b0d06630178b85424118803e1c0d8602e8441a0931a8c85e2e110803c1c0d0602d064200d0500408e341087c3c1d0c85c2c150a048200e8340e0089246c2a118803e1e0e86c30170a04c200f3c9035110803c1d0d0602c14090401d0681c010228c8441c0d06430160a048180a43c19090340c0120b858210e06428130681c00a1b8902e150782c1208202e1508438190a04c1a0700286830170a85024428100602289630170a8502442810060228821d0b8540803010e4b180a8481f078100602246e17078200803010e371205c1a0b0482108834114411707432170b05408030114371205c1e0b0482008030114371205c1a0b0482072612c9447219046830170a8502442810060240984b2510c7a371a0c05c2a140910a040180902612c9434180b85428120190a040180a007930964a2390c82361a8d06632188c05e2e43a190a040180952692c94431e8dc6c33180b4562a138944887432140803012a4c259286a32178ac522503214080301400f1a0c05c200f0602d060200c0500306a32178b844200f07034180b4180803014010208b83) else (0xa0d2642c120703016090300d02003096301509c481f0d85c260f058220c8401a0a0088ac4a200e0602810060260c8401a0a00710c601f0f06c30170b04c200f0602c12088340e0090803c1c0c0582810060260d0380183d1507c2e130803c1c0c05824110681c00f1f0ac40180a0401c0c04c1a07003074270d85c260f0602c14090421e0c8481a06008870301408030140943c19090340c00d2692d9435190c05e2d150a44e240321508034140126612d9435190bc5629128190a8401a0a0078d4643017ab8441f0f06c34170b41908034140111a8c8602f57088401e0e068301683210068280224d1a8b45429540883e1e098481e0e8321006828024355a0ac542954088401e0a048200e8321006828024321689c441b0d04c240b83210068240c00f192c44e220e0682812064190803412060079206a220f8793a1a0b85826120803c1d0681c011240d444200f8793a1a0c05828120803a0d0380224519088361a4c85c2c1309030160a43c19090340c013228c8441c0d86932180b050240c0521e0c8481a060099045c240e8642e160a84c200f0602c12083c44a10f068281309244200e060290f064240d0300489a4b2510c7a3a1c0dc6c33180b4562a138944887432160903812e4b180a84e240f86c2e130782c11064200d05004496301509c4a240f86c3017098401e0c05824108441a094258c05427128903e1b0c05c2610078301609042110682508636198c05c2a1389448231007c381b0c05d088341264d1b0b4562a1409c4a24118803e14098401e8441a093180ac4a241007030140803013064200d05004086300f87836180b85826100783016090441a070048401e0e0602e160a04018098340e00690c60240e86c301788c3a1a0c058241070f4541f0b84c200f0703016090441a07003c7c2b1007c30140803c1c0c04c1a07003874270d85c260f0602c14090421e0c8481a0600887036180a040180b050250f064240d03003c3c1a0c05824100703014090300c00687834180b048200e06028120601800d0f05824100703014090300c0058782c1208038180a0481806002c341609038180a04818068100161a0b0481c0c050240c0340800b1b8902c950782c12088340e0058e04a164a84018098340e0050dc48170723416090441a07002c70250c0391a0c04c1a0700282e0f048210f064240d030028301004a1e0c8481a060048f052164a849220f072360d0380183c148592a12488401e0e46c1a0700342c124882c14878321206818016164a849220c058290f064240d0300346e240b2541e0b048220d03801638128592a100783016090441a0700346e240b8391a0b048220d03801638128602e0e4683016090441a0700342e0f048210f064240d03002830170803c120843c19090340c00c1d874220f06c19080341400a1e07)) else (if j<13 then (0x6028120803c1c0c0481806003c341609038180a04818068100161c0d060281208030160a04a1c0c8401a0400805d2a100703014090300c0050dc2e0f058220c8401a0a0050e03010060260c8401a0a0050dc48170b03c16090441a07002c70250c058200c04c1a0700286e240b83c1c0b048220d0380163812860200e060260d038014371205c1e0b048210f064240d03003470250c040180943c19090340c00c0c05c2c1007838180b05024100601800e210bc3c1a0b8592a13090401e0e8340e0079085e1e0d0602e164a85024100741a07003c842f0f0682e164a84c240c058290f064240d030048842f0f06830170b2542812060290f064240d0300488237170903a190b8582a130803c180b048210208b83a190b8582a38f0521e0d0481e0e46830160a43c19090340c0111e0a43c9d0d048200f07234180a43c19090340c0121b8902e0f058241087432160903811a4b180a84e251207c36180b84c200f0602c120843a190b0481c0971b85c1e0b04419080341400a1b8902e0f05824108441a08a1b8902e0f05824108441a08a218c03e1b0c05c2610078301609042110682407a2a0f85c26100783016090421106823870180b8401e0c048220c8401a0a0068dc48170b03c16090441a07002c70250c05c2c100783016090441a0700386e240b83e1a0b0482081b8902e0f0702c12088340e0058e04a180b8401c0c05824110681c00d1b8902e0f058241087832120681801a38128602e1007830120843c19090340c00f210bc3c1a0b8592a130803c180b048220d038022421787834180b8592a1408030130681c00f1e0a43c170903c1c8d0602c12088340e0078f0521e4e8602410078391a0c04c1a07003c34170903c160a048210f064240d03003834990c048200c058281287832120681801e420f27434170b2560c8401a0a0061083c9d0d0602e164ac19080341400d1e0793a12078391b064200d050030781e4e848200f072360c8401a0a006868249105a1e0c034120600506932124883016878300d048180183c148782c124883c1c8d8340e0060f0521e4e85824910803c1c8d8340e0070682c124882c148783212068180181a4c85824910602c1487832120681801c37120541e0b0482070d264240e0602c1487832120681801a371205c1a0b048207210bc3c1a0b8592a130803c180b048220d038022421787834180b8592a1408030130681c00f1e0a43c170903c1c8d0602c12088340e0078f0521e4e8602410078391a0c04c1a07003c34170903c160a048210f064240d03003834990c048200c058281287832120681801e1e0d05c2c95090401c0c050240c03001c1e4e86932180b8592a1208038180a048180600443c160903c1c8d06028120601800c0f2742c120803c1c8d06028120601800e0d058240e058240c0340800) else (0xd0602e43a190b0481c089251046831180bc5c9d4ba560b0481c08e1a0c05c28122140803011234180b83a170aa1d0c858240e0461288234188c05e2e42c1207022c984b25104683017416090381164e2612c942f148940d058200e0480349a4b651046831180bc5c2a124762f1542a110682499434188c05c2912c762f1503215080341401025b2886361a0cc602e150923f1742a110682419435190bc5c2912c7a3116032150803414010263286a2f158a450258f4421c0642a1006828022ca190bc522612c6a250c850190a0401a0a03004496ca180bc5629128923110848190a8401a0a00890d8234180b83e1742c1207022c84c11a0c05c1e0c0580c858240e05003886c11b0cc61240f85d0b0481c08c213046a3217878301603216090381400e1e2ec6a2b14878200e03216090381400e19068240c438190a0481c0903003070b7158943010048190b0481c0a0069288234180b850248ec5e2a850200c0471286830170a048850200c0450c05eae1007838180b85a21098321006828020220d0502411870320c8401a090300344e1c0d86a301409440180b84c1908034120600889548200e0602f16080260c8401a0a007095481c0c050200c850260c0401a0a03003c8234188c05e2e0e85c2a858240e0468803c1c0c25c2c1004c1a090381400d0e8642e15090401c0c050240c03001a411707432170b0540c0300141d0b0441e0d06028120601800b1d8a03a11078381a0601800a0b8581e0e05828100601800a1b8902e0f05824100601800a0f0683016090401c0c04819080341000e0f048200e060240c8401a08005868240e0602812060200d05010018180b0401c0c04819080341000b0d058240e06028120601c040058602c100703014090300c0050602c1007030120601a040050dc48170b03c16090421906802c6e240b8341609042190680283c1a0b8592a1208038180a0481806003886300fa7436990c05d2a140803012060180101b8902e0f058241038dc48170682c12081c32170b05424100703014090300c0068441e0e0683014090300c00505c2c0f0702c14090401806002c6a32178ac522503216080381000c1a8c85e2210078381a0c0580c8401a080078d45629110803c14090401c064200d04003c64261107034140903014060200d0501001e2f158a44a200e0602810060240c8401a0800807834180b048200e060240c0380800d228c8441c0d06430160a048180a8381a08038080120f05824100703014090300c0058f856200f0)))))
def genIndex9 (j : Nat) : Nat := if 6 ≤ j then 0 else (if j<3 then (if j<1 then (0x30413b6255f000186f8c0fbe000218ce0cc9c04be000f0005afcfc00023f7013a40f40426074156997f800182f7e000508a102d2c326e16bf00078003c000008af00010557c001e000c04b78003c000424b75c648e7e06bf2a07103cf054fc00101dcf00042f8e60f542e1d21048607420ca0f4c4b3c9051168fe000f000085e0c43de00040127800297016bf4f00064fc0c815710ff00078003c001e00055de98d7600bfe000c1cd32dd7c00061fff00078002c03963dc39b3307e5816a231161ee981f962d4c01045fff8002056de000004bca1000443e82ee194406abc000e95ef0007800294a441c3212378003c00102a6c1f8b80ee072d3216f000780018687e000f00078003a7c98063a0b878000174be000f00078002c6638821b1ebf8003c001e000f00078003c001e0dff00010406c5c5ebac519078233c001e362b0f20c5afc001e000f000009b22481e000f00010e4041fbc0fa201978003443b7b92f00078003c001c418d12c209b7c0013406d12bf8003c000e2e3f00078003c001e000489d14bc445a5e000f00038aeb869853f9a0e3690704062a323514c78002d615a24a489e18814a72be00095f0d102d8247e00035df70e1fc001e00065fbf800206ac43a345cc3c01d85f313bb8107fa8188309e000f00078001041bc403f000382f4c7a3e000f000682f10377cb9fe9df0cf8c106b6050a0e978002c541e00041648ce8903d33b67f00078003c000140235bdb8af7c000609f218130b03c0010aaf65c5588d2419842fa41b2a8c3f220de0002002883ac45efe000204cf8383c001e000f00078003c000f1acf000780012779e00010d4f2df3c001e000f0006cc2bc001e000fa0b780036747e000f00078003007a6098f00078003c001e000f0007800294fd829071b578002e2a65000000a43000214c030200d0216143000818502021c0020a0811a0c802040222502600021300043090014383044c0840a08fa500203840210b9a08140900c248010a08c96101841310180002c68200000c18208184b6060030634002030c0003c0a34000020040504208900e20f8c02080001600185082c101241cc8702040000008280201c0000e281860414184183c0021c2c28b0200009001450d0a08385051c19e3438680002c804020009f0e14085122c0820034085004c480040040b0a00080564898006082030620189004c008060c6031c181800e04006001030002083980c440020808001001408706083000c0808434100800a000000c10009008c21034080801c3040000107810e0428b0604282027c0800014008041c3810014000081810802000000004000324418502040804600206002c08000082040024081040400c060000210042050000008021c106020000f04342000800080362428302041040e1418108240040644881) else (if j<2 then (0x3f00078003c0011bfcf000487bdc73c81bcf141d47a247450189f000109e9e220a23cf000685bdc837725290be88e9283b3cb7fa985802e24822615281ca7800062c1f195e1c184863024fc24ea07ab8173c00043885114e830bc78de000f0004ce84c1c9110a18c2f80018765e000f00032edce684837211fcf8003c001a201899eeb066e462c14e4209001d1e13e4b68a04068dbde6c2e04590b1e00380697b161c1df54fb41493e373c13df0be0c1b5406ff00028e3204efb186e02c68d4ec6ec32f0f000103dbd047e199418512ee3904b61ba7096f0677e68681c4e08ff8003d3cc032fd52cfadc006d082c1c0022c945d4c5e00061bbf0f2c50572072720b38c4e172cf25b115e387b625a29b35b152801a5c1256299b91b3907a830d6b31710b7800000d1e0000dc6c88c302d1e000f00078003c001a2b2e055f800287f780c035bc78000631be00031112ee27c0015309f00040153c000c04cd06978003c001813e4db838985059de000adf8f8001826481f36917f8003c00120d1f00078003c798cb973116f800243a1e000e4b222090c69b60125063588704293e000c11d289f18672c31439280af13c001e0fb91bed846a4462b1f125d190b17c0002baeb1b0c8c5e43d922a3b193b860fc001e0757085f800150624067f000747c0c58f6953c5e2c02bca769e000b1d4a6c08c37fd40b612951031a011e000d1b240761c28a6a56f0007800282cd82b3a024e8cabc001e000f000110108193a36359f7c04034416ab4ff0000828fd2c06008b97df4f5ca374e06530fd04f604045e00041ab84ce353cb939a60c46cc43a3af000c408c780024524a06cf00078000068d830cf00040a8bc00191ccb1aac02c543b5e00045d5e4b3bc001a3dbc062f8384d03de000200c78483c000404af0002c764573be000e8ddf8003c001512ef000720db47a6c3e9f00078001e7b5c3edf0005a54bc000018b40b4fcd17c001e000f00060c5bc001e0005909c47340075e233f00078003c001e000f00078003c0011215216b9893fc0018be2005078002060fe000c001781c30789e000a016f8003460361df75a41097787dde000a1fb082ffc0004329f00020ea2947773461880820f0c5d5e000f0007c83544a9e000f00010ab6c80de000f000704c50487e00071e29a0e6e83de000b19a78003c001e00080dcf8001c7e582c6f000284b3c001e000e14bd296bc0016378f00078000b6fe6393f0cf20f28c777e000f0005c839c2ca423d70e5e9057c000e103f00078003c0001046b1c278003c001e000f0002857bc001e000c5e9f8003d07be000f0007800141dbac0dd9b178003c000437aa9e610199507cb12cf00060cf04803e000f0003c8ebc001e000f00078001260be000f00000dc7c001e000f02322e4794cfc217a0d378001c3a98ae170000cc) else (0x7c001e000652da096bc000215dc0daf800182380bb1f000780008671e000f0007800254b9e00089fa98c97c001e00040fbc465fc001e000f00038a16e75fe000f0003cfef44f1e0008d97381a9e3db0b94d4aca0f4b8155826bd5c3f8000816f602af00078003c000919c720ec865363c970eff00070ec7c0009be1f93c29037676de00010e778000e395e00015fcb8971c187e00071acd88fba38aa31af0007a56de7614b88f00040398a81ca1a7f1e478003c001e000f0004ae8a151201c5f00078003c001429ff00078003c0002bd0f00058a0bc001e00005b278003c000119df00078000407cc337f00078003e397e0003064705ff61e9531fd005f2ea7c001e000f0002082a62f4609c01e4d8b56e1f5004ba16678003c001e000f00078003c001e000f1ec78003c001e000f0003828bc00040236563f8003c0012a47f00034969d6c7e000d8bf78000c661e00099fd202cdc20ee345c99e40988c5a2e3cff00078003c0007baaf000680bd183be000f00078003c0000182f0000a0e3c001e00069b8a025584fc682d6598101780413e27380b3c820e86596bb9f00078003c0018bc8f0004834262ffe000f882f800103434135cdfd94e4bc0004055d89f2cd73c001e00015c0f8003c00062147986f8003c001e000f000787a3c00043521112984dfc82e41de60ebe8cee844f93e880851ca42a411e000290a7800247d980572082489640391b18ea16cf8d13171be000f00050f57c000a294611768068a41fe000a16fa89bde3e80238d0d248ad041d9418df00078003c001216db048181cfc371e000f00028bd3c0010237d199f8001877ed20945b378003c001e0003021283770511e000f0007072a4103e000301ca3020e7f8b393b06278001a327e000f000445b04587e000a092e886604e201ddf00078003c001e000609b78003c001e000f0002affbc001e000d0eaf8003c0000236118e20ff2811e00913a00f842542b060d5598f680f3c000e26810d2b00d165d3739b441168120d781e00010675884d22dbd2f8f00078003c000a2a7f000304efc00180e331791290c0835abcbf00070c7d22bde000f00078e8590516958f000202265735e000f00078003d075e000e0b50078141b022f0f0004048bc0018029d1aa5cf2f0755a96650220cab3c001d28cf000509a6c082e0b0f000100dd67726b6208afd8643c001c321c05dd81c487fd517941caf8000461ac0b9f99ae07d040ed2bb2f000720cfc001e000602690d70a0c06b93c5997800147adc3bdf8912089806916286f000187f9c7e74bf5019ae080c471a02b900a8fb02e86bd934cf0007800352b55b86f00000ba3c001e000f0001100bc0010279216ef8003c001439cd1a14a0dee6c120210195c8f834269e000413ab2594c37a233660eb1058707719146f0006054127accc1))) else (if j<4 then (0xc0e0f0e2c45c1e1b7b97bf8003c000c829f00050fd7c001e000f000129296808c1411015f05da056ec08ee8f038997c0004bc2c1a84258f578793942165f8000e5a5081da8faf8003c001405168dc3ad81d6dc70e875b6c04668298b318f0005063fc001e00021298af93c001e000710428a39077240a57131f8001234c012f40f558683c001e000f0002079e96a8400379763ccb2d07721e6f969da0bc63a071ae1526d009bc000c16e109e1c510a373e000f00078003c001e000f0000056486118a71c57712e3bc000ab41605378003c0014197c133e8a76c3d7e000c89978002c1f9e000f0001485e6611b2ea009c780019064a235a12442d8445bdb1d158ec7c6bd07fe028f159d98843c00040ea8577f8003c0000834f00040f0d0347e00000b67903b40f7e00008ef7cbebc02d8379f00022dda453de000d065780004012838ab15878003c001e000f00078002165fe000d07750e024609e000f0007800041d38ba1140ff80028555a41f302b5039f23bfe000d1b64ae18c4ccbb34f0007adde02e7e0000172d01b8864da3c211ba1902626b7e00050a128448c39be000f0007800385ac61d3a0934475bc0013b56c0abf8003c0017bb724b4f800000b583c0a18c780038621e000f0000846d56bf9b2c75fe78003c0016381c1c97ceeac489e000f0003edb262e43130917dd200a463a7325f0007800092afaa3ac0103cf7fc000d399f1a4b8668b70be000f00078003c000e2eea139209b9a4afa241a90914fc941274b02c0c750b6b84196220203028bf1448e4b7d0dc47aeaa26f7ebc77066b064bc000b1c3f00014a3c4644a28db145a006fc450f198c5c7b8177c001f3033177a0d280380ebc1d0a0780032664c386f00078000c151e00070baf8001c1438113f000103e245d72011b8d1f8003a6e9e000e01c701f3c000cb03351aa0fabc00090f1f00078003c001e00038ccc0dffc000e116f00078003c0014019359a9005562e7e000607478001e697c03331fef800300fe732ef00048583c00152ca606f78000e7b8239d315ff8001855f21870078b8d0347d0733678d228bb3c23c3372e0bba0cbbc001117c41641507d478e12cd2078005f3c001e000990e78003c00113d4f0007800222c5e000f0007800346b593d940d79af97c000c0f3588a78003c000a33a81d2f8001e1efe000f000780018458c0470db33439f065ba3ef15dd08222e249e000e0f0cadb26689e000b117e0b2821e5e000e08822e562369e082d945f800122fa016248b180f93232da14df00078002f73302e9f00078003c001e000a173780034405b37060cc5c3ab025241adf00002df94339e000f000706cfc001e000ca0074ea841b643c1f00014bbcc19fe000f00006bb82603e00048da88a93c0000a46f0003cf07c001e00031adc048707618200e5240861) else (if j<5 then (0x821e6251f00050f940832c148558c78000010f22b8f00078001a5f3e000957104a77260d4240f0005cf1bc001e000f00078003c0012215109ef8003c03e226af00028d3fc001e00078edf8003c000d2c4f00070269c275e00065b8f8000800ff391a0ab78001072e83d9314ad0731c7e8282c0d99e87bbc2e4e25029fbe8795d7f5e00001c8f8002580960d4f00044a1462937121f05b08e8056bda2aeb09f8078984c0c154b02778000e3c3e000012d84e70c527e12a61fc00c6c0289c00661f308d0662abe2f5016c0467bc001e000f00018f3740c24bb38144a441de3dec0531179d0005d6ad71171124fc71bc001e000a99bf800104ec2174708a8004fc001e000f00078000c28de000f00016cb7c001e000f000780008204339f84ae78003456a423be8952c558d05571c7f4aff800147bfe00068f6384b8c5428207d16798e634196d28269815034da49be000c8cff8001c733e000b952d8eb245ffa0d9f00078002068e01f6f00060ac62601e000e06b0acfb6741e000f00078003c000e1fbf0004849106fda24df0007c967c001e000f00078001a45de000f00078003c001e000f00000b93c000736cf00028ab2e3576062699560d9fc00122d395fb68d47c001e000b13ef8003c000f3b7f00070370459bf2a320e382f3fc001e0006a0e525a2a2af0059204da0726e72c9b91f00078003c00152f6f00078003c001e000f00078003c001e000318aa829c467e33a70410586bbc00001e3020440e24c11be000c107780019740825675971003fc00143ba11d74cd3c63abe000f00034b53c001e000f00078001a2b1e00050edf8003c001e000f0007800204236bf8f00078003c001e000f00008307c000540d51c160e3c6786bbf5f000530331835e00050e7f8002023be0003054f8003c000eaf5f00078003c00052d5803bf8003c00060f790d6100b1001b6400c01fd103d810de00041194cbb946e111e5615daadc8c75fe000a8a58edadd061e000160a384e727f1e000a1b71aff5d496a1b2517684b7e006aebca520868afbc000b2b14184986d143f8d239ed9784bf8c767e000e03c280b8032bcb8991c282dcfc001e000f00000029d4a3e00030bd780028363e39bca08588a981fde000711cb0191080be000e586902e9076b215cd142730734502814af0007850e21fdcbd1d057708af06ea00f9f000684a2380be000e17e94d47c000c04f11b6c8e9fc001e000f00068f6945a1e000f00078001431501c250fc64c8e469d0291a1da5a9438129e000b12fd0a01c0b6006bf0007255a234bc0a4e9a0f800341ffe000b0a3fa09e6364ab6bf00050f8cc15ba1abb19f78002c7bd02e7f0001086c076de000a17f2c6cfc000230b259ef8003c001e000f0003c29542fc1334d11f98397c001c043f000407c085a8e3faa88c287cbc0016296) else (0xf0003cbf7c001e000c18282107c0010c1bf00074963c000406d10b8f8000a35ba303f00008747c00163f0f00078003c000eb79f00078003c00063a6f00020aac178ce287f00078000e6d7e000b06bf8003c0014b74b16278003c001b1eec8c5f8001e2a981089178f83bfc00101f1f00068f9fc0010306f00078c4ba3d5e0006878185e5975ae31ef00078000d2a84206604f20a28c3fb21a8f0006210ba6bb483fd1b378003c001a270705978003406de000204250c91d2c2e33da1f5aa557c001e00001d59cbf11724c164a9a6a8bdb46f720145071184321632c29c999cf8001003db194b14df0b08a7cc21f5f00078003c000c1b6a13fdccce47c5018c41d6acecd4431d08e40c0782160424c24565cf02bcdc61d037c1971f8000a80fcb67f000104ac029ec04011b4f088fc0003120f000543f1c519810ef0003831fc001e00080a58444444bde000f00078003c000807a21b5b44ee45b6a204f00078e3981e5e000f0007800287a9608bf00068aa7d2c581b0f00046e1fc001e0005086f8003c001221ac1dbb066d4267e000f0006ad57c001e02815e4c104fc0017304f00038993c001e000f00078000104de0004514c8d63c001e000b05674bafc000221ff0c8e0a6bc001e00061f0d090b860080bed996d005ce641e000f0000101fc001e000900ed009fc0000a55f1e718d83c001941b502902963c001e15b70cfa068ac779e000f00078003c001e000411278000c0602b831082bce98d57262dcd0aff8003c001e00010cb0ed560550e24ca088f8003c001e000908bf8003c000c15af9b3cc424))))
def genData10 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x2625a51a18171514120201811898969468605c545048080604626259a181715141203020181001a8e888684826862605e5c423e3c3a363432302e2c2aaa3a221a09a189817108f8f0e8d8d0c8c0b8b0a8301802c988e7e7a7668585450423e3c3a262422201e1c1a0c0600ba5a19e9d1b981513920f8d8c0b898807860584840301802e989668605c5450480a080604623a221a1209a1817108f8f0e8d8d0c8c0b8b0a8201812c96867a74706e6054483e36302e26201e18161210080604b8f0d0c0b090807060483020181001c96867a74706e60544e4a483e36302e26201e18161210b0f0d0c0b0908070605048301801a96867a74706e60544e4a483e36302e26201e18161210b0f0d0c0b0908070605048301801a3c34302c24201c18120c06020068f0d0c0b0908070605048301801a9a9896940e0c0a08060451b1a9a199918981797020181189a966c66605a56544e4a4808060471a9917959492830201810016928c866c666046403e3836302e6a422a11a991791100f0e0d0c0b030180209a92807c7a6c5a565446403e2826201e8241f1e1a959491100f0a090807030180208a72644c443834282418140e0c0806020089f1c1592900e0c0a0806048301801c68605c5450480a080604523a1a08f8e8b8a82018114867a6e3e2e1e1008060450f0c0b080704830201001496827a74706e5c544e4a483a322e2c2a26201e18161210b8e8c8b8a8908070605048301801a96867674706e60504e4a483a36302e221e1c1a18161210b8e8d0c0b0887868605048301801a3c302c201c120c06020050f0d0b8b0907870585040301801a0c060018301800726c90346621d50347bb3ae1ca4d9c66f31a1764b44547288136494447722210247b43a31b00c745b429312c08b44041d70d6053422c0b7040015403c00f0003ff54ffd47ff50ffd07ff40ffcc3ff10ff997fe54ff947fe50ff907fe40ff8c7fe30ff883fe10ff597fd54ff547fd50ff507fd40ff4c7fd30ff483fd10ff197fc54ff147fc50ff107fc40ff0c7fc30ff083fc10fdc43f510)
def genIndex10 (j : Nat) : Nat := if 4 ≤ j then 0 else (if j<2 then (if j<1 then (0x5210f7094f8004859b13481487a04f8007080db277cdcf80078007800780026d3f800780064c5f80008ccf8003871f800653cf80070f2f800511268af7888813c52d4131100b2891b4c24a91734f7f8006012e840f8ddd31bb9036101e0f17800751d8c21780020e7cb10e81c3127087ff8003c5178003ed53903cce665013309f800294cf800700ff80078002a47e066785078003043f2315926780008b9f8007800385e00ab208543456275d52378a481163031780024f43d28f80004f978000936d525349cf8007747b93218b0e7255107c06b72e9082a40fd60528833e8673305609ff14ef80078006c3878007800701d25452cf03ce8c149c8566515f8005d4a7800294e292bcab1a0c9a03e78000d0388a2f279512d289d78003ac72145780078002cb6b8a648794802294fe0ef281b30c1f8005827f8003f4930d969465d4cf80061296891e8d6588af80052cc7800780058a8594a7326f80078007832801df87f78004d4df800734f7c62692e30ea8869682e78003056cb3498d6c4f5f93cac18e31cc0637800780073308e4a38a6f89540bc01199038780008e27800412a40eb54a8c432a851f800780078004040286478000ac6f800780020fef80060d9d11cf80078007800287407039c7e554478003047313f890b7800582dfb487051182b7800485ac926c88d150bd8cf6122db493cccd2c994d14d0cf8006143a061780079359064f800780078006110a921b4c6f03ee8b8c0ca7800780078007800780078007800780072476ab218aaf80040041b3ee303502c204130490024c870593ea81270071cf2f800630390cdd51a3ed4f80078007800009b905c22032d007cf5780078004020488178003007f800780040f66917f80078005a77f8007800030b600bd8597800247eb91ec0a7a06e58806aafe032489f7800330c210200c4b8448804f80078004509f80078004d219085f80078001ccab932e940889740e1232570d0c83d7800780578002324f800780078ec910c100ed045e0c518bac10768291911f800552af0c2f80078002af38cdfb48e5833789c780020daf116f80018f3d08fc8edc91f754c50ac503b7ad3490d78007800044878002cde1133e065010404098000020e16003002004082581488f1c2c40b0a10501001c0020200300083858012043961400a0f00010842400b003090683520028408114000600080043428020040080c3c68c000008d12180882a1401c0e0038b021038b0010409004c00316000803818007262c08a280860e0214040022451500000000000b01100400038286840e003000400181183420004008870610103001c40c38087090608083140c181000c506080c0001e0058500046802e140000c0010000001820c00103002c18900080053428108042c0840208081060c78018081040218186) else (0x78003b48c002a130a86ff8ed58b780370d2c78007800780000dd780038abbb3d183ff80078005058780038fbb009f800589060779c1e7c4b7135793d60a04076780030f0c8b1c4d3f80040d14f35780078007800780038887800253db02ac8a3151cf8005d43451912df314c780078007800710df2b0780020b4d9207800604df800780018c0f8007800780024fd780078007800780070b821184c47f800780041377053f80052d5f8007800750af800780078005911780054e6db46f8007ae8a0d8780078007800780070df7800286ef800780078007800014d780062ca4889007178003ad3f0d7a4944ae9f09ded33f04b3822d74314838950b131f8002cf23b4ff8006946d87594f84866f8007800144678003060f80038d078b612af78007800289c9437f80010a0fcb8f800780002d7d2ea110a20a148d2f8003c8ac008d90880bb6b49c8d408828849d0a57800083078002942682500d4f800780010b4486d21316944ba7b3b04780060cc4892e0f010c380eef80078007836e081b4c4a0915889a036194ad83a78000037c85bb83d983599049d29127bfc54b80ca4df3cce4517bacbb02718460b3508fdc516114db8bce2b3eb0a411bc24880c17105d44e888ce016e4ee1042f80024ca50fa5d07e4b978003cebe85a186ad31d787c12cca912f8bddd3af8002c87f800501e7cbb1805fb25f80078d328aec806407eb826e07e6cd57800210fc344a93f7cd8833e4029f800780040d248939073985784509011e0cd5a062c1efcd05a789327b84e4929d4568819f90e0079f80024f62868413e780058fff800612c78005899780078007800393b5206f80078006ad578007800107dc83bf8000908780020adf80030e2f800327578000025c06288342c77780078005125f0e97800780038a1f8001acb288ef8c0780060e5a083f50c22d678005090b203b423e0847800441678003861d128780043422d0d7800780078007800188df80078002ab0c09324ecf800780010d75d08f0bf7800780020a278007800188bf8000887e0866858992df80022787110780078003134780058ff087cbf49a748d8ba373dd142b0dbb51ab8d57800090550e674180d1b78000949780078002068c8a8f8000b45d865e8139c40780048b3f8dc391ff800027c7800780028532d2bf80024e900e478001a46f8003cded82278004848780068b57800780078001445780078007800688c101870133538d8015478f80050ebf80078006945f245f800712efa0468c8c304f8001b05b08b7800704fb51c7800300b780068d5f8007800352b280f0067a50a7800780070cae097f80078007800089ea0627800780078000a4af800780011305902b87af800306c48acb0ea2ac8780030397800100df80078005147c4fcb8924139832630c44ced501650e6f8005909f51)) else (if j<3 then (0x37800780078006011413a780058c6780049144c2e0343a93928d3f8002128f800185f24cbf8006d4b40e71cf8889a20174143702300bd601f20284014d809780028b6806cd806f800541c62ee6ce57b3df80078007800780000b260f1c8b91ade980a780078007800581ab93df8007800785e884378007800231c7800586df8004119780040cff8003d3245127800780078007800780060c8302d602f7800702f884a78007800587578000141911c780078007cf110d8eac6780078007800591e780078def46df80058f552c7f800084ab87d2015480af92c891dc90af8006adff92b04e9f800212278007901513b8ab178007115493790fb28f8780010bfe92178002ce848cb005d7800780078006544f80078001001f8002519b030f8007800102bb2b42c44285b7800182198f738e1d0f22817f80048dff800780078001a05f80078007800780078007800780004eb430ac0b078e870f3783899400276f800284f58a9c0e0f80000f5f8007800343c505cf8007800780078007800188a101a34ec550b730bf800127cf8007800789af80078007800780008e4c85ff014780078006c2bf8007800780068e5390ef800007b200378000857505278007800780078007800780048f9f938f8006074f80078004a4608fc510bc8960000f8007800314894f4f80078005cf1f80078000045204c780044ff881ef8007800090ce869a846f8006b4378007800780078007800780070c7312ff80078007800780065212a771876fa2f780038cb808e0f4874d9d6b39123904cb8c23095f80018afe084a8a90936286a0860194178000cf3f80058a47800780078007800180878007800581978007800780078006cddc8f8e0488cbe113ac08f6810780078003118f800511a2018f86f78e8b03f1109780078007800780078007800103cd84d2a766031f80048c7e120f80078006a7988542482bc4d987a50217800603559503d087800780078007800783c2454283af872f07878001113f800780008db7800520500a5c8e9f8003d4d509e780078003933387bf80040fe42c93ce708aa78b3654bd850b8faa0efb898f8007800780078007800533028ce8b1df8000c7878007800492f3855f4f0f800780078006878f8da205dc8981c8ee1134acab94760c5f80e1854e0421015f80058e3ac8a7800509478005106049300dcf800314ba847b0bb8ed37800780012c8f028e823a8d191044106e82ef800780078002c48acd2f800089b50e060a720f4c841f800511d30827096e8832144412ae4d4d14f1cbab8b7780070f7bd094100a0771100184ef8001c221803f4366511905548beec22f80058ae60c685182026586bf8006844324878007b441127f8003914a33675356d1bf8003086d8ec40be7ae860f6e81cf8000c90987378000070f800780078007800780) else (0x131b78005d31e486d2d4c92442f478007800780078004820cceda8a3800c0d14b0f44c25308778007800194b14d271249c33b24a60726810f8002ccc4cd37125481fbcf31ade68e35501e039bcb0e8ee780008ad101bf800780078007800793878007800780078de780063467800780010b10b35d09980fcc0b5f80044ef7800780004b87d00a0348d1d7800502cf8004115f0c9384b80f97d06e863f800091ac2ed88247800600d38ce48c32c59512)))
def genData11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def genIndex11 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xf00f00f00506f52d1af00718c6461e91bf00c9af00f00f00f00f0050ef00887f00507b04f0040cf00625f00989f00f008a0621f00f13f00f005a2f00f00f00f00f82202f00f00403f00f00f00d9be08b2058c197c239a3f00f00f00f00f00d26f00f00981680f00f00f00609f00c93f00601c1525d154f00e1176651489df65f0011df00217898f00b5ca4aa88f002d3fdd1e4dc9022d90b0a2e5c92716f0050d1490a559c41230fa19f00f00a48f00edc491f00f00f00b53f006a4f00c0bf00f0025f6c839645ec1f58e51028411cf86b053d27a1f00424e99781080e890031050825030c5000002044)
def generatedLevels : Nat → Packing
  | 5 => (32,6,7,0,0,8,0,genData5)
  | 6 => (287,5,7,0,0,13,0,genData6)
  | 7 => (576,4,7,0,0,16,0,genData7)
  | 8 => (1057,3,7,0,0,17,0,genData8)
  | 9 => (674,2,7,0,0,17,0,genData9)
  | 10 => (39,1,7,0,0,13,0,genData10)
  | 11 => (1,0,7,0,0,0,0,genData11)
  | _ => emptyPacking
def generatedIndex : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 21 128 5 11 5 2 genIndex6
  | 7 => lookupWord 154 924 7 15 9 2 genIndex7
  | 8 => lookupWord 265 1590 6 16 10 2 genIndex8
  | 9 => lookupWord 419 2511 7 17 11 2 genIndex9
  | 10 => lookupWord 253 1513 7 16 10 2 genIndex10
  | 11 => lookupWord 22 145 6 12 6 2 genIndex11
  | _ => fun _ => none
def qF_ : Forest := ⟨507,11,fun i => generatedSamples[i]?.getD (0,0),generatedColumns,[[], [118], [48,65], [48,65,118]],generatedLevels,generatedIndex⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP5_0 : block qF_ 5 0 32 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB5 : block qF_ 5 0 32 = true := genP5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_0 : block qF_ 6 0 6 = true := by
  apply cellsBlock (ar := 5) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_6 : block qF_ 6 6 11 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 1)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_17 : block qF_ 6 17 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_113 : block qF_ 6 113 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_209 : block qF_ 6 209 78 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB6 : block qF_ 6 0 287 = true := (@block_merge qF_ 6 0 17 270 (@block_merge qF_ 6 0 6 11 genP6_0 genP6_6) (@block_merge qF_ 6 17 96 174 genP6_17 (@block_merge qF_ 6 113 96 78 genP6_113 genP6_209)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_0 : block qF_ 7 0 96 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_96 : block qF_ 7 96 21 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_117 : block qF_ 7 117 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_213 : block qF_ 7 213 40 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_253 : block qF_ 7 253 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_349 : block qF_ 7 349 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_445 : block qF_ 7 445 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_541 : block qF_ 7 541 35 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB7 : block qF_ 7 0 576 = true := (@block_merge qF_ 7 0 253 323 (@block_merge qF_ 7 0 117 136 (@block_merge qF_ 7 0 96 21 genP7_0 genP7_96) (@block_merge qF_ 7 117 96 40 genP7_117 genP7_213)) (@block_merge qF_ 7 253 192 131 (@block_merge qF_ 7 253 96 96 genP7_253 genP7_349) (@block_merge qF_ 7 445 96 35 genP7_445 genP7_541)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_0 : block qF_ 8 0 10 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 1)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_10 : block qF_ 8 10 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_106 : block qF_ 8 106 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_202 : block qF_ 8 202 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_298 : block qF_ 8 298 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_394 : block qF_ 8 394 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_490 : block qF_ 8 490 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_586 : block qF_ 8 586 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_682 : block qF_ 8 682 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_778 : block qF_ 8 778 5 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_783 : block qF_ 8 783 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_879 : block qF_ 8 879 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_975 : block qF_ 8 975 4 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_979 : block qF_ 8 979 78 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB8 : block qF_ 8 0 1057 = true := (@block_merge qF_ 8 0 586 471 (@block_merge qF_ 8 0 202 384 (@block_merge qF_ 8 0 10 192 genP8_0 (@block_merge qF_ 8 10 96 96 genP8_10 genP8_106)) (@block_merge qF_ 8 202 192 192 (@block_merge qF_ 8 202 96 96 genP8_202 genP8_298) (@block_merge qF_ 8 394 96 96 genP8_394 genP8_490))) (@block_merge qF_ 8 586 197 274 (@block_merge qF_ 8 586 96 101 genP8_586 (@block_merge qF_ 8 682 96 5 genP8_682 genP8_778)) (@block_merge qF_ 8 783 192 82 (@block_merge qF_ 8 783 96 96 genP8_783 genP8_879) (@block_merge qF_ 8 975 4 78 genP8_975 genP8_979))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_0 : block qF_ 9 0 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_96 : block qF_ 9 96 5 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_101 : block qF_ 9 101 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_197 : block qF_ 9 197 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_293 : block qF_ 9 293 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_389 : block qF_ 9 389 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_485 : block qF_ 9 485 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_581 : block qF_ 9 581 63 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_644 : block qF_ 9 644 30 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB9 : block qF_ 9 0 674 = true := (@block_merge qF_ 9 0 293 381 (@block_merge qF_ 9 0 101 192 (@block_merge qF_ 9 0 96 5 genP9_0 genP9_96) (@block_merge qF_ 9 101 96 96 genP9_101 genP9_197)) (@block_merge qF_ 9 293 192 189 (@block_merge qF_ 9 293 96 96 genP9_293 genP9_389) (@block_merge qF_ 9 485 96 93 genP9_485 (@block_merge qF_ 9 581 63 30 genP9_581 genP9_644))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_0 : block qF_ 10 0 2 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_2 : block qF_ 10 2 37 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB10 : block qF_ 10 0 39 = true := (@block_merge qF_ 10 0 2 37 genP10_0 genP10_2)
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
  · decide +kernel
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
theorem lowGenerated : Lower true (varsX 507) (qG_ 507) 12 :=
  lower_forest (g := qF_) (i := 0) (hints := 51)
    (before_sound generatedKnown generatedPrior) genGeometry genTables
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_meta_55623.ForestCore
namespace PEqualNP.Outside.L_meta_55623
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds ForestCore
def graph (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0,3,1,3,0,4,1,4,0,5,2,5,3,5,0,6,1,6,3,6,4,6,5,6,0,7,1,7,2,7,3,7,4,7,5,7,6,7] : List ℕ).length / 2,(List.ofFn x).getD (([0,3,1,3,0,4,1,4,0,5,2,5,3,5,0,6,1,6,3,6,4,6,5,6,0,7,1,7,2,7,3,7,4,7,5,7,6,7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0,3,1,3,0,4,1,4,0,5,2,5,3,5,0,6,1,6,3,6,4,6,5,6,0,7,1,7,2,7,3,7,4,7,5,7,6,7] : List ℕ).getD (2 * i + 1) 0) false = true)
def coding : Fin 8 → Nat := ![0,1,2,3,4,5,6,7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def roots : List Sig := List.ofFn (fun i : Fin 8 => inputs.getD (coding i) zero)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def codedGraph : Sig := 0xfffffffffffffffffffffffffffffffeffffffffffffffeefffefffaeeeeee00fffffffffffffffffffffffffffffffeffffffffffffffeefffefffaeeeeee00
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem wholeBound : Lower true roots codedGraph 13 := by
  have h := lift_ok (u := true) (ms := fixRows 4 0) (raw := roots) (T := codedGraph)
    (xs := [(inputs.getD 2 zero,32,36)]) (by decide +kernel) (qP_ _ (by decide +kernel))
    (qP_ _ (by decide +kernel)) lowGenerated
  have count : (([(inputs.getD 2 zero,32,36)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
def upperGates : List Gate := [⟨.or, [1,0]⟩, ⟨.or, [7,5]⟩, ⟨.or, [7,6]⟩, ⟨.or, [4,3]⟩, ⟨.or, [11,5]⟩, ⟨.or, [6,3]⟩, ⟨.or, [13,2]⟩, ⟨.or, [14,0]⟩, ⟨.or, [10,11]⟩, ⟨.and, [15,9]⟩, ⟨.and, [8,16]⟩, ⟨.and, [12,10]⟩, ⟨.or, [17,18]⟩, ⟨.or, [20,19]⟩]
theorem upper_shape : ∀ g ∈ upperGates,(g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [upperGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem upper_sem : ∀ x : Fin 8 → Bool,
    Circuit.eval ⟨upperGates,21⟩ (List.ofFn x) = graph x := by
  decide +kernel
end PEqualNP.Outside.L_meta_55623
open PEqualNP.Outside.L_meta_55623 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_55623 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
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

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
namespace PEqualNP.Outside.L_meta_57160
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
  if m.testBit 8 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 0 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 1 &&& x 6) ||| (x 3 &&& x 6) ||| (x 3 &&& x 7) ||| (x 4 &&& x 5) ||| (x 4 &&& x 6) ||| (x 4 &&& x 7) ||| (x 5 &&& x 6) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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
  if m.testBit 8 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 0 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 1 &&& x 6) ||| (x 3 &&& x 6) ||| (x 3 &&& x 7) ||| (x 4 &&& x 5) ||| (x 4 &&& x 6) ||| (x 4 &&& x 7) ||| (x 5 &&& x 6) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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
end PEqualNP.Outside.L_meta_57160
namespace PEqualNP.Outside.L_meta_57160.ForestCore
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
theorem prior506 : Lower true (varsX 506) (qG_ 506) 7 := by
  have h := lift_ok (u := true) (ms := ([67]).map swapRows ++ fixRows 176 0)
    (raw := varsX 506) (T := qG_ 506) (xs := [(inputs.getD 4 zero,2,18),(inputs.getD 5 zero,2,34),(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,2,18),(inputs.getD 5 zero,2,34),(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior505 : Lower true (varsX 505) (qG_ 505) 7 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 176 0)
    (raw := varsX 505) (T := qG_ 505) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior504 : Lower true (varsX 504) (qG_ 504) 6 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,117,118]).map swapRows ++ fixRows 48 0)
    (raw := varsX 504) (T := qG_ 504) (xs := [(inputs.getD 4 zero,32,48),(inputs.getD 5 zero,16,48)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,32,48),(inputs.getD 5 zero,16,48)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior499 : Lower true (varsX 499) (qG_ 499) 7 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 194 0)
    (raw := varsX 499) (T := qG_ 499) (xs := [(inputs.getD 1 zero,16,18),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior498 : Lower true (varsX 498) (qG_ 498) 6 := by
  have h := lift_ok (u := true) (ms := ([101]).map swapRows ++ fixRows 192 0)
    (raw := varsX 498) (T := qG_ 498) (xs := [(inputs.getD 6 zero,2,66),(inputs.getD 7 zero,16,144)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,2,66),(inputs.getD 7 zero,16,144)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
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
theorem prior491 : Lower true (varsX 491) (qG_ 491) 7 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 162 0)
    (raw := varsX 491) (T := qG_ 491) (xs := [(inputs.getD 1 zero,8,10),(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10),(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior490 : Lower true (varsX 490) (qG_ 490) 6 := by
  have h := lift_ok (u := true) (ms := ([67]).map swapRows ++ fixRows 160 0)
    (raw := varsX 490) (T := qG_ 490) (xs := [(inputs.getD 5 zero,2,34),(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,2,34),(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior489 : Lower true (varsX 489) (qG_ 489) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 160 0)
    (raw := varsX 489) (T := qG_ 489) (xs := [(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior488 : Lower true (varsX 488) (qG_ 488) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,117,118]).map swapRows ++ fixRows 32 0)
    (raw := varsX 488) (T := qG_ 488) (xs := [(inputs.getD 5 zero,64,96)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,64,96)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior483 : Lower true (varsX 483) (qG_ 483) 6 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 130 0)
    (raw := varsX 483) (T := qG_ 483) (xs := [(inputs.getD 1 zero,32,34),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,32,34),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior482 : Lower true (varsX 482) (qG_ 482) 5 := by
  have h := lift_ok (u := true) (ms := ([84]).map swapRows ++ fixRows 128 0)
    (raw := varsX 482) (T := qG_ 482) (xs := [(inputs.getD 7 zero,32,160)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,32,160)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
    (raw := varsX 474) (T := qG_ 474) (xs := [(inputs.getD 4 zero,2,18),(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,2,18),(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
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
    (raw := varsX 466) (T := qG_ 466) (xs := [(inputs.getD 7 zero,16,144)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,16,144)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
    (raw := varsX 458) (T := qG_ 458) (xs := [(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior443 : Lower true (varsX 443) (qG_ 443) 7 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 50 0)
    (raw := varsX 443) (T := qG_ 443) (xs := [(inputs.getD 1 zero,8,10),(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10),(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior442 : Lower true (varsX 442) (qG_ 442) 6 := by
  have h := lift_ok (u := true) (ms := ([101]).map swapRows ++ fixRows 136 0)
    (raw := varsX 442) (T := qG_ 442) (xs := [(inputs.getD 3 zero,2,10),(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,2,10),(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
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
theorem prior435 : Lower true (varsX 435) (qG_ 435) 6 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 130 0)
    (raw := varsX 435) (T := qG_ 435) (xs := [(inputs.getD 1 zero,16,18),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior434 : Lower true (varsX 434) (qG_ 434) 5 := by
  have h := lift_ok (u := true) (ms := ([101]).map swapRows ++ fixRows 128 0)
    (raw := varsX 434) (T := qG_ 434) (xs := [(inputs.getD 7 zero,16,144)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,16,144)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior427 : Lower true (varsX 427) (qG_ 427) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 34 0)
    (raw := varsX 427) (T := qG_ 427) (xs := [(inputs.getD 1 zero,8,10),(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10),(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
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
theorem prior419 : Lower true (varsX 419) (qG_ 419) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84,118]).map swapRows ++ fixRows 2 0)
    (raw := varsX 419) (T := qG_ 419) (xs := [(inputs.getD 1 zero,32,34)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,32,34)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior379 : Lower true (varsX 379) (qG_ 379) 7 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 50 0)
    (raw := varsX 379) (T := qG_ 379) (xs := [(inputs.getD 1 zero,8,10),(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10),(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior378 : Lower true (varsX 378) (qG_ 378) 6 := by
  have h := lift_ok (u := true) (ms := ([67]).map swapRows ++ fixRows 48 0)
    (raw := varsX 378) (T := qG_ 378) (xs := [(inputs.getD 4 zero,2,18),(inputs.getD 5 zero,2,34)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,2,18),(inputs.getD 5 zero,2,34)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior377 : Lower true (varsX 377) (qG_ 377) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 48 0)
    (raw := varsX 377) (T := qG_ 377) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior376 : Lower true (varsX 376) (qG_ 376) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84]).map swapRows ++ fixRows 8 0)
    (raw := varsX 376) (T := qG_ 376) (xs := [(inputs.getD 3 zero,64,72)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,64,72)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior371 : Lower true (varsX 371) (qG_ 371) 6 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 66 0)
    (raw := varsX 371) (T := qG_ 371) (xs := [(inputs.getD 1 zero,16,18),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior370 : Lower true (varsX 370) (qG_ 370) 5 := by
  have h := lift_ok (u := true) (ms := ([101]).map swapRows ++ fixRows 64 0)
    (raw := varsX 370) (T := qG_ 370) (xs := [(inputs.getD 6 zero,2,66)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,2,66)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior363 : Lower true (varsX 363) (qG_ 363) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 34 0)
    (raw := varsX 363) (T := qG_ 363) (xs := [(inputs.getD 1 zero,8,10),(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10),(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior362 : Lower true (varsX 362) (qG_ 362) 5 := by
  have h := lift_ok (u := true) (ms := ([67]).map swapRows ++ fixRows 32 0)
    (raw := varsX 362) (T := qG_ 362) (xs := [(inputs.getD 5 zero,2,34)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,2,34)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior361 : Lower true (varsX 361) (qG_ 361) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 32 0)
    (raw := varsX 361) (T := qG_ 361) (xs := [(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior355 : Lower true (varsX 355) (qG_ 355) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 2 0)
    (raw := varsX 355) (T := qG_ 355) (xs := [(inputs.getD 1 zero,32,34)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,32,34)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior354 : Lower true (varsX 354) (qG_ 354) 4 := by
  have h := lift_ok (u := true) (ms := ([84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 354) (T := qG_ 354) (xs := [])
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
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 10 0)
    (raw := varsX 315) (T := qG_ 315) (xs := [(inputs.getD 1 zero,8,10),(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,8,10),(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior314 : Lower true (varsX 314) (qG_ 314) 5 := by
  have h := lift_ok (u := true) (ms := ([101]).map swapRows ++ fixRows 8 0)
    (raw := varsX 314) (T := qG_ 314) (xs := [(inputs.getD 3 zero,2,10)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,2,10)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior307 : Lower true (varsX 307) (qG_ 307) 5 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 2 0)
    (raw := varsX 307) (T := qG_ 307) (xs := [(inputs.getD 1 zero,16,18)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior306 : Lower true (varsX 306) (qG_ 306) 4 := by
  have h := lift_ok (u := true) (ms := ([101]).map swapRows ++ fixRows 0 0)
    (raw := varsX 306) (T := qG_ 306) (xs := [])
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
def generatedKnown : List (Nat × Nat) := [(506,7),(505,7),(504,6),(499,7),(498,6),(497,6),(496,5),(491,7),(490,6),(489,6),(488,5),(483,6),(482,5),(481,5),(480,4),(475,7),(474,6),(473,6),(472,5),(467,6),(466,5),(465,5),(464,4),(459,6),(458,5),(457,5),(456,4),(451,5),(449,4),(443,7),(442,6),(441,6),(440,5),(435,6),(434,5),(433,5),(432,4),(427,6),(425,5),(419,5),(417,4),(411,6),(409,5),(403,5),(401,4),(395,5),(393,4),(379,7),(378,6),(377,6),(376,5),(371,6),(370,5),(369,5),(368,4),(363,6),(362,5),(361,5),(355,5),(354,4),(353,4),(347,6),(346,5),(345,5),(339,5),(338,4),(337,4),(331,5),(330,4),(329,4),(315,6),(314,5),(313,5),(307,5),(306,4),(305,4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem generatedPrior : Known true generatedKnown := by
  intro e h
  simp only [generatedKnown, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prior506
  · exact prior505
  · exact prior504
  · exact prior499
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
  · exact prior449
  · exact prior443
  · exact prior442
  · exact prior441
  · exact prior440
  · exact prior435
  · exact prior434
  · exact prior433
  · exact prior432
  · exact prior427
  · exact prior425
  · exact prior419
  · exact prior417
  · exact prior411
  · exact prior409
  · exact prior403
  · exact prior401
  · exact prior395
  · exact prior393
  · exact prior379
  · exact prior378
  · exact prior377
  · exact prior376
  · exact prior371
  · exact prior370
  · exact prior369
  · exact prior368
  · exact prior363
  · exact prior362
  · exact prior361
  · exact prior355
  · exact prior354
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
  · exact prior314
  · exact prior313
  · exact prior307
  · exact prior306
  · exact prior305
def generatedSamples : Array (Bits × Bits) := #[(BitVec.ofNat 152 (0xffffe01801c6e25403020c61c000f009833673), BitVec.ofNat 152 (0xffffe56128100000010614a240005008811231)),(BitVec.ofNat 152 (0x60900a8000c739e2224c00e05cb9c), BitVec.ofNat 152 (0x565b934a003530e56b26224c00a014294)),(BitVec.ofNat 152 0, BitVec.ofNat 152 0),(BitVec.ofNat 152 (0xffffe0201800240c1c30001fc4470930660c1f), BitVec.ofNat 152 (0x1a9a46cb4000acf1a94d84410910660c0a)),(BitVec.ofNat 152 (0xc0e031c930604183e0007801c0780fe0), BitVec.ofNat 152 (0xa0a024a00002450814480480140280d40)),(BitVec.ofNat 152 (0x307003e11c18081fc0007800e007ff000), BitVec.ofNat 152 (0x10904481400088a1280904800a0056a000)),(BitVec.ofNat 152 (0x1c07ffc0000200fe000038000fff800000), BitVec.ofNat 152 (0x1ffc00000000080004a5000000)),(BitVec.ofNat 152 (0x1ff800001e03ff0000003ffff000000000), BitVec.ofNat 152 (0x49124a003520842103336a000000000)),(BitVec.ofNat 152 0, BitVec.ofNat 152 0)]
def generatedColumns : List ColumnInfo := [(1,0,506,0,7),(2,0,505,0,7),(3,0,504,0,6),(8,0,499,0,7),(9,0,498,0,6),(10,0,497,0,6),(11,0,496,0,5),(16,0,491,0,7),(17,0,490,0,6),(18,0,489,0,6),(19,0,488,0,5),(24,0,483,0,6),(25,0,482,0,5),(26,0,481,0,5),(27,0,480,0,4),(32,0,475,0,7),(33,0,474,0,6),(34,0,473,0,6),(35,0,472,0,5),(40,0,467,0,6),(41,0,466,0,5),(42,0,465,0,5),(43,0,464,0,4),(48,0,459,0,6),(49,0,458,0,5),(50,0,457,0,5),(51,0,456,0,4),(56,0,451,0,5),(58,0,449,0,4),(64,0,443,0,7),(65,0,442,0,6),(66,0,441,0,6),(67,0,440,0,5),(72,0,435,0,6),(73,0,434,0,5),(74,0,433,0,5),(75,0,432,0,4),(80,0,427,0,6),(82,0,425,0,5),(88,0,419,0,5),(90,0,417,0,4),(96,0,411,0,6),(98,0,409,0,5),(104,0,403,0,5),(106,0,401,0,4),(112,0,395,0,5),(114,0,393,0,4),(128,0,379,0,7),(129,0,378,0,6),(130,0,377,0,6),(131,0,376,0,5),(136,0,371,0,6),(137,0,370,0,5),(138,0,369,0,5),(139,0,368,0,4),(144,0,363,0,6),(145,0,362,0,5),(146,0,361,0,5),(152,0,355,0,5),(153,0,354,0,4),(154,0,353,0,4),(160,0,347,0,6),(161,0,346,0,5),(162,0,345,0,5),(168,0,339,0,5),(169,0,338,0,4),(170,0,337,0,4),(176,0,331,0,5),(177,0,330,0,4),(178,0,329,0,4),(192,0,315,0,6),(193,0,314,0,5),(194,0,313,0,5),(200,0,307,0,5),(201,0,306,0,4),(202,0,305,0,4)]
def genData3 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x48f3091830180a398f11b3e899559c064423107a8e4f64d2acec180c884620f51c3ec9a559d83019108c11ea387d9352b3b0a0322110c3d9713b26956760c064422147a8e1f72d2acec100c884228f51c3ec9a5e616701910)
def genData4 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (0x37edab56d432ec6b14c3b08b9ae0afaaaa5a829ba5a91a408b218849fe7e1f27b1e6711a2639886097c5d9705a964579585494c519404e9344b9284891c459023b8e8388dc320c22f0b62c09c25890228841f8781c86c1986016854138481083c0d8300a824078180480c01800f201c552196414344c910f101c552197414344c910f041c559d956498301910e302ba56548414344c910e301ba56548414344c910e301b56a548414344c910e3019a4d593415848c910e3013a65593415848c910e282ca52196414344c910e281ca52196414344c910e182ca52197414344c910e181ca52197414344c910e05198695a359c0654d10d441b56cd676480654d10d411b56cd676500654d10d301c5ee548414344c910d301ba6c148654344c910d301b5ee548414344c910d301b3655904d5848c910d281b06d548658344c910d181b06d54865c344c910c453b9695a359c0654d10c451b56cfa959c0654d10c383b9681a5520344c910c383a9ed5a0520344c910c382caee548414344c910c382baee548414344c910c381caee548414344c910c381baee548414344c910c381b06d7a9520344c910c187a9edda5520344c910c0e3a9ec9a859c0654d10c0e3986cfa26556701910c0b3a9ed1a859c0654d10b303ca6c148654344c910b303c96d548414344c910b303c56c148654344c910b301c5ee548414344c910b283c56c148658344c910b183c76d548640344c910b183c56c14865c344c910b107c76e948654344c910b0c3c26a19359c0654d10b0a3c46e1676480654d10b0a3c26e1676500654d10b093c46a19359c0654d10b087c76d548658344c910b063c26a19559c0654d10b033c46a19559c0654d10a8c3ca6d5676498301910a453c9695a359c0654d10a451c5ea5a359c0654d10a451c3ea5a559c0654d10a383ca6c148654344c910a383c96e948414344c910a383c9681a5520344c910a383c56c3a9520344c910a381caee548414344c910a381c9ae948414344c910a381c5ea5a0520344c910a381c0ea5a5520344c910a187ca6d54865c344c910a187c76d7a9520344c910a0e3ca6e1676480654d10a0e3c26e3a959c0654d10a0b3ca6e1676500654d10a0b3c46e3a959c0654d1098c1c9ec9a559d830191098c1c4ec9a559d830191098c1c3ec9a559d83019109861c3ec9a959d85019109383c56c3a9520344c9109381c5ee5a0520344c9109381c0ee5a5520344c9109187c76d7a9520344c91090e3c26e3a959c0654d1090e1c3ee5a559d820191090e1c3ec9a5e61670191090b3c46e3a959c0654d108ca3c46cfa2655670191088e3c86cfa2655670191088e3c26d7a864d670191088e3c26cfa8655670191088e1c3ec9a5e61670191088b3c46d7a864d670191088b3c46cfa8655670191088a7c46cfa26617641710) else (0xc0281c0281c030102838a0282a028100003038c028203038c0282307816078160781a0281a0281a02810180a0580a04050781000000a0e280a0a838a028250281000000000000000000000000000000307813078100000c0a04000000c0a0400000000000000000000000000000000000))
def genIndex4 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x2ce1bc215c02b11474bc3c3c04)
def genData5 (j : Nat) : Nat := if 3 ≤ j then 0 else (if j<1 then (0x4d10c9a352d1aec82a07886473a96956701953443238daf52b380ca9a21915669954c17654f10c8ab34c9aa0bb2a78863a19a64d05612324431d0cd3209ab09192218e4e93a36610550d10c70f52d2a901a264886385b5ea5480d132443079d4d50b380ca9a2183cea5a859c0654d10c1e750cab26b380c8860f398e959359c06443079cc746caace0322183cae3a959c0654d10c1e371d4ace032a68860f1a568f9859c06442e61d934ab3a60b1a217146c1954c17654f10b7076ad02901a264885b81b36413561232442d91dab40a42a8992216c86d593415848c910b3476ed2a9082264885987b7695480d132442c71dab46b3b0403221638ecda559d8201910b1c764d42ce032a68858e3b26956760c06442c69dcb4ab3b0603221634ed5a959d8301910b1a76ad22cec180c8858d3b46956760c06442c69d9b4ab3b060322162ced1a859c0654d10b0e772d1acec280c885873b568d6761406442c39d9b52b3b0a032215e0aeb43641544c910ae876acc26a822648855c3b76613055132442a69dcb46b380ca9a215346cfa959c0654d10a8e772d2ace032a6885471b5ea567019534429d0dca60cab09192214e1ee5a5520344c910a70b6bd4a901a2648850f3b96a16701953442879dcb4ab3b060322143cee5a359d8501910a1e770cab26b380c8850f3b568f9859c06442879d9b4bcc2ce0322143c6e6a859c0654d10a1e371d4ace032a68850f1b5e619359c06442878d9f30caace032213e0ed1a8416344c9109f0369d420b1a264884ce1b3e899559c064425e1d9b5282b08992212f06cfa9415844c910978367d420ac2264884ba3b968d05612324425d1dab5298309192212e8ecda9415848c910974374c9a0ac24648849a7b76a53561232442479dab47cc2ce0322123cecda5e61670191091e36bd4326b380c8848f1b3ea19559c06442473d9352c02eca9e212396cfa26617641710916f68d4b00bb2a78847c3b96a1058d1324423e1d9b52c02a8992211f06e7a8416344c9108f8367d4a0ac22648847c1b3ea190551324422d3da347c930abb2210e9ed1a3e498759510835f68d1f24c3aca887301b0521950d132443980aca908286899221cc0521a0654344c910e50360a432c1a26488728148659050d1324438c0d8290cb86899221c6052197414344c910e182cecab24c180c886b01a552130551324431c1d4b40a4068992218e06c3a9520344c910c70352a420a1a2648860e398e899559c06442c61d934ab3b0603221618ec9a959d8501910a70772d02901a264885383b9521050d1324429c0d8752a406899221438ee5a559d8201910a1c764d2f30b380c8848e3b26979859c06443440d1ace0330919221a2059da4a498301910d042ced280cc24648860a1a959c0661232443050b3b49c9b0403221228ee967019848c910) else (if j<2 then (0xb73ab9bdc84e226fab721b50d886bab5bda9ed49694b459a06cf06753329988ca464231c58a2c3e61c30c983ec19609b0017f4be75f0af0575cb9b5c42e096f8b765b82da96c8b5159f2cad616aeb565aaad516a78532a97d498a2c50ca84d41a9fa4fa275134e9a14c0a5b92d09554a7a4bd21e8fc47b23c11d48d746222f91708b244fa26512688043d21d10c284e424210907882940b20410148043ff1facfb07d23d91e48efe7793b99d4ce9a73a3939c50de86e136d9b54d9e6c93619af4d6e6b13559a2cd0a67f33c9998ca664d3239904c7663531798a4c4661d30b9844b7a56928a93048da4191e28dc46542d6141092048423c11b07f035016e0b405882b812207402b80e803a0007b01b5521050d132443d80d8290a9aa899221ec061153601544c910f602b29826ac2464887b014868d5055132443d80a42a6902a899221ec04d593415848c910f18764d2acec180c8878c1b559d9260c06443c31d9352b3b0a03221e146d5676558301910f0a366b3b26c280c88785198415305d953c43b80a42a6c82a899221d306cd676480654d10e92366b3b28032a6887461b559d9201953443a28d2b26b380ca9a21d14655a359c0654d10e8a320caa60bb2a78874519064d505d953c43a18daaceca00ca9a21ce0ee5a0520344c910e70772a420a1a264887381b5521900d1324439c0d8290ca86899221ce06a548414344c910e70326c826ac246488738148e8d90551324439c09ca60cab0919221cc865593415848c910e6432ac826ac2464887305ba521950d132443982c9ab29ab0919221ca16d548658344c910e30b6aa432e1a2648870e3b96956760806443871d934bcc2ce03221c38e63a26556701910e1c570b3b24032a68870e1b859d920195344386954326b380ca9a21c346a19359c0654d10e1a330d1ace032a68870d190661305d953c43868c8326c02eca9e21c2cae1676500654d10e16370b3b28032a6887072a86556701953443838d432ab380ca9a21c1c661a559c0654d10e0e320cc2a0bb2a788707190655805d953c4382acab26c02eca9e21bc0ed1a54c1544c910de034aa4260aa264886f01a55093055132443780d22a6c02a899221bc069153481544c910d8a35282a60bb2a7886c51a568d7641503c43628d2b46b380ca9a21ae0ae948414344c910d70374a420a1a264886b81a94c135612324435c0d234682b0899221ae0681a5520344c910d70274c9a0ac2464886b21a954d0561232443590acb4682b0919221ac4695484c1544c910d62348a9b00aa2648868e3b8e899559c06443471d9750caace03221a38ec9a5e616701910d1c751d132ab380c8868e1a568d6760806443468d4b4ab3b0603221a34695a459d8301910d0e352d1acec280c886871a56a17641503c43269d4b46b380ca9a219346cfa959c065) else (0x6028100c1050418188301000300883010283cc040983d80cc040741e60204432c040581e0641008181e0703c084cb010104ca81013078100009960202204028a50413780a081360a02010122008000009bc056020320a2820204de02b0101826f0158080e83cc040a43ca0408c08081818c06040506281813078150402a1e040c0c603020283140c08264c08094100c09941012878100000c0200121e04060f02060e301414828100c02c0a0400000000243c0c878150f02c1ea040541e60404c1ea0804c1ea0404c1ea0404c1e0683c080c08042654080a43c08004828101814c080813740aa04060306181812820100c18081418a0604a1e9040503204000080a0320a04000060602000c0c040018280b0301000018180844010000000990213204004db020204dd02026040200061e504040283016040340804c3d20808c100800000000000012389050400004820130402000000000000000020e316e09b4056025010320e196e8a54053025010340e316f0a58056026010320e316e09b4056025010340e296f0a58055026010320e316e09b4056025010340e296f0a580550260103507a031c1080640230083011015a01a00c2820521c32dc13640a6049020621c52dc13640aa049020641c229501480810000021c026c81440811070cb7452a0298128081887009b2051020400001044b1e40a28204811707a0298081204531e80a482044112c79028a0812045c1e80a602044112c79028a08121ad0a984b42420fb06a832411202eff77ebbf11f62fab7cc3e15ecaf457993cb1e4cf06779bb81d80ead74d3a51d02e7)))
def genIndex5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x1e00707f803c01e00f0078026a5e00f007802e1de008c65836c38439e29b8e3831e00f00780061fb50f0064eac33617f005007c01807b202547125e00f01813de8bf1bf098c8004a446bcce06fc01e00e867803c01652f8ee95bc8340ce13351209191cf0038f7c01e00f0030238a9e00f00113867e32d82af801886c8a7117803c00d21f26d08446be00f00780281de29408012ad21a4ca197801271e89598f803c01e00297c07c85e73d90b3ccfc01e00f0070b7c00e36f007800c8bc30f0028444855b0f007d33c01cb63977802897e00c095323809e00fcc20abc01e005a17803c01e00f00780223d53981e7803c01e00c8cf803c00006919f08069d755604cd4fc00a3af0028d085014b111e09fa3f22e58c38acc493c369df00aa691b8f0040176648445d6f803c01e00e0d6852493e3768d411ca9b05151df803459283dab20c7e8d450c0f780087f20a3059437279e00f0036a069e13e10ef803c0083eca3e057400c92be123861a850210ce020041291e008c19008022200c)
def genData6 (j : Nat) : Nat := if 7 ≤ j then 0 else (if j<3 then (if j<1 then (0x10ce864d90612324433a190655848c910ce852190552324433a148641544c910ce46614341443443387a9520344c910ce1521950d1324430f3986556701910c3ce619359c064430f1a5e616701910c3c68f9859c064430f19859c0654d10be0e8d4055132442f81a5d0d044c910be06834355132442f41a5cdd054c910bd06969341532442f41a594d054c910bd0696204d532442f41a54c3544c910bd06953055132442f41a3d61054c910bd068b3754153442f41a2cc55054d10b94e81654d953442ce3a26556701910af068d05e1132442bc1a34158290d10ae86a53061232442ba1a9415848c910ae868d0561232442b93a850d0510d10a3cea19559c064428f3a864d6701910a3c6979859c064428f1a3e616701910a39e89985d905c427c3a3641544c9109f06a737415324427c1a954d054c9109f06a535c11324427c1a94c3544c9109f06a5309d5324427c1a9416344c9109f06a5050d1324427c1a5e4d044c9109f068f98415324427c1a3e51054c9109f068393551324424f3a959c0654d10e3059e9260c064438c167a0d8201910e3059d9260c064438c16760e8201910e3059d83608064438a267819848c910e2859c066123244389167a118301910e2459d8460c06443891436017610f10e1859e8560806443861676168201910e1859d8560806443861055d98201710e1459e8560c06443851676168301910e1459d8560c06443851055d98301710e0550d7661443c434c19359c068c910d2859d9401a3244348960652825cc60d1859d9501a3244338148640344c910cc1521950d13244328548658344c910c61521970d1324430e19859c068c910c3859f93608064430e16764880d9510c3859d92203634430e1676488059510c3859d92201634430e09859d2058910c3459d93203654430d16764c80d8910c3459d93201654430d16764c8058910c34261674c1634430b16765080d8d10c2c59d94201634430a960653835c860c295d994a0a73c430a5766528294f10c295d994a0a13c430a5766528280f10c2959d94a0a63c430959850d7610f10c1c6159021576c430716765480d8d10c1c59d9520362443071676548058d10c1c59d95201624430709859d5059510c196159221576c430558564c855db10ae06929260c06442b81a3019848c910ac86940661232442aa2a6dc1848c910a38ea167a08064428e3a859d8201910a34ea167a0c064428d3a859d8301910a2969a7161232042897a850d7610f10a1cea167a1406442873a84157601710a1c69f5061a719424e3a959c068c91093868797581721824d1a1e5d605cc6092969292a0d76c42471a6a5f85415108e86a406612324423a1a4e4d82019108e1ea5480d1324420f1a9da2670191083c6a687d83654420f1a9a1f60d8d1083c6a687d8362442077a9614855db10) else (if j<2 then (0x1910b3ce8d9559c06442ce7a26556758d10b35e8d9559d63442cd5a94c17654f10b1de959359d65442c75a95417654f10af8ea50561132442be3a8415844c910af8e959061132442be3a2415844c910af86a50561132442be1a8415844c910af86890561132442bd3a36518054d10aec6918055132442ba5a94d5848c910adce958741563442af3a661e0654d10abc69b87819534429f3a06617654d10a7c682985d9534429f1a09e17654d10a79e9d95611324429e7a26617654d10a6de91985d9534428f7a96017654f10a3de95985d903c428f7a36617641710a3de81985d953c428f5a96017654f109f8ea505611324427e3a8641544c9109f8e9598411324427e3a4661054c9109f8e8997595034427e3a2641544c9109f86a580551324427e1a9481544c9109f86a394415324427e1a4e61054c9109f869392415324427d3a365d6540d109f4e8d90551324427d1a3e490550d10979e9d98551324425e5a3e49855d9108fcea587819534423f3a8641544c9108fce9598411324423f3a4661054c9108fce9193e09054423f3a26610550d108fce81985d9534423f1a9e1e0654d108fc6a580551324423f1a8e490550d108fc69392601534423f1a2e518054d108fc68397619534423f1a0a617654d108f9e89985d9534423e5a3e4987595108ede91985d9534421f7a7661544c91087be89985d9534421eda3e49875951086fe91985d953443f0343541544c910fc054d4055132443c51654c17654d10f14415305d953c43b8248416344c910ee0681480d132443b81484c1544c910ee0521050d132443b81394c1848c910ee04c13561232443b4153417844c910ed054d0560a43443b2159415848c910ec854d0561232443b2148541548c910ec85215055132443b115850d0510d10ec4551804d543443b11436418510d10ec15215355132443a91436190510d10e94595804d9534439914361d0510d10e3869567608064438e1a359d8201910e346a56760c064438d1a559d8301910e346916760c064438d1684c17654d10e3459d9560c064438c960615825cc60e1c6a56761406443871a359d8501910e1c5a1505d9534438716764d8501910de0e4d405513244378343641544c910dd0e4d5055132443741a0654344c910dd064d50d5132443741594d7044c910dd0565058d13244374159414344c910dd054f944153244374153643544c910dd054d90551324437415064b3654d10dd041592cc1534437119454d0550d10db0659050d1324436519558e0654d10d94597904d9534436516564e0654d10d7065d050d1324434e1676480654d10d3464d67019534434d19064d7640f10d2c59d94019534434719559c0654d10d1c641955d905c434559564d7654f10cf0a61058d1324433c1956498301910cf060192cd9534433a1a06528294d) else (0x44c910ee864d0561232443ba1904d5848c910ee86118541132443ba184601544c910ee85212541132443ba148481544c910ee85098055132443ba130655848c910ee46614341443443b91484c1544c910ee1695480d132443b85394d5848c910ed85650561132443b6158415844c910ed85490561132443b5153601544c910ecc5215055132443b25594d5848c910ec55215355132443ad3a66013654d10eb45a1305d953443ad1684c11654d10eb458d805d953443a73a66015654d10e9c5a1505d953443a71685411654d10e9c595805d953443a715661d0558d10e9c5598141563443a59656013654d10e3cea19559c064438f3a864d6701910e3ce99805d9534438f2a859c0654d10e3c6a17641503c438f1a859c0654d10e3c6956760c064438f1a359d8501910e3c619805d9534438f1096017654f10e39e89985d905c438d9684c17654d10e35661305d953c438d5936017654f10e1e5a1505d9534438795661d0558d10e1d661505d953c43875956017654f10df0e9193415324437c3a3641544c910df0e8993415324437c393615044c910df0e4d80551324437c1a9416344c910df06a5050d1324437c1a764d054c910df069193415324437c1984d5044c910df066130551324437c193651054c910df064930551324437c190616344c910df0601958d1324437a198501544c910de864940551324437a148641544c910de85099055132443793a464d0550d10de4651934154344376198541544c910dd86495055132443753a36550454d10dd46553781953443751954c17654d10dd465530459534437519355e0654d10dd464d505d953443751935411654d10dd455f904d95344375153641544c910dd44df90559534436d1964c17558d10db465930455634436559558d7654d10d95595935d953443559954c17654d10d5664d505d9534435559564d7654d10d55655735d953443555954dd1654d10d55655315d953443555935457654d10d555d5935d9534434f3a959c0654d10d3c6a57641503c434f19859c0654d10d3c6559359c064434f1906557640f10d3c641935d905c434d9964c17558d10d3564d955d903c434d5936417654f10d1d655935d905c43475956417654f10cf8e8998415324433e1a264f8241510cf866125411324433e198481544c910cf864980551324433e190655844c910cf862585411324433e189601544c910cf4ea193416434433d3a36610550d10cf466130551324433b148641544c910ce964d956123244337198541544c910cbcea5688195344319f94e4d8755130c3d661955d903c430f59864d7641710c3d661905d953c42fc3a8416344c910bf0e8d9441532442fc1a8416344c910bf068d0561132442fa1a4601544c910be86912055132442f53a36515054d10bd46953055132442cf3a564d670))) else (if j<5 then (if j<4 then (0xa4213f426c849d08f21154218840d08020f741dc837d06b20cd418882ed05920af414c825d047207f40ec81b5035206740b081550262043407480c501420254044807d00e201940208034fff1ffb3ff07fbcff61fe93fcc7f5cfea1fcb3f907efcfde1fb93f6c7eccfd81fa73f487e84fcf1f9b3f307e54fc61f7d3ef47ddcfba1f6b3ed07d94fb11f5f3eb87d64fab1f533e647c44f751ec33d2079a4f1b1e0f3bb876a4ec41d673a687404e6a1cad38f4714ce101bdb37506decda41b2135e86b1cd501a733480684ccf019b93318654cc9318ff31c86324c4b187b30b460fcc0617eb2fa05ea4bc7176d2e8c5c4cb7916d72d6c5a0cb2b16232bec5724acb156f2a6c540ca6814a928ec510ca0813dd276c4e3c9ae132926044b54957128124c0491490f11fd23b846ec8cd117922bc44dc88b10fb21c042fc858108920c440ec8070fe11f5c3e4c7b90f571e6c3ccc7890eeb1d883a7473e0e5b1c8038646ff0ddd1b78366c6b70d471a5833fc6720cc91920318c6240c2d18002f945e50baf17282de45af0b4316502bec5670aa714f4294c51309f91398267c4b9094b120c236444a086710741fd43e407830eac1ca437e06cf0d4419bc321060f0bc416d42c4055b0a5c140426a04a708c410d420403db075c0e041a7033306300bf417102bb051c09cc12c023d042c07ec0f001b3033005ac09f011101bc024c030002d0000fe0d0d8541132443f8343601544c910fe0691058d132443f81484d5044c910fe05213055132443f81424c1544c910fd06a55341532443f41a754d054c910fd068d5055132443f415864d054c910fd0561058d132443f4153651054c910fd054d8055132443f4153481544c910fd054d0561132443f2148541544c910fc85095055132443f119454d0550d10fc45513550d02443f1153501544c910fc154d4255132443f054854d544c910f94595804d953443e51654de0654d10f94595305d953443e51654c11654d10f9458d5781953443e51635417654d10f54655305d953443d51935417654d10f545d53781953443d51754dd8054d10f545d5305d953443d51735417654d10f5455d3045953443d51514c17654d10f544dd5045953443d51315417654d10f38e899559c06443cd1a559d3058d10f3468d7641503c43cd1a359c0654d10f345d9305d563443cd1684c17654d10f3459d3045563443cd1094c17654f10f1c6957641503c43c71a559c0654d10f1c68d6754165443c71685417654d10f1c59d5059573443c71675416544d10f1c425505d953c43c59654c17654d10f15655305d953c43c55935417654f10f155d5635d953443c55655cd7654d10ef068d05e1132443bc1a3415844c910ef068d0560a43443bc180616344c910ef06013561132443bc130615844c910ee86954841132443ba1a05215) else (0x66021e08a47a05244202201068388b78a509b80a8088871e0e22de29426e02a02602078388b78a509b80a8098081e0e22de29426e02a026020742251e4145104084045001e08b07a05304202201060bd0b703282281e91891491090c9089042c0ca47a062442032022410703e03803282281e91891491090c9089042c0ca47a062442032022410742251e41451040c5084041c2f42dc0ca08a07a462452442432422410b82291e81491080c9088041c0f80e00ca08a07a462452442432422410b82291e81491080c9088041c0c9479061441031021410703291e81891080c8089041c0ca47a062442032022410703402261e0144080066021c08d87c05645302321c0198088822e1e01c914c08c879041c08d87c05645302321c0198088822e1e814c08c87804e001d09a48807245302321e41070262a521829720c28b2081c0a86a4098694488684478703291e81891080c8089041e08a47a052442032422010703291e81891080c8089041e08a47a052442032422010703e03803242241e51851451050c5085042c0a86a4098694488684478702a1a90261a51221a111e1c2cc08b07805202001b00870b302231e0142080063021c2cc088c78050820018c08702331f015814209a0800630221079041021010441e41040840411079041021010441e4104084041208ac7a052822012c0060262a521829720c28b2081d079041021010421e21020820410878840820810442251e4145104084041a07a042022010481e81080880412098c88070c5242261cc10781e810808804102cc088c78050820018c0870b3022c1e014808006c021d0e12dd29426d0290250207020a1e012a1000aa08006a04202f42dc0c8090083078468458448438428418c03212001a11200e00ac081062009048005844803842801b010802a1a90261a51221a111e1e90151f0a3bd46d28cb516ca2b545228955118a1f5434285f50aca1354222835504ca07540a28054fe09f853ef27d54f989f253e327b74f509e653c827814ef09dbd3b627634ec09d45398272d4e489c5538326fd4df49bc537126c74d709abd353269d4d349a5d34a26914d1c9a1533b266d4cbc992531a261f4c0897d52f325e34bb4975d2e725c54b6c96b52d525954b0c95c52b125594aac954d2a2252f4a4c9475287250549f893cd27224d5498c930d26024a5492091ed23c246f48c090fd21524214824902520023f747dc8f951eb23cd477c8ebd1d0239d47348e451c4237f46ec8db51af235546988d251a3233d465c8c9518e230d46088bed17622e345b48b5d16722cb45908afd15e22b945608ab515222a145308a25143227d44e889c5137226b44c48965122223b444c885d1072205440487fd0fe21f343d4876d0e621c9438086f50da21b14350867d0cb218d431485ed0b9216342c08545)) else (if j<6 then (0x4302301074c604403b0380b713280aa08210ca07a063042032023010703821e01861000c00a008404200c908907b0430230106032c1e418c1040c408c041c3181100ec0e12dc4ca87a02a820943281e818c1080c808c041c1106a4068062440820613e1a9112110101106a406806040388b70a511000c00a8090082011029406806040380ad01800c00a144f86a444844040384b70a511000c00a409008201102b447806806050440a501a018101102b4478068062440603801800c00a100e029406003002850440ad11e01a018410180e12dc29444003002902402080c30ba0b71af8081430c2e82dc87840c30ba0b71af41e140e12dc294440030029024020813281e81891080c8089041c4c9079061441031021411400803903213121820c2086001c4ca07a062442032022410713241e41851040c408504500201200c84c4888879800604803913102e0280262a561ea08240ec8d088844003803081881080b741e018c1000c00a008804200e0294060030028020643813402211440a408106104208e026c05024c82882201a01080410ab022016014093406404201048d008806005805044081880440ad01a018014110180e029406003002802064384b74a509b40a409408487220e22de29426e02a02602221c803222221e610608604180c9878861840830821810703222221ea10a08a04180ca878862840830822810713241e41840c408144f82b4448440413e1a911211018f808184f86a444844063c50380a501800c00a140e029406003002850380a501800c00a140e029c060030028504411e01a018101102b4478068060820603b0ad0a500e00c140e0060030028403801800c00a101100ec0e22dd0205832a1e080ec29c06003803082060380a501800c00a008188e20d0050828822018604183402231e0160148061c8e20d0088c7882882201870382b70a501800c00a209008200c8888879800403221820c208600140c888887a800403221820c208a001400440ad01a018910140e0480060030028020603811e01800c00a008180e0478060030028020604411e01a0182081451c068038028820513e1a9112110100e0294440030028020613e0ad112110100ec478038031020504411e01a018408141106a4068061440513241e41851040c4085041e08b07a053042022010681e810808804110cb07a063042032022010781e8108088041207a04202201040b302432001681420aa08006302240da08ac7a052822012c00781e8108088041207a04202201040262a521829720c28b2081e07a042022010481e8108088041207a042022010441e4104084041207a042022010481e8108088041207a042022010441e4104084041009929506125d03122d020742251e4145104084045001e08a47a052442022010603402261e01440800) else (0x20c04440109b41400c0c26c830201801420c0c020120904478060200c0429c030211e0189100c830120c04030101404060050211e0180a030101804060830209b01820c0c0e02942004c81038040004c8080213200a08080028200a04080028200a040801000281028798102248838036032120140c1e0448002820380b7080281030201132c080a11c8e40c842840c603808828120a0609810000000082010182080802010a700c0826c06003030a709b4180c2ac26e068309b01801420c12088820241420808020c04020c0483010146080802010026f02b020309b414082ac29e06830a700c080301000414a0808061050830380806028103880a0a080181e06028103880a084ca028212080a080000c888887980040322086000c4c287a8203030781c18c0c080c908907b0330205032c1e4080c0e0113282609810180a068201a1e06028112080a0a8201132a0808062020201891008000830111004020100a04060141400c0883810180400103010ab20e082ac10140406005028080406010ab20e082ac181e04080a04002080100001804080a040048040e5080202080113204000082005080113241e4080f020141e4085000d87a820260805878100001878142604088030202200c08020e04041a04020e0402010180483810026d820220e043182dc2028798202a0806820100c04062440200c040301014040501000601a08058318202832061201a1e060e41a0804000c06052030200c06112068200c040301000a0aa0808080a06028160805820113204000000060c040a18a0c080020501000008ec838200088100050100000002028100000000080a048ec838200000828100000000000013e1a90a5112110141102b406806244054c604403b038132a0818098878860830820c00603b8380a711000e00c80a808210e32dc26d02b02502060440ad09b01a01811020ca08220e32de29602b026020623809b01420a208287806804208e0a94088828820a1d019010803b0a701800e00c140e029406003002850410ab02231e016014806804208e0a94088c7882882201a01080410ab0180160142062041c1102b46a406806005060382b70a501800c00a209008201102b406806084202060384b70a501800c00a4090082011030c2b426c068064061051440832820b0382b70a501800c00a209008201100ec0e12dc4c087a02070382b70a501800c00a209008200c908907b0430230106032c1e418c1040c408c041c0cb079063041031023010703242241ec10c08c04180cb0790610510))))
def genIndex6 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (0xe80c905822a70b28920907b02730108137c00104fe1514527c000097626465f100778004745c1cbc0078005431e003c006a83710444a3c007800f001e00252ca010d03af1f3c0078006482a4df047780033272114c5b88ba54346631555806690eae8bfc00780084f6c2ef412c86cf001e003c0078008825e00012d685cb11f2aa790c8881f0014a0bc004a16f51821bcc04f800f000c493055709160ca000bc00783ff000426fc00727d310fe003058002be4ff622a446780034d4a03642d6a46508cc103515f800f000a95d41c6a1e912660f000d487be2bc02f042fa88d70c4087f53f38b330aa20ee540782c512be003c9ea84940cfc1de0c43863c10ac12cd33f976014b217bc003029f001827fc0022bdf53fe003c0070be41528283c00306ef00141a00a77800f001e003c0010b2f001e002d9fa191c420e267c00714292e4a0cf8c55073f001e02bc007800f001a176550f800f00fc2e3c005130f0000a21c0a7800f0010143c0078008184c033c0032477173e8cd155780052e9e00115278006321e0004402074f001e003c00603ef02c26fbc00681c501e61c3c007800c041e003c007800d46246efc00105210ade003c0038b17509e001497f8006243e003c001039205f008bc608831f0006098445c800f0000a04486f800f0004a8f95e2a05f001e003c001051f001e00205ec25b254fe003c00784cf001e000960907af001e00018bf800515de00309df800f001c303c007800006f8900851c092d4cde003002780010b7e0015014858c121e00045ff800a13a01b7c21bac24003e63a82b9830909420d85561894f000818284b1b67f58040a9cacc961416b2520053f8007366a551435222cf001e002005a01b429eaa8bc002973416cc5b88d952a800274017c007800f001e003c11c22df00102b3c00281242728846d04f800f001e003c00481ee00de003098b95f042be0034a978a2f0008d5b5053834f001e00250a003d9743e003c007800f001e001d2c7800f000c29b4321044315be003c003048b4d240b644d7800b0e2e2d1808f800097d413b835d089f001e003c00780074688e8280cf8001157a887c0042a5c043e00040c7015f065e00085239ad32c820a20892061b083e003c0078006445e003c000ab5f000522ac578a5600a8a22180bf800257e61f7c00128914608ca811759570109e1e7c0068a1d24de003c007800f001869ac01f800a94de00384c018f526a21f043ff800910dc07f09b639ff001e66a01d7800c47fe0031a01047f001ad9801ac9200517e50e434f05350ede00144f016df001c883c21782460fd21e301778006139e003c00788304603108301020c1010461410410431d67950c224105800004100800f0851c000320028024340818018000000305b0c504028704100728008f10c041241002005) else 0x1e003c00691ef)
def genData7 (j : Nat) : Nat := if 20 ≤ j then 0 else (if j<10 then (if j<5 then (if j<2 then (if j<1 then (0xf605c660a78cbd02b00c14f196a1f054429e32d43e068853c65a87c0910a78cb502b80a34f196a05700869e32d3380c8853c643865db10a78c86ed3b6214f19021576c429e32041aed8853c640825db10a75cbac1390c14eb97581721829d722b02e43053a6486741a50a74c90ce834614e99219d065429d12eb120c90539a4a835db10a734910abb6214e69220d76c429cb2d38a640853964a835db10a72c910abb6214e59220d76c429b72eb04e630536e5d605cc60a6dc8ac0b98c14d99319d069429b32633a0d1053664c6741950a6cc98ce832414d69321576c429ad26412ed8853564c855db10a6ac9904bb6214b99419d068c296d2841aed8852d650835db10a4ecb08e9a26147b97582751828f722b02ea3051e6585741510a3cca8ce834614799519d068828f32a33a0c9051e25d6541950a3b4a906bb6214769520976c428eb2a41aed8851d654825db109f1c9b04032213e19801a324427c3244320a884f86488640d109f0c9101b2a213e192203634427c324402ca884f86488058d109f04c240b12213d193219054427a32643204884f464c80d95109e8c9901b12213d193201654427a326402c4884f42613058d109d8ca10c81a213b1942036344276328402c6884e9652829cf109d2ca50539a213a594a0a63c4274b29414c6884e96528294f109d2ca50529a213a594a0a13c4274b2941426884e96528280f109d2ca50501a213979850c43c4272f30a1886884dce6105017109b8ca90c81a2137195219024426e32a406c6884dc65480d89109b8ca900b1a2137195201624426e130a82ca884bce616701910979cc20c036212f398418064425e52d43e0a884bca5a87c0d109794b50f812212f296a1d054425e52d43a06884bca5a87409109794b50382a212f296a07034425e52d40e04884bc64787580608f9cc2ce032211f198ddb054423e331bb6068847c66376c09108d6ca706b90c11ad94e0d7214635b29c1ae42846b652829cf518d6ca50539ea11ad94a0a73c4235b29414e73046b652829ce518d6ca50539ca11ad94a0a7384235b29414e68846b652829cc608d6ca505398a31ad94a0a7314235b29414e60843ee61670191087d4c0ce834a10fa9819d068c21f53033a0d1043e663679806087bcc2ec3b6210f7985d8764421ef30bb0a78843de617614b1087bcc2ec21e210f69899d160421eb30bb0a78843d6617614b1087acc2ec21e210f597a1853c421eb2f430a58843d65e8610f1087acbd0c0ae210f597a1813c421eb2f430258843d65a87c151087acb50f81a210f596a1f024421eb2d438a78843d65a8714b1087acb50e21e210f596a07758c21eb2d40eeb1043d65a81dd41087acb503ba4610f596a07730421eb2d40ee40863859d8201910c68b3b06032218a57661232c430e2cec280c8843ce616701910) else (0xc8863c59d8201910c78b3b0032e218f16760063c431e2cec00c58863c59c80d9510c78b3901b1a218f167203624431e2ce402ca8863c59c8058d10c78b3900b12218e967608068431d2cec100c8863a583835c860c73c1504bb6218e576a0a73c431caed414a7886395da8290f10c72bb50509e218e576a0a03c431caed410eb886395da821cf10c72bb50429e218e576a0843c431caed4102b886395da8204f10c72bb50402e218e576a0803c431caecc14e7886395d98294f10c72bb30521e218e57660a13c431caecc1407886395d9821d710c72bb30439e218e57660853c431caecc1087886395d98205710c72bb30409e218e57660805c431caecc10078863959e8298f10c72b3d0432e218e567a0863c431cacf4100d8863959d8298f10c72b3b0432e218e56760863c431cacec100d8863659d8301a10c6cb3b06032218d783a0d76c431aaed418eb886355da831cb10c6abb506296218d576a0c15c431aaed41825886355da8301710c6abb506016218d57660c75c431aaecc18e5886355d98314b10c6abb3060ae218d57660c12c431aaecc180b886355d98300b10c6ab3d0632e218d567a0c62c431aacf4180d8863559d8319710c6ab3b06316218d56760c06c4316aed424658862d5da841cf10c5abb50829e218b576a1013c4316aed420078862d5d9848cb10c5abb30839e218b57661053c4316aecc20278862d5d98400f10c5ab3d0831e218b56761063c430f2cec280d0861e59d8501910c3bc2d0abb6218758521576c430eaed428e78861d5da851cb10c3abb50a21e2187576a1413c430eaed428258861d5da8500f10c3abb50a016218757661473c430eaecc28e58861d5d98510f10c3abb30a09e218757661412c430eaecc28078861d5d98500b10c3ab3d0a31e2187567a1462c430eacf4280d8861d59d8518f10c3ab3b0a316218756761406c42f872a98264885f0e4d804c910be1c9a08992217c193dc132442f832782a64885f064f044c910be0c9d00992217c1938c132442f832682a64885f064c2740910be0c980d192217c1920dd03442f83211a264885f0640344c910bd0ca00d19221791940dd03442ec32a13a04885d8654068c910bb0c90ae82a21751950dd03442ea3262ba0a885d1654344c910b714b6e1192216e296dc132442dc32c13a04885b46583740d10b62cb068992216719615d05442bc323302e430574646605cc60ae2cb868992215959111d344c2b1b29414e630563652829cc51ac6ca505398a158d94a0a73082b1b29412e630563652825cc51ac6ca504b98a158d94a0973082ae52fc2a0a8855c65f509c650ab8c8cc0ba8c15699215d05442ab3262ba0a88547654474d130a79cc2ce032214f397605601829e72eb04e23053ce5d605c460a79484ce8b0214f19899e064429e32fb04e33053c65)) else (if j<3 then (0xc2ce0346488738581729c460e70b02e4b88c1cd3035da03c439a522b02e630734645605cc60e68b3d0603221cd16760c064439a2ce982c688734581739c460e68b02e6b88c1cc960a0973183992c139ae430732581825cc60e64b02e7390c1cc9605cd72183932c13a2e630726581745cc60e4ba1aed21e21c95435d843c438e60abb40b8871ca45605d460e38c8ac0ba8c1c7167a14064438e2cec280c8871c59d5059510e38b02eb388c1c71605d5711838e20abb00b8871a582755c860e34b02eb390c1c69605d5721838cea4bb4a588716582755cc60e2cb02eb398c1c59605d5731838aea6bb4a7886f0a498301910de141b0403221bc19260c06443783074100c886f060d8201910de09870899221bc13060a6344378260c14a6886f04c18290d10dd1b830919221ba310612328437460ac2464886e8a41848c910dd14030919221ba2306123244374440c2464886e8819848c910dd0c830919221ba180612324437429182464886e8521048c910dd0a420899221ba1306123244374240c2464886e8415848c910dd00330919221b928460c0644372308c180c886e450d8010f10dc8a1b0021a21b86488d13244370a901a264886d8a158201910db0c2d0403221b6185608064436c20ac100b886d4a158301910da8c2d0603221b518560c064436a20ac180b886c550d8510f10d8aa1b0a21a21ae367608064435c6c2c100c886b8c81869c620d714330403221ae167608064435c2c2c100c886b84198201b10d708330403221ad36760c064435a6c2c180c886b4cc1869c630d694330603221ad16760c064435a2c2c180c886b44198301b10d688330603221aa67661232c4354aecc2465886a550d8610f10d4aa1b0c21a21a7367614064434e6c2c280c8869cd41869c650d394330a03221a7167614064434e2c2c280c8869c4198501b10d388330a03221a710561805c433c50ec100c8867899d8201910cf0b3b04032219d28760c064433a4cec180c8867459d8301910cd3bb309196219a7766123244334ce2c2464086695d9848cb10cd2bb309192219988750d044c332a86c38878866550d8710d10cb943b0a0322197267614064432e2cec280c8863ce616701910c79c3d02b00c18f387605601831e70dc02ec8863cde36701910c79b46ed82a218f368ddb034431e6d1bb6048863cda26701910c7948f0eb00c18f287d83654431e50fb06c68863ca1f60d8910c794350e032218f28061a719431e500c34e31063ca017614f10c79402ec296218f2805d843c431e500bb02b8863ca017604f10c79402ec096218f19899e064431e323c3ac03063c61e86c4210c78c02ec3ae218f1805d873c431e300bb0e58863c6017614f10c78c02ec296218f1805d843c431e2cf400cb8863c59e8018f10c78b3d00316218f167614064431e2cec180) else (if j<4 then (0xe654436b306a86a8986d660d5055130dacac26b82261b5958417344c36b2a7c320a986d654f8441530daca9f0282a61b5953603544c36b2a6c06a2986d64d58090d50da69ab0521aa1b1d43614435435e700b2ac6886bca190510d10d78c320a21a21af1688195344353a86c3086a867ca1d0510d10cf8c3a0a21a219f180dd9534433e300bb2a68867c5d581c1130ce6c2b05398c19cd856097318339aeac16689866750d8710d50c7acc2eca9e218f5985d905c431eb30bb2078863d655869c630c7ac9b0d38ca18f58560d76c431eb00c2aed8863d601835db10c7ac02eca9e218f5685d953c42fc73082a64885f8e51054c910bf1c9a0a992217e39241532442fc33082a64885f8661044c910bf0cae08992217e195a0132442fc32b18264885f8656204c910bf0c9a0b192217e19341532442fc32541a0a885f8649054c910bf0c9208992217e19201953442fc321aa264885f8642754c910bf0c844a992217e19081532442fc320aa464885f8641544c910be9ca260a9a217d3924c153442fa7209b2a6885f464f0454d10be8c9d0a81a217d1939d503442fa32732a06885f464e5054d10be8c9c60a9a217d19385503442fa327032a6885f464d05cc910be8c9a0b21a217d19341543442fa32682a64885f464c0654d10be8c866ea9a217d190cd953442f932529a0a985f1e4d544c910be2cac68992217c5950d132442f8b27aa264885f164e754c910be2c9c0a992217c592cdd53442f8b259b2a6885f164b3154d10be2c9660a9a217b19401953442ee728a82a6885dce415654d10bb8cae08a9a217719594153442ee32b182a6885dc6560654d10bb8caa08a9a217719501953442ee321abaa6885dc6435654d10bb8c86a8a9a217599594d054c2de720b2ac6885bc6576058d10b78c9ec0b2a215f29781953442bcf24c2aec884fce610590d109f9cc20aa1a213f398414434427e728c02a6884fce498054d109f9c830ca9a213f198c11534427e3313aa06884fc6626540d109f8cc40ca9a213f19854f024427e330982a6884fc66105cc9109f8cc20b39a213f198416634427e33082c86884fc6610550d109f8cc20a992213f198414434427e330826a6884fc661044c9109f8cc207a92213f198019534427e32bc2206884fc6578240d109f8caf00b1a213f195a02434427e32b40286884fc6568010d109f8ca70682a213f193e09054427e327c02ca884fc6468090d509f8c8d00a1aa13f191a00435427e321c3aa6884fc6438654d109f8c8708a9a213f190e09534427e32142c86884fc6428550d109f8c850a21a213f190a04435427cf24c3aca884e7e614310d508f7c930eb2a21f834341132443e82a682a6488738c097680b10e7148ac0b90c1ce26781a324439c322b02e43073859e8201910e70b3b0403221ce167481624439) else (0x21f6150d5132443ec2a0aa464887d8541544c910fa9aba60a9a21f53514c153443ea66ea82a6887d4cc55054d10fa902a60a9a21f51574c153443ea2a682e64887d454d0590d10fa8a9a0aa1a21f515341532443ea2a2982a6887d45433654d10fa8a826ca9a21f513754153443ea262a82a6887d44c35654d10fa8986a8a9a21f513055953443ea20b982a6887d44153054f10fa882a60a9a21f4553d5132443e8aa6aa264887cc5150454d10f8ca9a80aa261f1943541544c3e2aa89aa86887b459d3058d10f68b1c0ca9a21ed1614c163443da260b2ac68879c59d5059510f38b2c0ca9a21e716154165443ce2ac82ac6887955953654f10f2ab2a6ca9a21dd130dd953443ba260bb2a6887715cd754c910eb8a9a0ab8c61d7150dd953443ae2a0bb2a68875c541545c630eb8a82a6b8c41d59574c153843ab2ae982a68875654d05dd130eaca9a0bb8a61d593754153883ab26ea82a7087564dd5054d10eaabaa6ea9a21d55574c553443aaa6ea8aa68874e55d4055130e9ca3aa0aa461d3947541544c3a3aaea1aa89874751d5355130e7933c0ca9a21cf19559c064439e326b380c8873c6417641710e78c82ec81e21cf17641503c439e2ce82ac68873c59c0654d10e6cb3a60b1a21cd960615731839ab26bb2a78873564d7640f10e6ab1aeca9e21cd5305d953c438f2cea82ca8871e581835d460e3acaaeca9e21c75955d905c438eacabb2a78871d5417654f10df14120aa1a21be190611324437c300c2264886f8601254c910df0a830529a21be120615324437c240c2264886f8417844c910df082d0521a21be105a08434437c20ac2464886f8415844c910df082b0539a21be10560a634437c20ac1486886f84158284d10df082b0501a21be105608434437a32ac180c886f46033654d10de8c026ca9a21bd1804d7324437a3009ac86886f46013550d10de8c026a99221bd13854f024437a27081ea4886f44d581c1130de89870ca9a21bd130e11534437a261c12a6886f44c18654d10de89830b99221bd130616634437a260c2c86886f44c18550d10de89830a99221bc90560b344c378a6bc2264886f14d58290d10dd8a4209a9a21bb1484113244374b2ac2464886e964d848c910dd2a42a919221ba5485513244374a6ac2464886e660d4055130dcca1b00aa261b99436004354372a86c2886886e550d8110d50db9ac20b21a21b7358415434436e6b082886886dc64d8501910db8c850a21a21b7190614434436e301ab2a6886dc6035454d10db8c02aca9a21b715854f024436e2b082e64886dc561059cd10db8ac20b31a21b7158416434436e2b082c26886dc5610580d10db8ac20aa1a21b7158415324436e2b082886886dc5438654d10db8a8708a9a21b7150e09534436e2a0c32a6886dc54184d4d10db8a8307a9221b71506)))) else (if j<7 then (if j<6 then (0xcaaec81e21cf59559d634439eb26bb20b8873d64d6759510e7ac82eca9e21cf5765d5634439eaceb2ae68873d59d6544d10e7ab3a2ab1a21cf5615d5634437e72cc02a6886fce518054d10df9c9300a9a21bf391601534437e720c32a6886fce1e0654d10df9c02eab1a21bf198416434437e33082a86886fc6610510d10df8cbb00a9a21bf196601534437e328c02a6886fc6498054d10df8c3c0ca9a21bf187415634437e30a82264886fc6118341510df8c0a0ab1a21bf180619534437e300bb2a6886fc601544c910df8c0286a9221bf180459534437e20ac2264886f9e498759510df2cab0899221be585611324437ca4ac2264886f6e4d8055130decc026ca9a21bd9306195344379a6ec1486a86ed521544c910dcea1b0e21aa1b7980559534436f2b082a86906de5418654d10d7ac3acab1a21af581595634435ead0bb2a68867e61d0558d10cfcc02eca9a219f79161d534433ef02bb2a68867da617654d10cfb3c2eca9a219f5985d9534433eb0e8b2a68867d61d1558d10cfac2b06bb2219f5815d9534433eb02baac68867d5e17654d10cfabc2eab1a219ef9261d654433db24c1ee4a8677e6175cd130cefc9b0eaa2619dd3850f72542fe728c1a0a885fce490550d10bf9c830ca9a217f39059573442fe331032a6885fc6600654d10bf8cbaca81a217f19581973442fe32aa1a04885fc64e065d510bf8c82a8992217f19050d52442fcb30aa264885f9649544c910bedc9b0882a617d5935d953442eeb2abb2a6885d7e4d7454d50b7acb2eab1a216f59645563442bef2ac1aec8857de4d855d910afacbacab9a215f59759513442bbf26c22ea9857764d7654d10abecaaeca9a214fd965d5634427f720c32a6884fde5d8654d109fbcb30ea9a213f79561d634427ef26c3aca884fde458654d109fb4c2eca9a213f5985d9534427eb30aa264884fd65f8654d109facb70ea9a213f596e05534423ff2ec32a68847fe598754d108ffcab0eb1a211ff9460f725423ff26c3aca8847fe4987551308fecc2eca9a211fd9850f725423fb2dc0aea9847f64b845d530fe19ba0a99221fc2954c132443f852682a64887f094d054c910fe11026a99221fc20341532443f832a98264887f064d054c910fe0c046899221fc15341532443f826e82a64887f04d7044c910fe09aa0899221fc130d5132443f82613aa64887f04c2254c910fe09830899221fc1305d532443f8260aa264887f04c1358c910fe09824a99221fc1204d532443f820b1a264887f0414344c910fe081c0a99221fc10341532443f429082264887e8509044c910fd0a02a919221fa14055132443f268682c86887e450d0510d10fc8a026aa1a21f874355132443ec6b082a64887d8d4d054c910fb1a920a99221f615841532443ec2a682c64887d854d054c910fb0a920a992) else (0x2499124a492354911a484523fe91e248e6c46c22327117688acc44fd224a110ac8784437a219910ba88544425a2103906fc821240c1203c900f07f223f491f808fa347ca03e131eeb0f6387a8c3cc71e450f13477c83b7b1d890eb2875043a0e1ce30e5f8725638b71c2c8dfc06f2437291b658d9886bf235b11ab48d3d4695a34651a090cf2866c23303194d0c8c463d2318b18910c33c610e301317e58be0c5e762ef3171e8b77c5b022d1816578b11857a42b7415960a9d85404294c146c0a190500c27be138409a504bbc256a12758928c485e23bb119e08b4c44a821bf10a0082d8406e1fb80fa207b403cce1df30ed58758c3a361ca70e1986efc36961a8a0d00066e032e018fc0c44060502f5617420b6c859942be2157d0a9a851fc28161397099184ae824a211e808b4843d420ec100207c703c681d4c0e3d06e48355419c20c6205ec02e4016900b00055c029ec146609d504bb8246411b8087e041001f080ec807060354019800c3005d002c9815580a3204a5021e00f200716034e018880b50052e025a00f3005c801d0007400007f8661054c910ff0ca20a99221fe19341532443fc30a82264887f8601544c910ff092a0899221fe12055132443fc240a1aa4887f8415844c910ff082a4899221fd1954c153443fa32682c86887f464d0550d10fe8c3a60a9a21fd1804d953443fa26f032a6887f44dd8054d10fe89aa8681221fd13541132443fa260c32a6887f44c17654d10fe8982eab1a21fd13055132443fa260a1aa4887f44c11654d10fe89822ab1a21fc5858d132443f8a6ac2264887ec501544c910fd2a42a899221fa54255132443f332882a68987dc6515054d10fb8c9aa0a9a21f718754153443ee300ab2a6887dc55e0654d10fb8abb00a9a21f715454d02443ee2a0c32a6887dc5417654d10fb8a82cab9a21f715059513443ee2a0aa264887dc5414354910fb8a822ca9a21f695241543483eb30ea9a0a987d654d8441530faca9a0ca8a61f595341543483eb2a09b2a6887d64c15654d10faaaba6ca9a21f555355132443eaaa29b2a6887d54dd5654d10faa98aaca9a21f1d544d543483e3a8e9aa86a87bcd817558d10f79b02cab9a21ef16881953443de2ceb2a06887bc59d0558d10f78b0a0ab1a21ed963419514c3db260b2ac6887b558d7654d10f3cab20ab1a21e75655d953443cbaca9b2a68877c819755cd10ef8c06eca9a21df1805d953443be2ecbaa068877c5d9055cd10ef3c930abb221dd9305d953443bb260baac68877564d7654d10eeab9aeca9a21dd53745953443baa62bb2a688767e51754d130eceba26ea1aa1d79505d953443af2a0b2ae68875d6557654d10ebabaaeca9a21d755745953443aeaa2bb2a68875755d3654d10eaea9aeca8a61d5d3755953443a7f28abaa89873e59d0558d10e7a)) else (if j<8 then (0x403fe010100017fc6bfd15fdfafe9f7f15bf735fadefd1c7e6fbf25df85cfbd07dbebecd5f5dafa9a7d18be74df2d4f90c7c623e1c5f03cf7b57ba63db8ded0af61c7adf3d581ea1af4ba7a33bd051e756f34d7977bca45e424f1ca78b63c439e1a2f05d77ffbbe85de86eeda77493b84ddb6aed627687bb299d8a6ebf575c63ac8dd58aea7d75153a731d29ae8fa7448ba0cdcfaae777738cb9a69cc36e59c728eb92d1c896e3ed71c238c99c564e23e70eab85b1c1dae084700db7f4dbf00df436f6d37a1dbc52ddcb6eb1373b9b920dc486e0036ee1b6e0db076d44368a9b3aed9796c883629db050d7a96b9535b05ac84d5ce6aa7b5341a8b8d41469ebb4db9a5f4d2916924b4805a304d12f686e34225a040cfcd67c2b3cf59d66ce76670c336e99ab8cd09665b3318d980acba7659f32bad951aca2f64e8b25cd9214c8ac6432320718f7cc760638131a918c8cc5fe62d03156189dec486620eb0efd86d8c30e61583094983d2c1a160a1b0395810ec0295fe5afdb57e1ebee85f3a2f9617bb2bd2e5e732f1c977fcbb535d85aeb0d745cb9d05cc42e50171f0b8845becade456e92b6bf5b3bad8bd6b8cb57e5a852d30968f4b43259f52ce316646b2db5933ac6f162e8b12c58462c1115ff8afb457b62bc915db8ae7e571b2b7b95b4cad48566fab25d5846abdb55c9aac7d5556aa3754e1aa4e551a0a86753f9a9da54deaa66b52e5a95314984a44e51dca8cbd458ca23c50ce284cd41d6a0a35017a7eed3e629ed34f45a790d3bf69db34eb5a748d39b69c934e1526ed936849ac34d3da68cd337e99404c7c262c1307897bd4bbaa5cb52d72963a4af9256a92a5694a14a1c24f1126a092d14944a4905239a914e4883242f920ec902e47dd23c3d1d8e8e5346d4234a5196a8c4145c5a2bad15048a0e44cd2254911bc883343da21d010d2a864d42eca159509e2847d4204a0e55060082974111a076d0326814b4071201e500207f9c3f941fad0fcd87dc13ea69f414f97a7c753e0b9eee4f6b67ad13d341e7fcf316792d3c5c9e16ceffa779f3b8a9dab0ec8675b93aa81d39ce93e742b39e11cd64e5b4727c390f1c67ce28270ee384d9c0f4dfbe6f8c379c9bbc4dd526e2a36e09b560d9b26c5a36091af28d6d86b0e35631a9f8d46c69ee34c81a49cd192688c341719f40cee4672a3371199b8cc0a65b232af99404c95c645b320998f2cc706633b316e98a54c49a620530de98550c1ec60b9302d97ff4bf6a5f572f8217a98bca65e0b2ed117568b9f85cb42e3617038b7605b682d7a16a2cb44459cf2cbe16478b19658782c1815fa0af4057582b7d15ac8acd456222aed155f0aa3c54e12a4195094a7ba539529a114b38a48851c528a3142f0a04e4f7c279a13b009cf04df926c29347099a84c8c261192f6c97264b4b256b9298c93b) else (if j<9 then (0xa008603e04404c04906008683d042044048002c1e82102202400160f410811012000b07a4ec182230320448720c414811507a4ec1422303084c04906408904c47e0848f8190224390620a408a83d042044048002c1e82102202400160f410811012000b07a08408809000583d042044048002c1e82102202400141b03284507a0c41482103204404281b03284507a0c4148210320440428258424720d81a82c44d0880e414c11010c06c0ca1141e8310520840c811010a06c0c91121e4308510820c410810aaf7d57b4ebd6f5e9baf3fd7962bc635e15aef1d76c6bb2b5d79aea9574aeba095cf3ae6bd731ab93f5c6dae1dd7052b7db5bdcaddad6e66b6e55b40ad8756b72b56b5a8ead33d6902b41d59e7ace5d66beb33d596caca2d64a6b21b58dbac5fd628eb10f5860ac17560a2b0455811abfad5f92af9157acabcdd5dd2aeb15731ab8ad5c12adbb56b6ab47d5976ac835630ab0a5580eabb9559faac1d5572aa6b550eaa73d52d6a949549eaa3bd519aa8ab5444aa0ed5032a7e153dfa9dc54e46a6eb5359a9a9d4d36a68f532ba98d54ba2a5575279a923d4856a3f351e8a8ebd471aa36b5183a8ae54502a2755108a87654342a17f50aea84ed41daa09f503ea81153fee9fa94fc3a7d953e5a9ef54f5ea7a6d3cc69e154ee3a763d3a2a9cb14e31a70ad37e69bbb4db6a6c7d35a29a994d46a6955340e99b94cc0a657d324e98c34c45a61fd308e980f4bf6a5f2d2f26975b4b9ca5c052dbe96bd4b2ca58852ba695b14abca550529ba94bb4a36a507d2776939949bba4cfd260e92e5494ba497d247a920548e6a46ad22e6913b4876a422520ce90454811a40051fbe8fbd47cda3e3d1eda8f354773a3b151d728e814724a389d1c0a8dcd46e0a367d1b268d7146a7a350d1a168ce94663a32ed17a68b434543a272d11c687e543aaa1a650bba84df41fba0c9504a6816b40419fe14fce27d893e509eee4f5a279d33c8b9e16ceee676753abb9d18ce72272bf39019c51ce1426fcf37949ba64dbba6d2136279aea4d5ae6a1b34af9a1dccfa26715332c99674c996640f31a998ab4c40e6109302697e9cbdd65e2f2eb997334b8225b552d419671cb216580d2b87959a4ab5a54f12a0494bd4a4ca517d286093f0c9e664e6126d2933a497d64b45254f927e4924e489723f891c7c8c9a4591225f9100c86ba42a120f29044c80da3f9b1f6f8f88c7ace3cab1dec8ec74743e398f1c748e1bc6fbe37651b3e8d704692e33af19798c934629e30a917ca8bab45bb62d4b16268ae9c55d62a0314828a17c4f4626d112c8892fc47da231b11198852c40f21fa70f6a8780c3a361c5f0dbb86aec33fe19430c4e860342ea2167f0ad68536c289613a509698485c225e108907f183c9c1c520d6d064282e1c156a0975042581c840bc204cd01d180b4) else (0x408610a21041882102401802223c0508800c2100180210228182af23c0608800c01402083104204583035e0600600a01030af23c0608800c01402083104204503023c0608800c01402083104204503504787c0a91481121c03005c05804b06c0931001622902243806c04483484c4880e1148130224390620a410b0941041a0b3c604888a40a813022439062086c380458780e1148130224390620a410b8712dc9a022c3c4520540981121c83104301a823c3e0548a40890e01802e02c02583606a093100162290224380600b808b06808b0f01481121c03004c05800a06808b0f01481121c03004c05800a0700985281812e03045809010483816e2940c09701822c05009010503003c04004004004303035e0600600a01030300440500600600830af23c0608800c0140208310420450af0444780a11001842003004204503023c0608800c0140208310420450300444780a11001842003004204503e0700c1578220400788c1142244408610a2104188210244190af0408780921001482003204004800c06007808008008008606007808008008008603f0780941001502003404005000a0410780941001302003404005000a0410780941001502002c04005000a03f0780911101442403105004482023e0488880981001882802241011f0244440510900b010011207e0f01282002a0400680800a00140820f0128200260400680800a00140820f01282002a0400580800a00140ca0f410811012000c3185e8b71660c857a2243c8610a21041882102002400802043c0490800a41001902002400502043c0490800a41001902002400502043c0490800a4100190200240050330458780a40800c01301600241a821c3a0560480600b80b00920d010e1d02902003004c0580098720870e81c22b02a04c8890e41882970e015821c3a4520540890e41882140d411e1f02a4520448700c017016012c1a022c3c0520448700c01301600281a823c3e05604c8700c01701601281a022c3c0520448700c01301600281a022c3c0520448700c01301600281b024c400588a40890e01b01120cc1161e0290224380600980b00140d410e1d02b0264380600b80b00940d010e1d0290224380600980b00140d01161e0290224380500980b00e002c190300408780921001482003204004800c06007808008008008606007808008008008606007808008008008606007808008008008603e04404805004283204004805006004321e53a8614ba0c51682143908794ea1452683145a04506402654a84147a0c516821439047888108208400543ca750c297418a2d04287210f29d428a4d0628b408a0c804ca950828f418a2d04287220f49d83125e0648b81121c883d2760a49381922e0248320134a582123e0648b81121c883d2740880900a008603e0460448700))))) else (if j<15 then (if j<12 then (if j<11 then (0x520448700c013016002819821c3c04e0448700a013016002819822c3c0520400600980b00120d410e1d02b02403005c0580490680870e81481001802602c00483304387809c0800a01301600241801e02002002002181801e020020020021a1781e02002002002181901e02402803002181901e02402803002181c02d15205c0600a010383243c84104204400304707c0e01a0320608890f2184288410620840800900200c00f010010010010c0c00f010010010010c47888108208400518c2f45b8b30642bc120200340580900e014018011e0c00f010010010010c0c00f010010010010c0810f01242002904006408009001507a08408809000583d042044048002c1e82102202400160f61d02202402802180f811013013018021819020c3c04b0800ac1001b02002c00581f02202402802140f811012014010a0c4151a904c694911a123c6749062098d291832e430c590830e48312446848a19321862c82183241801e02002002002181801e02002002002181802083c04a0800a81001a02002281801e02002002002181801e02002002002181f03816e0c01102003c38300448780a2100188200300440450266444618a10c21061d82100a81312223c6750e314618c10904cc888c314218420c3b04201c826a3d0628840c8110128012098d291832e430c590830e40310546a4131a52446848f19d241882634a460cb90c316420c3920c00f010010010010c0c00f010010010010c0c01041e0250400540800d01001140c00f010010010010c0c00f010010010010c0f81c0b70600881001e1c18022028030030041815026244478cea1c630c318412488d09143264318410430640310546a4131a52446848f19d2418922342450c990c316410c1920c00f010010010010c098d2918620430c590830e403104c6948c19721862c84187241c02d15205c0600a010383003c0400400400430300410780941001502003404004503203c04805006004303003c04004004004303003c04004004004303004405006006008303e0700c01102003c8610a2124208310520840c81101200998f11832e430c590830e412263c450c990c316410c1900c4131a523065c8618b21061c9062488d0914326430c590430648b30450780a41001001802402245982223c0508800800c01081100281f03836e0c0d782204007880606bc0c00c014020617a2dc578220400788c1142244408610a21041882102405791e0304400600a01041882102281f0380600881001e230450891102184288410620840900604780c11001802804106208408a0600888f01422003084006008408a07c0e0db83035e0881001e201802202803003004185e8b715e0881001e2304508911021842884106208409015e0888f01422003084006008408a07c0e0180220400788c1142244) else (0x316420c39307a4e811013420028021c0f811013422024830043c1e93b05249c0ca11012419107a4e811013420028021c0f811013422024830043c1e93b04204404800341e82102202483800341e93a04404805004301f02202602483004341e93b05249c0c917012419107a4e811012014010c07c0880980920c010d07a4ec10811012000d07a0840880920e000c0a81342283d2748e518a1942098452860a49381942202483220f410811012000a0aa5482694b08a50c1e93a442294305249c0c91701241900c60f410811012000d08a50c14a2103304404906401f0234420448700a008783d2760c51081922e04487200f811a21022438050043c1e82102243c0480030358452860a49381982202483240f81181121c028021a0f49d83125e0648b81121c803e0460448700a008683d04204487809000604d2960c51081922e0448720134a583125e0648b81121c80600780800800800860600820f01282002a04006808008a0620a8d482634a488d091e33a48480546a4131a52446848f19d240fd1e02302243805004381fa3c04404c04906008704d47a0848f81922e04487200fd1e02302243805004381fa3c04404c04906008783d04204487809000683d04204404907000603e0460448700a008603e04404c04906008604d2960848f81922e04487200f81181121c02802180f811013012418021a0f41081121e024001a0f41081101241c00181351e83125e0648b81121c884547a0a49381922e02483220f410811012000a09a52c1892f03245c0890e442294305249c0c91701241900c60f410811012000c0e08f018018028040c0d01101401822c030041c9f03b0702b48911001c03005008281311f0324440680c01402404005204404c0704c08f0182200300500800840880160e09811e0304400600a010010811002c1c13023c0608800c11602804004204400c0704c08f0182200304580a01021c0210220069470880ec1c0ad14e2949011e0340600700c014020f0640800900a00800861660888f01422002003004204400a0640800900800c008627c0ec1c1a9224440c780e01802804160e05b8a522063c0608b01402043942cc1111e0284400400600840890640800900800c00860640800900a00800861660888f01422002003004204483203c04805006004303204004804006004303203c04805006004303816e2948818f01822c05009010502323e0548880981001802c04204503804c47c0c91101b0300500981001481180c810012014010010c0c810012010018010c0e05b8a522063c0608b01402404140c80f012014018010d0bc0f010010010010d0bc0f010010010010c0e05b8a522063c0608b01402404140e0168a902e030050081c19822c3c0520448700c01301600281a821c3a05604c8700c01701601281a021c3a)) else (if j<13 then (0x248400520800c81001140c01021e0248400520800c81001140c01021e0248400520800c81001140c01021e0248400520800c81001142bc1021e0248400520800c81001140c01041e0250400540800d01001142f45b8af0480820f11a22c4488710a20c408d15e4800d11201c02a0410620448af0484800b11201c4280340420450af03c04004004004321e63a84104204400321e42082102303400321e53a8618820c410a1d82300250f29d428c4106308408a0d80120998f21051e83104287608c00943ca7408b10012c2002b04004c00a03ec7808b10410a1c02b04004c00a03ec7808b10012c2102283004c00a15e0800900a00c008608e0f81c0340640c21141e8310520840c811010011e07d0f0114200250400540800900148794e811012014010c07c08a0850e014010c07c08809408a0c010c8794ea1852e83145a0850e421e53a85149a0c516811419009952a1051e83145a0850e402a04d08a0f49da314528850ca11412801809a8f418a2103204487a09400984547a0a51081942202483a00483284507a0c41482103204404800503283d0620840c81101200100d81942283d0520840c81101200140aa5482694b08a50c1e93a402694b0624bc0c917022439108a50c1492703245c0490640bd16e0ca1141ea314528850ca1141280183181951e83144206408a09400906508a8f414a2103284404a00483e0700ca1141ea314528850ca11412801811c1951e83144206408a09400906508a8f414a2103284404a00483003c040040040043030041078094100150200340400450340448780a210010018022022418922342450c990c316410c19208d0f8154230224380600b411012012e1161e8314520640890f410804d48a0a61081902243d042011a1f02a8460448700c016822024025c22c3d0530840890f013001107a4e811012016820021c0f81181121c02d040043c1e93b0628a40c81121e821009a9141091f03204487a08441e93a04404805a08008703e0460448700b410010f07a4ec10811012000d07a0840890f012000c0990fc1842303245c0890e015012012c1c826c3d0624bc0c91702243920e4134a58318420648b81121c904c87e0c21181922e0448700a80900960e41361e8318420648b81121e026002e0f49d02202402802180f81181121c028021a0f49d83125e0648b81121c804d2960848f81922e04487220f49d02202402802180f81181121c028021a0f49d821022024001a0f41081121e0240018135228314520640890f410805409a1141e93a4728a50ca084826a450628a40c81121e821107a08408809000504d2960c49781922e0448720154a904d296114a183d274804d2960c49781922e044872018c1e82102202400181801e02002002002181802083c04a0800a81001a02002281882634a460cb90c) else (if j<14 then (0xe090110160288290400600870414700d01101602824d0520800c010b0682cc110a102824c0620800c01402083301a022a3c05049c0800c0128150028208340440600b0141264488840a810018021a1121c0ad1360680c0142244400640a81062380680880a20a410a1c03004241a0b30442840a0930188200300500820cc0941051c0340480899031e02c0510520800c010e1660898f0144100180230260048af03c0400400400430af03c04004004004303804c2940c09701822c0480810e503816e2940c09701822c0500810e503b1750e05391031e0380680c11702a04190e25bca513702a04c0890e40af03c0400400400430af03c0400400400430af03c04004004004303003c0400400400430af03c0400400400430af03c0400400400430af03c04004004004303003c04004004004303804c2940c09701822c04808241c0b714a0604b80c11602804808285782083c04a0800a81001a02002285782083c04a0800a81001a020028005a1e4208210230340030af03c0400400400430af041078094100150200340400450310410780941001502003404005000b06007808008008008606007808008008008615e0820f01282002a04006808008a15e0820f01282002a0400680800a00168790820860e811000c2bc0f010010010010c2bc1041e0250400540800d01001140c41041e0250400540800d010014002c1801e02002002002181801e02002002002181a02363e0560a209c1001802b0260258340470898f8158288270400600ac0980980e0130a503025c0608b01202090702dc5281812e0304580a012020a15e0820f01282002a04006808008a15e0820f01282002a0400680800a00168798ea10410811000c2bc0f010010010010c2bc1041e0250400540800d01001140c41041e0250400540800d010014002c1801e02002002002181801e02002002002181801e02002002002185781e02002002002185782083c04a0800a81001a0200228630bd16e2cc190af84507a0c4148210320440400478af03c0400400400430af041078094100150200340400450c617a2dc5983215f08a0f41882904206408808008f06808d8f8158288270400600ac0980960d05982464005a0a20ac1001981140d01131e02882002804604c05801412820a3806a0d1993316600b11342203905304005808804a0828e01b0350682cd9933084505304006808703805a4940b80c21602884808241c02614a0604b80c11602404087281c0b714a0604b80c11602804808285781e02002002002185782083c04a0800a81001a0200228630bd16e2cc190af84507a0c4148210320440400478360648890f21842884106208408800b0600810f01242002904006408008a08e0f81c0340640c11121e4308510820c410810011e0c410012014018010c2bc1021e) else (0x3003005008181c4340440600600a01101881862e85bc3081502060704c08f0100180280410220048382604780800c01402081100241c13023c0400600a01040880121121c02203c0680c210814403b8680780700c411018718c1101d83856f0c085108201c11e0200300500820440080704780800c01402081100201c13023c0400600a01040880124c80d00e014820810c0e0980ad14e2950f20a410404447029c5281a03082904100ec9a0ad0440380620820c403896e4780c00c01502404101111c12223c0680c20a410403896e4780800c01502404100e09912002003005008204444886508030702dc1281812e0304580a112020a865080227c0ec1c1a9224440c780e018028041651c2203b0702b4538a52404780d01801c030050083d0f21041081141a00181802083c04a0800a81001a0200228598242400588900a81001a02102282383e0700d01903084507a0c41482103204404004783283d04204404800303283d04204404800304a0820ec1b0341660c81842282903003404341b422a3d05288408809400806007808008008008606007808008008008643c8410428740880060600820f01282002a04006808008a08e0f81c0340640c21141e8310520840c811010011e0ca0f410811012000c0ca0f410811012000c11c2203b0702dc1b0320610620600a810603003c04004004004303003c0400400400430340448780a21001001802202241801e02002002002181c23043c0610800c01402002202281801e02002002002181801e02002002002181801e02002002002181801e0200200200218132a5420a3d0628b410a1c807209952a1852e83145a0850e4a1e53a8410420440030300410780941001502003404004504707c0e01a03206108a0f41882904206408808008f06507a08408809000606507a08408809000609411c630440820f81d83806c0c818422041078e06007808008008008606007808008008008606487908208408800606007808008008008606007808008008008606007808008008008643ca750a293418a2d02283201801e02002002002181801e02002002002181801e02002002002190f29d430a5d0628b410a1c816608a0f0148200200300480448af03c0400400400430b795f0780c4100180280400480450af03c0400400400430af03c04004004004303b47029c0c11001c03045a0a41050384602940c09701822c0500810e503816e8780c09701822c0500810e503816e2940c21001822c0500810e5034046c7c0a81441282003005008c0980980898f01441001402302602c0090680898f014410018023026004834044c780a0934100180230260050341660898f01412682003005008c0980180d01131e02882143806008c0980140d05982263c05049a0800c0140230260060c9180adc59b3275)))) else (if j<17 then (if j<16 then (0x20058382604780c11001802804004204400b0704c08f0182200300500800840880160e21a02223c0600600a0110189070adc5291e03003005209010483836f0780c00c01442404100ec1a02223c0500700c00c01090760d00a11001c03003004205b9af03c0608800c01402082102282223814e4780d0180284410520828a393223c0688900e01401881120ec1a0ad23c0500700c00c01090704c08f0182200300500800840880161051a02223c0600b01422081890888e05691e0340600a110414483815a0600600a010303814e0880c00c014020708e30c5d0b7010283815a0780c00c01402081100241c0a503c0600600a010384714a0780d00e01482201100e0568a50440800f20a410403814a0780c00c01402081100241c0a503c0600600a01021c8110028238a503c0680700a411008818c30c5d0b735e02060700880c00c01402060702940c00c01402060882b48f01a03002060760e01111e0300380600a01048b735e0780c11001802804104204400b0700800c00c01402043902201c0a50300300500810e383883c0600610b0140208390110619a90340640c510418820927c6f4d4912222440c7c0c810483816e2948818f01822c0500901021cb08830c538a523c0680c818a20831041651ce30a523c06a8900e418029044062c1c0a523c0628800c01402202120e05b8a58400600608b014024040872c1c0b714a0600608b01402404087281c0b714b0800c00c1160280480810e583816e2960f01801822c0500901021cb16e6bc0f01822003005008208408a0882b41101e034060618c1101d83803c283815a0780c00c01402081100241c0a503c2740c00c01402081100281c0a503c0600600a0104088012318618ba16e6bc0f0c1105681e034060880c2dcd781e0304400600a010410811002c2381e13a0680700a204383815a2941102003c27470882941101e13a0680c0e0e01281e13a0600600a01041c918c1101d83896e0c1040e318618ba16e2be040c318618ba16e2be0f0c2dcd7a260410780d11201c02a04106204644888f0ca1051e141c2b723c0600600a41202080890e09111e03406205408201c2b723c0400600a41202080890e05681a03102a040e0ec9a02201c032041061c2203b0712dc9820a41038382600780c00c014020811011e1901e0340380520880440388602b4528220400790520824630c31742dcd7c0a81038384600780c00c01402101100e09801e0300300500820440388680880c00c01402203100e2190200300300500880440388602948f01801802904808241c2b714a0600600a41202080890e05681a03102860770d01100e0190186070adc528100180290480820224380440780d01822102880770d00c01401c03205406201dc3415a0780700c211018816e6bc0f01801802804102201c0ad0) else (0x14a0630800c1160280480810e58441520880f01a03044205408241dc3815a26c4b8141264400700c8150220340438208c08682ac1131e02c0540a093c1101a021a8e15bc3484426c0a0934148250428780d010d0823011a0ab0440600b01502824c8860840c810e08830c569a91360680c81802844106608311c2b7868a941131e82882904a0850f01a021a110168a944a0680c01782042090880b454c1e0340610b810210483816e0940c09701822c0508901021cb0702dc5281812e0304580a01202043960e05b82503025c0608b01422404140e08f018018028040c1109111e034062050c0e15b91e0200300520901040b795e0780c41001802804404804503896e4780800c01502404100e25b8a50200300540901040382602b45282204007870880880f01a03028440760e09801e410303814e0780c00c01402101200241c0a50300300500880d01080702940c00c014022010e0e052818018028040c0e052818018028040c0e052818018028044021c1c0a503c0600600a01100a0012110568a914a0680c40a810403b14e2945091e01c03203404241c2b714a0400600a41202080702b4538a543c828608829c5281a030441050e0ec568a501c030831041c630440760e25b8a543c82904121105482203c2740d01841482090762b45281e13a03806206408483815a2941102003c27485101101282203c2740d01882042090880b4548250340610b908201c02d03c0600600a01080080700940c00c014021038e1101c2250440800f2081c2202d03c0680c117410384703c0680700a21282070880941101e13a0680c217210484703c2740d00e01482484100e01291e0300300500810e403804a0600608b01402043900e05b82503025c0608b014224040872c238c31742dc1811e181c13014a0400600a4120208070adc528100180290480820630c31742de050a0e05b82503025c0608b01422404140e09912002003005008204403856e2940800c01482404100e09802043c0680700a41040470880ec1c13226087805208241c01e03003005008181b8a543c0630800c11602804087808583743c0630800c01402202100e012818c20030050081c1c02503025c0600a01038480720b81402654b86306608242403244487b08608c0838390658790c61041882302102c41702644487b08608c09800916209b0f218c2083104604c0048480720c41702804cc7a841012019031244479800c0e419031230430843001c992a543c8618820c410c10818c0e05b82e05009952e18c1902704160ee1c11e01c032054081c2243823c0680c01422102a04120e15b91e03003005209010403b0684780a00e01801802100ee1c0a70444780700c814403b8700600a11001c03205100e09811e0304400600a010010811002c1c13023c0608800c01402002102)) else (if j<18 then (0x802614a87a04160e01001a01c029041021c238440760e09900a41039200340390600a41040870704940f01801802804402800483843c0680700a20430440760e09921e014820707c4b40f01802804808202400483824e0780c00c01402101200241c02603c0600600a010400814a0810f81e03403805408204483805a4948f01801802804100e04f91e030030050081c1c02703c0600600a01040080700980f01801802804100205282083c0680700a41202081120810f01a01c02a041021c1001f43c0680700a81302081120820f01a01c02804a08204404405a8940f01a03104084100f81681e03005009010200404405b0780d01842e04084101101682543c0680c41782042090880b60f01a03005d08108205b9af0410780d11201c02a04106204583244487b08608c083032c3c8630820c41181070644c51121e400283226286106208400341e8310320440014238440760e15b83206147805408289941e83144206408a09400808e0e05b8324620c00d41801d0300540820468384600780c2100180280420440450392620b81402654b87904100e419131430831046001c1c83816e4c49802e05009952e1e410582654a8790c20c410c00708e3181f0380648c4180248440820f102301c23003c0610800c0140210220228240392620b81402654a87b04121201913144487b000c3181c8382624c01702804ca950f6082c132a543c86106208600383b2684880a00e01841882101111c09b0340600a11001882904140ed1c09b0300508800e01822d052082c1d82201c03104006008383896e8780c00c01502404100ec538221420380608b40c81090768e04d81802824c8800e01822d0520840c810e0768e0538182200380620a41048382684880a00c01402083104241c1342440400600a01041882121041a02263c0600b01441001802141111c0ad0340600a11001882904140e1192200300300500800c808948e0e1180a503003005409010483896e2940c21001802a04808241c2324400600600a01001901120e11821e0300300500800880900140e25b8a50200300540901040b795e0780c4100180280440480450470704c052818018028041011c2203b0712dc9821e010403814a0880c00c01402043900e052818018028040871c220ad03406108008181d8a70440380600a010810807029c0f01801802804202400483b15a2940f00e01842203404241c22d03c0600600a01100a00120e0568a714a829040c110538a5034061052081c1d8ad14a0880700c41041882133182203b0702dc52a0a410403814a0880c00c01402043a06408503814a0600600a01021c70702940c00c014020438e110568a50340604ba0a410403b14e2941111e01c03045a0840c810b0700940c00c81602804407201d8ba14e0628800e01a03045a08281c0b7) else (if j<19 then (0x480600a01001881140e08f018018028040c0e15b91e03003005209010403856e4780c00c01482404100e05391e030c400608b01402102140e09811e0304400600a010010811002c1c11e0300300500818a38382404780c00c01402080760e08800e01822c0500820a383815a29c5292023c0600600a01059322400688900e01802804006204503815a4780c51001802804404242203815a0680c51001802804121111c0a723c0680c110418829041451c9911e0344480720c01482081140ec1a0ad23c0500700c116820030042c1da3815a29c4d8182200380608b414820c2644808f01a2240390600a410408a0888e05691e0340608820c414820a070294110180180280408740c810a0760d01101401c03045a0800c010a0760e0538224280380608b01402102164f81c1a92244400600a010403896e2948800c01502404100e09811e0304400600a01040880140e09811e0304400600a010010811002c1dc3815a26c0c0142200380640a810583b0680880c0141264400700c8100180218104558220300580a11040c81090882b4d481a0300508820a410483856e2940800c01482404100e15b8a503003005209010404415a0680c097420020727c6f4d48a52244448818f418483b15a6a48f00e01902870704780c00c01402060762b48f01401c03003004201d8a70444780700c81502080702948f01801802804406808483814a4780c00c01402070760885091e02803806006008484414e4780d01802844105101045591e0300580a206408404415a6a48f01a0300508820a410504703c0680700a810408708e0780d00e01402604102201c02083c0600600a010408807007e0f01801802804102201c0a503c0600600a01040880122941001e03403805408204403814a2848f01801802804100e05291e030030050081c220ad14a4780d018010383b07029c5282223c0600700c014020b14a0810f81a01c02a04102201c0a543c0600600a01038470880ec1c4b714a87804102941041e0340380500820440a583c0680700a41202081100e0568a50440800f2081c220a50440780d01812e820808f3182203b0702940f208201c0a503c0600600a01040880120e01301e03003005008200403803c0600600a0104088010110618a714a4780d01903025e8820c2c220c315a2948f01a0320628820c410584415a2a40f01a03044070880b454a2503406208108202202d1530780d01842e420808830c5691e0340640c097421020a08e0e05b83206006a0c00e81802a0410230630c31742dcd7808181c0b70648c41801a01c02a041022823cc60880ec1c0b7060820808e3181f0380640c0124220410788116318618ba16e6bc0f0c11c630324620c01202083c408908e3182203b070adc1811e201c13005c0a0130a543d020808e3182203b0702dc9) else (0x888f00c0c8f018220191e0101022830101441810220280303156051060688806042b45381401820220300500608020800447804044780c0080d0f80a204183814a0203014080a0101414040c4140181cc60702dc528811c990200142032240028315a0610606460107008005060c8050429e8800c0c4d818828030415a2ac0c014104d818028830403005106064780c0100c0f018220181e010400304002904902101c0a503c1820014101e014140c046303896e29440704c805060c905040c905042b455818028222201810380141122018109d20e80031520780c410100001c0211c1c0409810308302072098204c0848072098303103020524780c064800504828118c2dcd7860c81020a0c19120014183806448005080c8050411c108e0e4207008390704c8309011c1c83804c2820014121e410408307087904060c81000a0c190200141c4886448a100811c1001c932014180a040502028184a84204060601070898241408482640803264080050608005048980504000042583c112004a403243d82040910e01b0322402939065879040911c1c832214213284c879040848005048281414080a0490020e09841e810241e031020383c0302026303896e8204264028224002820100818040402080051020c238382601818041100c08992260141a3924002838280818051c920081c130089900a09060288806040e09900a0c56a220181c4820c10ab14e26e0d418145389b8300304137060060707a08040e110040e10504094040870c4d818418182501021c30708282001c20a081c920414183924082830730282240093244c102604002881084c805040132014144426c113204900291e1c0489805044801264028224009060413822018810404a020205a06084070501031020223c030298c0e25b9301105023185b9af0c0f0082001948040839050902818180c20014101802811180455a0e41818ab4181410041cc20082440a0a1482122050412205050e61940a0e2443686508044140a0a05040308018140c0a050502040a061cc0a0a2410e2141a0a040835038241c830204c0c0a041cc0a080814081030121c08106a070503018140800e0991200304))))))
def genIndex7 (j : Nat) : Nat := if 3 ≤ j then 0 else (if j<1 then (0x5f000f00013c8f0004169f000f00074fff0006d9c0516e2b5f00025cbf0007155f000bda26176c019e1cdb4f23055209041cc909235366079f15df000f0003cd395c9f000f000f000d1a32023f00010070278e1c7b309154680393501235af00040c1a165f000f000a520f000f00084b2205e5183608bb02df077f0005639f000f00020def000f000f000f00081b0f000f000f000006a5312b279f00074e0b18636a303cb66383313b09520bd935cf000f000f084d116e13c515bf4a8f000f000f000a1b82485f000f000f000f000f000f000f000f000f000813312c6f000f000f000735ef000005ff000c0f394c2c5be90b7f000459a624ea54ec2a97014f0009287f000558662a3d4c45ca33148f0000195d4bad10c454d1c2df000217eaca822caf0003085f000513de57a7949f000f000cd35858b9311837090801153853c80a2054ae5c014a0a22df000f000f0005498f000c43e82e424af431fb30f31942919f39ea459f000116190a7111ff1147068e14c4100020c548b9044f000522bd1376c3224c8f00044bc322e2454f00030b5502160e5319c929fc717f00091a44369f000f000354cf0005040b0bb60dbf119904ca581f000b243f000f000f0000115b1a7e0e337785455b010ed6b519d0779d691536f610e34db232a90f77166218ae257a22f717f9104f302a4f8fc29c590b141f000417d6063c4d1f000201bf00017b8f000f000903164b6d066f000f000c495b1636483418e2f06b318f000f00020b8f000f000f00071cb1057f000f0000584430b1242f00090981190b12be00665baa15974d6d4e33cc2008ac096b14e09bdb811f000f000015a60a4a48170f2f000204af000b605f000f0003574b074f0008027f000f000f000f000f47000b9108de57ff000d780805cf00020a35553d09df07f0530913e50bef000fd0551a2e107f000b2a176d271aa02aa129ef000809f4053f000f00084e6f000f00030faf000c075f000a2a00046f000f000f00071a9314d104e4349f000a11bf0d9f00070ab555578f9f000f000e58ff000e0ecc4fcf000f000938dd50ff000d0d66387f000f000f000f134c0e2f000f000f0004521f000203c1117409ef000546690d26366d139016dec19d356a14586c882778f720306132e5d62d453f0c28552e0760d5fa11da4fef2da70b1f00010b2f01c337bf4df0d500d1490004440800681810c400c4839802c2007041182100081544001c012460060000000c31c20431420c028a00f01308418a2430411d900034c8801d0054082003040e8100214000310400014014100214204008300904619600a003200143a802032004c02400438cc0d30cb7493840013c50000400481000800811c700021d1430810000811441c20252413c50061420802c90000441c004f2451420010810131cc201012008) else (if j<2 then (0xc3087f00042534000a056f0003416f00005c5f000f000f000f000313a8da822be5ea3f000f000d1407528f0005254016ec0d0f0002048f000f0007143f000260700f9f000f000f000f000f000e5007059a126f0001033f000a0f5710de4bd90cde48ef000a2dd4cf2f00009187103f000128af000c0d3a12d608cb16bf000f000f000f000f0dca4b1f000906f5d36f0baf00073c0467ef8bec47d955ed18085c3817a44bf1319f000f000228bf120f0005407909b150dc1ba4550f00061b990c8a49ff000f00055c6b192645d90bcf00018e2229d1c6b44670493f0001017d19e59856138f000f000e1b141569078a1c010d1f43dc112721ac188801d72941016561e3022f000f0001c2c201861898293e345f1afb0362127f000c715a0daf000f46ff0009212526ff000f000f000f000607354fbe04190e600e4d102f000724df000f000f000f000b51e1071f000f00081bbd344f00094d7c167000cb02ef0003197f000f000e06401bff000f0001132c0efcccdf000f0f030131050657df00090a6b439f000a18c5c86f00080978372b093249ed160b42bcd767d72b05a700ef000997bf00080bff000f000900af000f000a5a8f000c43af000f000f000f000f000f000f000d5c2f000802c849d707ea03460943144a4e72385311101c4b18df000f0008187658cc03af06700ce90b0a5cdf000a5bf40d5f000f000d48a30cff000f000f000f00031a5601ff000d617034bf000f000045af000a13530f1c4a1855af000f565f000f000f0007130c2fa0061f000f000b0fd01a6f000f000c54b20e8e329f0001157f00064e9810ff000f000d5ccb2d8f000f000f000f000f00011acf000f000b0f6f000802af00072521f5fb13ff00004170945f12ed471f000f00014e4528ef00055a2f0007324630a500df00090f4f000528ff000b14af0002517f000e367f000f000f000c0a1a49a9d32f000f0eb9168f000e03ff000b0ee237175b8f000f0009083e0fc6482f0ccf000f00061965db4f000f000f00010e7c497657960e95593b982c5105280c04f51be3db1f000f17cf307049c808fb1ada235e058f3926c1df0008587b39bf000706e74b81045f000a46e4172f00090ea4012f0003113f000f00084997122f000e364e523d191710b8382f2ece14b204dc5caf000516cf000b008859cf0896386e07060ae715e6631f000e637851df000f000f000f000f000f000f000f000f000f000907df000f000f000140594e18399f000a23b46b1667df000f000c00bf000f000f0003580f00004cff000f000f000e551e19bf000b23df000f000294f8170f0004355f000f000f1098152b50900656477e062f0009456f000f0007020f0009325f000a4c36174200221b4f000b178f000f000e13bf0004469f000f000e158f000750bf000f0000474f00071c952e) else (0x70c0439d9484f0004c1ef000135ff000f0000f6f555b01abf000a09914c0212a51b73559f0008185f02b559286db591ff000f000f000302670dd011cf000f000234ff000f000349b30a823739db061a8c5b9258af000f000504319c8f000875fc193d1b31171425e5d03f00000726175435df000f58da32bf0003457758ef000f000f06b2d06f000516ff000b1c1f0004562f0003690743ba0fbb45eb10af4f1f000f53581a1f000d16441ca22c47005e11e50d8fdabf0383d6f052c01b6c3bdf000f00001543556b121777af00034876213f000029af000a47e00a060c391c3e598324ae118308ef000ccf34250f00094fd505252a4f181003d346c5124b14f605b2350f000f000d39ff000102940aff000407af000f000f000f000f000b110f0009240f00060a990a59088f000f00060f8a57e1060f000b0513c31401a5015a0c4f000e2a2309abdaaf000f000012314734880ed98a0aa37813105817be56b40d72d39a557f0005150b07bf00054d8f000a465f000756ef000f000f000f000f000f00090acf000d6926260f000f000f000d15ff003e11a10b4319a1368e0b3a37cf1b264e8f000013617b76108f000f00036f8547631475129f000b12ff1c504bbf00060ed504bf000e44b3082c437308671493028f0002458e0fef000f000b198e173c0c6818bb3c54004fc06e4756258932df0004735731aa2e291c6f000f000619912ea20300081d3bc1142216a5d415011f000f000905d9146f000909180e111bda00ff000c037950eb2f9f000f000f000906cf000d0ca10c7209ce0c58047f0006629f000f00056f1f000451cf000729ba0b6ada9f000815cf0003531f000f5c4f000f000f275f000f000a182f0003241f000d8b5f000f000f000f000f000e0ff8d3e20cb310150d4f0c9c589f0006069f16271064049845b34b7b032e1c2f000b03ec1b51558148df000b27b522c1618f000a03b0009639ae19fd042f000b436d02ff000f000a001f00020dfd131c554f00061aef000f000502574ddc1bc757c0177e20af256a478718fb48f101ef588f000950c012502dce2df9276f0002128b151f000dcf492ac105481a0a0e0f000a6965184f07cf0004418f000f00067b9d035f00031c8f25a85c1f000a12cd179d0ad306d6024538)))
def genData8 (j : Nat) : Nat := if 36 ≤ j then 0 else (if j<18 then (if j<9 then (if j<4 then (if j<2 then (if j<1 then (0xe831d8509de831d8209de831d8109de831d7209de831d7109de831d6219de831d6209de831d6109de831d5609de831d5209de831d5109de831d4209de831d4109de831d0309de831cb109de831ca109de831c9609de831c9519de831c9509de831c9109de831c8109dd83dd8509dd83dd8209dd83dd4209dd831da509dd831da209dd831da109dd831d9509dd831d9209dd831d8509dd831d8209dd831d8109dd831d7209dd831d7109dd831d6219dd831d6209dd831d6109dd831d5609dd831d5209dd831d5109dd831d4209dd831d4109dd831cb109dd831ca109dd831c9609dd831c9519dd831c9509dd831c9109dd831c8109be84dd4309be841da309be841d6309be841d5309be841d4309be841cf109be841ce109be841cd609be841cd519be841cd509be841cd109be841cc109bd879d0309bd84dd4309bd841da309bd841d6309bd841d5309bd841d4309bd841cf109bd841ce109bd841cd609bd841cd519bd841cd509bd841cd109bd841cc1097f875445197f875405097e85dd82097e85dd03097e851da3097e851da2097e851da1097e851d92097e851d85097e851d82097e851d81097e851d43097e851d42197e851d42097e851d13097e851d03097e851cf1097e851ce1097e851cd6097e851cd1097e851cc1097e851cb1097e851ca1097e851c96097e851c91097e851c81097d879d43097d879d42197d879d42097d85dd82097d85dd03097d851da3097d851da2097d851da1097d851d92097d851d82097d851d81097d851d13097d851d03097d851cf1097d851ce1097d851cd6097d851cd1097d851cc1097d851cb1097d851ca1097d851c96097d851c91097d851c81097c87559508ff87580608fe86dd7108fe86dd4208fe86dd0308fe86dcf108fe86dcb108fe869c6508fe869c6308fe869c6208fe861d7208fe861d7108fe861d6308fe861d6208fe861d6108fe861d5208fe861d5108fe861d4208fe861d4108fe861d1308fe861d0308fe861cf108fe861ce108fe861cd508fe861cd108fe861cc108fe861cb108fe861ca108fe861c9508fe861c9108fe861c8108fd879d8508fd879d8208fd86dd7108fd86dd4208fd86dd0308fd86dcf108fd86dcb108fd869c6508fd869c6308fd869c6208fd869c4108fd861d7208fd861d7108fd861d6308fd861d6208fd861d6108fd861d5208fd861d5108fd861d4208fd861d4108fd861d1308fd861d0308fd861cf108fd861ce108fd861cd508fd861cd108fd861cc108fd861cb108fd861ca108fd861c9508fd861c9108fd861c8105f687dc1101fd8784010fc1304c910cf26781910cf16701910ce9605c860cd9605cc60c79605d460be18201910bd18301910ba5848cb10ba5848c910b718501910af286dc1108fb87580608f5869c6508f5869c6308f5869c6208f5869c410) else (0x19db209f6819da509f6819da309f6819da209f6819d9509f6819d9209f6819d8509f6819d8209f6811da509f6811da309f6811da209f6811d9509f6811d9209f6811d8509f6811d8209f6811d8109f6811d7209f6811d6309f6811d6209f6811d5609f6811d5309f6811d5209f6811d4309f6811d4219f6811d4209f6811d4109f6811d1309f6811d0309f6811cd609f6811cd509f6811cc109f6811c9609f6811c9509f6811c8109f587d97109f587d95109f587d8f109f587d8d109f587d8b109f587d89109f587c58109f587419109f587197109f587195109f58718f109f58718d109f58718b109f587189109f58714f109f58714d109f58714b109f587149109f58710f109f58710d109f5869c6509f5869c6309f5869c6209f5869c4509f5869c4309f5869c4209f5869c4109f581dd8509f581dd8209f581dd6309f581dd6209f581dd5609f581dd4309f581dd4209f581dd2309f581dd0309f581dcd609f581dc9609f5819db509f5819db209f5819da509f5819da309f5819da209f5819d9509f5819d9209f5819d8509f5819d8209f5815d8109f5811da509f5811da309f5811da209f5811d9509f5811d9209f5811d8509f5811d8209f5811d7209f5811d6309f5811d6209f5811d5609f5811d5309f5811d5209f5811d4309f5811d4209f5811d1309f5811d0309f5811cd609f5811cd509f5811c9609f5811c9509f487459109f487455219f487455109f48744d109f487449109ef87484219ef87480209ef835c8609ef835c8519ef835c8509ee82dd8509ee82dd0309ee829d2309ee829d1309ee829d0309ee829cf519ee829cf509ee829cf109ee829ce609ee829ce519ee829ce509ee829ce109ee829cd109ee829cc609ee829cc519ee829cc509ee829cc109ee821da509ee821da309ee821da109ee821d9509ee821d8509ee821d8209ee821d8109ee821d7109ee821d6309ee821d6109ee821d5609ee821d5109ee821d4209ee821d4109ee821d1309ee821d0309ee821cf109ee821ce109ee821cd609ee821cd519ee821cd509ee821cd109ee821cc109ed839c8609ed839c8519ed839c8509ed82dd8509ed82dd0309ed829d2309ed829d1309ed829d0309ed829cf519ed829cf509ed829cf109ed829ce609ed829ce519ed829ce509ed829ce109ed829cd109ed829cc609ed829cc519ed829cc509ed829cc109ed821da509ed821da309ed821da109ed821d9509ed821d8509ed821d8109ed821d7109ed821d6309ed821d6109ed821d5609ed821d5109ed821d4109ed821d1309ed821d0309ed821cf109ed821ce109ed821cd609ed821cd519ed821cd509ed821cd109ed821cc109ec87499209ec87495209df874c0309de83dd8509de83dd8209de83dd4209de831da509de831da209de831da109de831d9509de831d9209d)) else (if j<3 then (0xca10bad848c910bad848c810b7a85c1a50b7a80d5b50b7a80d4f50b7a80d4b50b7987d4250b798501a10b798501910b76851cf10b76851cd10b76851cb10b76851c910b768518f10b768518d10b768518b10b768518910b768510f10b768510d10b768504f10b768504d10b768504b10b768504910b768501b10b768501910b768500f10b768500d10b768500b10b768500910b7681d4b51b7587d4651b75851cf10b75851cd10b75851cb10b75851c910b758518f10b758518d10b758518b10b758518910b758510f10b758510d10b758504f10b758504d10b758504b10b758504910b758501b10b758501910b758500f10b758500d10b758500b10b758500910afb8758060afb8158060afa86c4210afa86c4110af987d8260af98698060af686dd710af686dcf10af686dcb10af686dc110af6861d710af6861d510af6861cf10af6861cd10af6861cb10af6861c910af68614f10af68614d10af68614b10af68614910af68610f10af68610d10af68605710af68605510af68604f10af68604d10af68604b10af68604910af68601710af68601510af68600f10af68600d10af68600b10af68600910af586dd710af586dcf10af586dcb10af586dc110af586c4210af586c4010af5869c650af5869c630af5869c620af5861d710af5861d510af5861cf10af5861cd10af5861cb10af5861c910af58614f10af58614d10af58614b10af58614910af58610f10af58610d10af58605710af58605510af58604f10af58604d10af58604b10af58604910af58601710af58601510af58600f10af58600d10af58600b10af586009109fb87540509fb87480209fb87440109fa80dd8109fa80dd4219fa801d8509fa801d8209fa801d6219fa801d5219fa801d4309fa801d4219fa801d4209fa801d4109fa801d0309fa801cd519fa801cc109fa801c9519fa801c8109f980dd4219f9801d6219f9801d5219f9801d4219f9801cd519f9801c9519f887415309f887415209f887415109f887411309f88740d109f887409109f787c58109f787544519f787458109f787440109f7865c6509f7865c6309f7865c6209f7865c4509f7865c4309f7865c4209f687d97109f687d95109f687d8f109f687d8d109f687d8b109f687d89109f687c19109f687c15109f687c0d109f687c09109f687859109f687855109f68784d109f687849109f6871d9109f687197109f687195109f68718f109f68718d109f68718b109f687189109f68714f109f68714d109f68714b109f687149109f68710f109f68710d109f687019109f687015109f68700d109f687009109f681dd8509f681dd8209f681dd6309f681dd6209f681dd5609f681dd4309f681dd4209f681dd4109f681dd2309f681dd0309f681dcd609f681dcc109f681dc9609f681dc8109f6819db509f68) else (0x10bf180cc910bf180c5a10bf180c5810bf1809d910bf1809d510bf1809cd10bf1809c910bf18099510bf18098d10bf18098910bf18094d10bf18094910bf18090d10bf1808c910bf18081510bf18080d10bf18080910bf18054d10bf18054910bf18050d10bf1804c910bf1801d710bf1801cf10bf1801cb10bf18019710bf18019510bf18018f10bf18018d10bf18018b10bf18018910bf18014f10bf18014d10bf18014b10bf18014910bf18010f10bf18010d10bf08741510bf08740d10bf08740910bf08641510bf08640d10bf08640910bf080d9510bf080d8d10bf080d8910bf08059510bf08058d10bf08058910bf08045910bea82c1a20bea82c1620bea80c9b20bea80c9720be987c8220be98201a10be98201910be7848cb10be7848c910be7844c910be682c5621be6829cf10be6829cd10be68298f10be68298d10be68294f10be68294d10be68290f10be68290d10be68284f10be68284d10be68280f10be68280d10be6821d710be6821d510be6821cf10be6821cd10be68219710be68219510be68218f10be68218d10be68214f10be68214d10be68210f10be68210d10be68205710be68205510be68204f10be68204d10be68201b10be68201910be68201710be68201510be68200f10be68200d10be587c8621be5848cb10be5848c910be5844c910be5838c910be5829cf10be5829cd10be58298f10be58298d10be58294f10be58294d10be58290f10be58290d10be58284f10be58284d10be58280f10be58280d10be5821d710be5821d510be5821cf10be5821cd10be58219710be58219510be58218f10be58218d10be58214f10be58214d10be58210f10be58210d10be58205710be58205510be58204f10be58204d10be58201b10be58201910be58201710be58201510be58200f10be58200d10bda83c1a30bda83c1630bda83c1230bd987cc230bd98301a10bd98301910bd6831d710bd6831d510bd6831cb10bd6831c910bd68319710bd68319510bd68318b10bd68318910bd68314b10bd68314910bd68305710bd68305510bd68304b10bd68304910bd68301b10bd68301910bd68301710bd68301510bd68300b10bd68300910bd5831d710bd5831d510bd5831cb10bd5831c910bd58319710bd58319510bd58318b10bd58318910bd58314b10bd58314910bd58305710bd58305510bd58304b10bd58304910bd58301b10bd58301910bd58301710bd58301510bd58300b10bd58300910bcd82cd130bb6848cb10bb6848c910bb6841cf10bb6841cd10bb68418f10bb68418d10bb68414f10bb68414d10bb68404f10bb68404d10bb68400f10bb68400d10bb5848cb10bb5848c910bb5841cf10bb5841cd10bb58418f10bb58418d10bb58414f10bb58414d10bb58404f10bb58404d10bb58400f10bb58400d10bad848))) else (if j<6 then (if j<5 then (0xcf5768cb10cf57685710cf57684f10cf57684b10cf57681710cf57680f10cf57680b10cf5765d710cf5765cf10cf5765cb10cf5765c450cf5765c430cf5765c420cf57654f10cf57654b10cf57650f10cf57645710cf57644f10cf57644b10cf57641710cf57640f10cf57640b10cf5761db10cf5761d910cf5761d710cf5761cf10cf5761cb10cf57614f10cf57614b10cf57610f10cf57605710cf57604f10cf57604b10cf57601710cf57600f10cf57600b10cf567d9710cf567d9510cf567d8f10cf567d8d10cf567d8b10cf567d8910cf567c5810cf56799710cf56798f10cf56798b10cf56781b10cf56759710cf56759510cf56758f10cf56758d10cf56758b10cf56758910cf56741b10cf56719710cf56718f10cf56718b10cf56701b10cf4855db10cf4835db10cf4825db10cf4815db10cef205d820cee769c850cee765c850ced769c850ced765c850ced605c860ced205d820cde769cc50cde769cc20cde765cc50cde765cc20cdd769cc50cdd769cc20cdd765cc50cdd765cc20cdd605cc60cbe769d030cbe765d030cbd765d030c7f505d850c7e769d420c7e765d420c7d769d420c7d765d420c7d605d460c7d505d850bf38540d10bf38540910bf38440d10bf38341510bf38340910bf38241510bf38240d10bf380d9510bf380d8d10bf380d8910bf3805d910bf3805d510bf3805cd10bf3805c910bf38059510bf38058d10bf38058910bf287c1510bf287c0d10bf287c0910bf28781910bf28741510bf28740d10bf28740910bf28701910bf286dc110bf286c1510bf286c0d10bf286c0910bf28681910bf28601910bf281c1610bf281c1510bf281c0e10bf281c0d10bf281c0a10bf281c0910bf28181a10bf28101a10bf28101910bf280d4d10bf280d4910bf280cc910bf280c5b10bf280c5910bf280c5710bf280c4f10bf280c4b10bf28099510bf28098d10bf28098910bf28094d10bf28094910bf28090d10bf2808c910bf28085510bf28084d10bf28084910bf28054d10bf28054910bf28050d10bf2804c910bf28019710bf28019510bf28018f10bf28018d10bf28018b10bf28018910bf28014f10bf28014d10bf28014b10bf28014910bf28010f10bf28010d10bf28005710bf28005510bf28004f10bf28004d10bf28004b10bf28004910bf28001510bf28000d10bf28000910bf187c4210bf185dc110bf185c0d10bf185c0910bf18581910bf18501910bf184c0d10bf183dc110bf183c1510bf183c0910bf18381910bf18301910bf182dc110bf182c1510bf182c0d10bf18281910bf18201910bf181c1a50bf181c1a30bf181c1a20bf181c1950bf181c1920bf181c1630bf181c1620bf181c1530bf181c1520bf181c1130bf18198060bf180ddb10bf180dd710bf180dcf10bf180dcb10bf180d4d10bf180d49) else (0xe829cc51dce829cc50dce829cc20dce825cc60dce825cc51dce825cc50dce825cc20dce739c860dce739c851dce739c850dce735c860dce735c851dce735c850dcd829cc60dcd829cc51dcd829cc50dcd825cc60dcd825cc51dcd825cc50dcd739c860dcd739c851dcd739c850dcd735c860dcd735c851dcd735c850dcd374c810dcd205cc20dba305d030db9305d030db6749c430db6745c430db5749c430db5745c430dae829d030dae825d030dad829d030dad825d030d9f305d030d9e749cc60d9e749cc51d9e749cc50d9e749cc20d9e745cc60d9e745cc51d9e745cc50d9e745cc20d9d745cc60d9d745cc51d9d745cc50d9d745cc20d9d305d030d9c474d130d7b57c1630d7b57c1620d7b57c1610d7b5794050d7a759c021d7a755c021d7a605d460d7a305d430d7a205d420d7987d4250d79759c021d79755c021d79205d420d785741510d77759d710d77759d510d7757c5710d7757c5621d775794451d76759c460d76759c430d76759c420d76755c460d76755c430d76755c420d765785510d76215d421d7587d4651d75759c460d75759c430d75759c420d75755c460d75755c430d75755c420d6f57c9720d6f515c851d6f505c850d6f27d4b50d6f205d420d6e759c860d6e755c860d6d759c860d6d755c860d6d515c851d6d505c850d6d215d421d6d205d420d5f515cc51d5f505cc50d5e759cc60d5e759cc20d5e755cc60d5e755cc20d5d759cc60d5d759cc20d5d755cc60d5d755cc20d5d515cc51d5d505cc50d5d305d430d3e759d030d3e755d030d3d759d030d3d755d030cfb8758060cfb67c1a50cfb67c1a30cfb67c1a20cfb6798060cfa769c051cfa769c021cfa765c051cfa765c021cfa6781910cfa505d850cfa205d820cf9765c051cf9765c021cf96701a10cf96701910cf9605d460cf9605cc60cf9605c860cf9505d850cf9205d820cf86741a50cf86741a30cf86741a20cf86741950cf86741920cf7875db10cf7865db10cf7855db10cf7835db10cf7825db10cf7769db10cf7769d910cf767c5810cf6869c650cf6869c630cf6869c620cf6869c410cf6855db10cf6835db10cf6825db10cf6819db10cf6819d850cf6819d820cf6815db10cf6815d850cf6815d820cf6769c450cf6769c430cf6769c420cf6765c450cf6765c430cf6765c420cf66785910cf66781910cf66745810cf66741910cf5869c650cf5869c630cf5869c620cf5869c410cf5855db10cf5835db10cf5825db10cf5819d850cf5819d820cf5815d850cf5815d820cf5805db10cf576dd710cf576dcf10cf576dcb10cf576d4f10cf576d4b10cf576c5710cf576c4f10cf576c4b10cf576c1710cf576c0f10cf576c0b10cf5769d710cf5769cf10cf5769cb10cf5769c450cf5769c430cf5769c420cf57694f10cf57694b10cf57690f10)) else (if j<7 then (0x58c910fe1054c910fe1048c910fe1044c910fe02740910fe0068c910fd38340d10fd3309c630fd3305c630fd30380f10fd30380d10fd28301910fd23740d10fd18301910fd130cc910fd13098d10fd13094d10fd13090d10fd13058d10fd13054d10fd13050d10fd1304c910fd03740d10fc7328c910fc6344c910fc5304c910fc4344c910fa6848cb10fa6848c910fa5848cb10fa5848c910f994341130f974390f10f974390d10f954310f10f954310d10f738541510f73509c650f73505c650f730581710f730581510f728501910f725741510f718501910f7150d4d10f7150d4910f715099510f715059510f715054d10f715054910f710501710f705741510f695241520f675294b10f675294910f655245521f595341530f575394f10f575394d10ef36701910ef36101910ef360d9510ef360d8d10ef360d8910ef3609c660ef3605c660ef36059510ef36058d10ef36058910ef30681b10ef30681910ef286dc110ef286c4210ef28601910ef28158060ef26781910ef186dc110ef186c4210ef18158060ef16701910ef16101910ef1609c460ef1605c460ef10601b10ef10601910ef06781910ee96241920ee9609c860ee9605c860ee76298b10ee76298910ed9609cc60ed9605cc60ed76398f10ed76398d10e796541950e79609d460e79605d460e776599710e776599510df3805d910df376c1510df376c0d10df376c0910df37641510df37640d10df37640910df3605c660df31784010df31744010df3055c630df3055c620df3045c630df287c1510df287c0d10df287c0910df28781910df28701910df2815c051df2815c021df2809c650df2809c620df26781910df26701910df2515c051df2505c450df2305c430df2215c021df2205c420df187c4210df180dd910df16781910df16701910df1515c051df1505c450df1305c430df1215c021df1205c420df1055c630df1055c620deb27c0a10deb2788020dea729c051dea725c051dea605c860dea505c850de987c8220de9729c051de9725c051de9505c850de7768c910de7729cb10de7729c910de727c4b10de72788421de6729c460de6729c450de6729c430de6725c460de6725c450de6725c430de6718c810de6714c810de6515c851de62784910de5768c910de5729c460de5729c450de5725c460de5725c450de5725c430de5515c851ddb37c0e10ddb378c030dda739c051dda739c021dda735c051dda735c021dda605cc60dda505cc50dd9739c051dd9735c051dd9735c021dd9505cc50dd7739cf10dd7739cd10dd737c4f10dd6739c460dd6739c450dd6739c420dd6735c460dd6735c450dd6735c420dd6515cc51dd63784d10dd5739c460dd5739c450dd5739c420dd5735c460dd5735c450dd5735c420dd5515cc51dcf374c810dcf205cc20dce829cc60dc) else (if j<8 then (0x4f10f755654d10f755454d10f755154d10f755054f10f755054d10f5d53d5130f5d53d4530f5d5355130f5d5354530f5d3590d50f5d3550d50ef56759510ef56758d10ef56558f10ef56558d10ef56159510ef56158d10df975c1130df97540e10df97540d10df905dd130df905dc530df9055d230df9055d130df9055ce20df9055ce10df9055cd10df77654d10df5855d910df5835d910df5765d510df5765cd10df57654f10df57654d10df57645510df57644d10df5755cd10df57544d10df5545c630df5535c620df5355c630df5155cd10ddd859cc60ddd855cc60ddd75cd130ddd754d130ddd3754e20ddd3754e10ddd3754d10ddd35dd130ddd35dc530dbd4755230dbd4755130d7f7454d50d7d839d460d7d835d460d7d57d5130d7d5755230d7d5755130d7d5754e20d7d5754e10d7d5754d10d7d574d630d7d53dc550cfd6759510cfd6758d10bfb8641530bfb8441530bfb8141530bfa8090d50bfa8050d50bfa8010d50bf985c1130bf983c1950bf980d5130bf980d4530bf98094d50bf98090d50bf98081530bf98055130bf98054e10bf98054d10bf98010d50bf78754d10bf78654d10bf78454d10bf78254d10bf78154d10bf78054d10bf68590d10bf68550d10bf68510d10bf68110d50bf58759510bf58758d10bf58754d10bf58654f10bf58654d10bf585cc910bf5859cd10bf58598d10bf58594d10bf58590d10bf58584d10bf58580d10bf58550d10bf5854c910bf58510d10bf584d4d10bf5844c910bf583d4910bf5839d510bf58399510bf58385510bf58381510bf58159510bf58158d10bf58154d10bf58110d50bf58054f10bf58054d10bee8290d50bee8250d50bee8210d50bed829cd50bed8294d50bed8290d50bed8210d50bdd85cd130bdd83d5130bdd83d4530bdd8381530bdd8355130b7f8454d50b7e8590d50b7e8550d50b7e8510d50b7d8594d50b7d8590d50b7d8550d50b7d8510d50b7d84d4d50b7d83d5950b7d83d4950afe8610d50afd8610d509ff845d5309ff815d5309fe8790d509fe8750d509fe8710d509fd87d51309fd87d45309fd8790d509fd87595109fd8758d109fd87552309fd87551309fd8754e209fd8754e109fd8754d109fd87415309fd8710d509fd85dd1309fd85dc5309fd859ce609fd859cc609fd84dcd509fd83dd9509fd83dc9509fd83dc5509fd839d6609fd839d460fe38240910fe3708c910fe3704c910fe3209c620fe3205c620fe3108ca10fe3058c910fe3054c910fe3048c910fe3044c910fe30280b10fe30280910fe28201910fe2808c910fe2804c910fe2308c910fe2304c910fe22740910fe2208c910fe2204c910fe2068c910fe18201910fe1808c910fe1804c910fe1308c910fe12098910fe12094910fe1208c910fe12058910fe12054910fe1204c910fe10) else (0xfd20be182f3a0bb902e8e0b8e02de20b6302d2c0b3582c6c0b0582bc00ad802b0a0aa582a400a7a8299e0a54829060a2e8286e0a08827d609e28274809bf026b0099682604096b82558093b824a20913023f608e80232c08b80228a08740217a0849020d808230203607f801f6207b901e66078401dba075901d0e072e01c6c070801bca06dd01b1e06b201a720687019b2065981910062e8186405fe817ae05d60170c05b00166a0587815d2055f0152605278141604e38130604ac0125a0481011ae04560110c04300106a040500fbe03da00f1203af00e52038180db0035680d04032680c4e02fe00bac02d800b000299009f0024b0086801e9006e001870056c01390042000d200284007c80156002c00000ff98441530ff98341530ff96540d10ff90654530ff90558d10ff90550d20ff58754d10ff58654d10ff58054d10ff57654d10ff57558d10ff5655cd10ff56544d10ff5544c910ff54354910ff51654d10ff51558d10fed2550d20fdd3790d50fdd3750d50fdd3654d10fdd3654530fdd3550d20f7d8054d50f7d7454d50f7d5654d10f7d5454d20f7d4354950efd6558d10dff845d530dff815d530dfd845d530dfd815d530dfd7654d10dfd7654530dfd7558d10dfd7550d20dfd745cd50dfd655cd10dfd43dc950bff845cd50bfd8790d50bfd8750d50bfd8710d50bfd8654d10bfd8550d20ff30454d10ff28540d10ff28341510ff28054d10ff27540d10ff26540d10ff25054d10ff23054d10ff21540d10ff2065d510ff2065cd10ff20654d10ff20540d10ff18540d10ff18341510ff18054d10ff17641510ff17640d10ff17540d10ff16540d10ff153c0910ff15340910ff15094d10ff15054d10ff14340910ff130d4d10ff13054d10ff11540d10ff105cc910ff1059cd10ff10598d10ff10590d10ff10584d10ff10580d10ff1055cd10ff10558d10ff10550d10ff1054c910ff10544d10ff10540f10ff10540d10ff10510d10ff104d4d10ff10454d10ff1044c910ff103d4910ff10354910ff00654d10fe7544c910fe6754c910fe6254c910fe6054c910fe5844c910fe5754c910fe5548c910fe5544c910fe5358c910fe5254c910fe5244c910fe5054c910fda5341530fd95341530fd935c1130fd93058d10fd93054e10fd93054d10fd905cd130fd9054d130fd73754d10fd73654d10fd73154d10fd73054d10fd53754d10fd53654f10fd53654d10fd535cc910fd53590d10fd53550d10fd5354c910fd53154d10fd53054f10fd53054d10fb94055130f9f4390d50f9d4355130f9d4310d50f7b5341530f795341630f795341530f7950d5130f795059510f795055230f795055130f795054e20f795054e10f795054d20f795054d10f775754d10f775654d10f775454d10f775154d10f775054d10f755754d10f75565))))) else (if j<13 then (if j<11 then (if j<10 then (0x9c90e6ba398f0e5d239578e50839228e43438ed8e36a38c50e2be389a0e212386f0e170383f0e07e380a0dfd237e18df3037b68de8437778dd88374f0dce637268dc4436fe0db8e36c40daa6368a0d9be36500d8ea361b0d81635e60d74235b10d66e35860d5c2355b0d51635300d46a35050d3be34cb0d2e034a78d25c34868d1d834608d13634380d094340f8cff233e20cf0a33a80ce22336e0cd44333b8cc7033068cb9c32d18cac8329c8ca1c32718c97032468c8c432028c78c31c38c6c2319b0c62031750c57431400c4aa31150c3fe30ea0c35230b50c27e30800c1aa30578c108302f0c0662fff0bf922fc78beaa2f8d8bdc22f538bcda2f170bba22eba0ba922e878b9aa2e4d8b8c22e138b7da2dc80b68e2d818b5922d450b4a02d150b4082cef0b3702cbc8b27e2c828b1962c528b0902bfa8af622bb68ae5c2b750ad4c2b310ac462aef8ab362aab8aa582a808a9ac2a558a90a2a2f8a8722a098a79429d20a6fc29ac0a66429860a5ae29588a4ee29288a40628e20a31428a80a22c28640a11c282a0a03427fa09f9c27d409ebe279509e08276f09d70273f09ca6271409bbe26d509aea26a509a3e267a09992264a098d2261a097fe25ea0973425b28967425788955a252f8944024e90931c24a7891e4245e890f224220900a23e808f2223ae08e3a237408d52233a08c7422ec08aec228a0895a2223087be21c1086b8219b0862021750857e214c884e621268844e20f90837020b0081f2204e0807e1ff107f461faf87de61f4387c4a1eff87bb21ed987b101eb387a821e8d879e01e62879341e2d8786a1e07877c81ddc8771c1db18765c1d7c8757e1d45074a01d0b073b81cd1072d01ca10722e1c710715a1c3c070a41c1606fe41bd986ef21b9d06e001b6086d0e1b2686c261aec86b3e1ab286a561a78869641a46068cc1a20067f819eb0676019c5066b4199786608195d865201932864741902863b418d5062fe18a506220186d8616018428608c180385f9017d105ef8179985de8175305cd8171905bdc16d505ac2168e859b2164d058ac16068579215c0056b4159a0561c15718557a154b854d815208542c14eb8536214c3052b614980520a146d0514a143805076140a84fd413d804eec13a584e4a137f84db2135984d1a133384c4612fe84bae12d884b1612ad84a561280049aa1255048cc121d8482011f28477411c7846be119a045f4116284520113284474110a043dc10e40434410be042ac10958421410720417c104c040da10210402e0ff603f820fc103eb80f9b03e160f7003d6a0f4503ca00f0d83bcc0ee003b2a0eb783a920e8f039e60e64039300e36838700e018379c0dd1836f00da9036580d83035b60d5a835140d2f834680cff833940cca832de0ca20323c0c798319a0c53831020c2d8306a0c0782) else (0xafb06bca1aeaa6b979ae126b719ad666b419aca66b119ab8c6ac11aa866a7d1a9806a431a84869ed9a72e69b89a69669929a5d669589a4ee690a9a39868c41a2a668941a1e668669a14e683e1a0a2681319fec67e319f2c67b599e80678a99dde676499d46672a99c2266e199b08669b199e4665c1990666271983265e0996b465861956865381943064e7992ee64a39922e64739918c644b190cc641b18fee63e898f5663c298ebe639c98e1c637198d7a634b98ce2632598c4a62ff98bb262d998b1062b118a78628b189e0626518948623f188b062169880461f09877661ca986ac6198185d8615b985046121983fe60d8982d06097181e86055980ce600f17fc85fd517ee05fa517e205f6b17d385f3117bd85ec297a3c5e5b979225e17978125de5177485db29767e5d801758c5d50174c25d11173d05cd7172de5c98171f65c63171225c1796fcc5bd116eb25b8a96d985b4416c9c5b0a16bb45ad016ad65a98969f85a4f9687059fa1674c59b39663c596d1651859269640858e0162e45899961de5858160d8581695fd257df15f2657b415e7a577015d06571315bba56c015a6e567995968563a9586255f91576655ba1566a55761555a5543954c2551d953bc54cf952f254a995228546d15136543a95094541214ffc53ec14f2853a314e18535c94cf4531614bd052d714ade5295949e25259148f0521c947fe51e0146bc518d145ac51441447450f89436e50c6142c2509b14202505e941105024940284fea93f404fb093e584f7693d704f3f13cb04f1913c184ef093b764ecd13a844e81939924e38938644dfc1377c4dc9936d04d94935de4d621353c4d2f934544cf5933584cc31328e4c89131a64c45130964c0392f904bc212e8a4b8312d984b4912cc44b1b92c0e4aee12b1c4a9d929f84a5c128f24a1a927ec49d91270449a192626496a1255c4941924b049169240448eb9236248b19222a4863920fc481d11fe247de11efa47a411e1c476c91d3e472d91c2446e711b0046aa91a5e4682119bc4654918ca4618117e245de116fa45a41161c457191548453c91474450a113d244df1132644b41127a4489111ce445e1112244359105843fe10fa243d090eec439410db4435290ccc431890be442e110b0642a990a28427710986424c108da42211082e41f61078c41cd906ea41a0105f841639051041299042840f49035440bf90280408d101de40621013240371008640048ffa83fca8feca3f9d0fe0a3f630fd223f290fc443ef18fb703ec68fab03e8c8f9dc3e640f9263e2a0f83e3df00f76a3dbb0f6963d900f5d63d510f4da3d210f3ca3cd58f2ec3ca58f24a3c730f16c3c458f0b63c180eff63bde0ef0e3ba40ee263b6c8ed523b350ec743afd8ebaa3ad50eafe3aaa0ea523a7f0e99c3a540e8fa3a2b8e8583a030e7a23)) else (if j<12 then (0x99002638c98c6262a49891261da9859a611a9829a603297f725f6897bd25ea8978fa5db6974ba5cc49716a5bfa96e425b0896a025a34966da59249633a58789603a57a495cc256c69594a55fc9569a555a9534a545494f82534494be25270947ca514c9440250829408a4fae93cea4ed09394a4dac934424c9292f8a4b3c92aaa4a189275a496c9248248ca921d2481e91f22477c91cc246e4919c246069167245329128243fa90da242e090a7a4220906624124902c240468ff223f5e8fb823e4e8f7923d708f41a3c928f11a3bf08ee6a3b448ebba3aa28e95a3a0a8e60a38e68e1a237cc8dc9a368a8d8fa35fc8d58234f68d1e233d28cc8a32b88c8ea31c68c54a30e88c1aa2fe28be5a2f4a8bae22e308b67a2d528b41a2cba8b0f22bf08adf22b308ab922a668a70229428a33a28828a0da27ea89e7a275c89ada266a8987a25b4894da24ea8927a243488eda231a88b3a22828886221908849a20b2880fa1fca87ce21ece8796a1d96875521cd68722a1c3e86fca1ba686d6a1b0e869ca1a2686742197a8646a18ba8607a17aa85d7a171285b1a167a858ba15b0855921522851f213c284c2212808480a11848432a101083eea0f6e83c620ecc83a020e34836da0d6a8347a0c6482fc20ba482d620b0c82b2a0a7e828ca09e68266a094e8240a088e8204207c481e0a06dc81a420644817e205ac8158204a681142040480eba035880c3202c0809d2022880772019080512008a800f9fff27fe99ff5a7fc39fec27f9d9fe2a7f779fd927f541fd047f2e1fc6c7f081fbd47ee21face7e8f1f9f07e5f1f9087e251f8167deb1f7427db61f6647d861f5cc7d601f5347d3a1f49c7d051f3827cbe9f2867c849f19e7c549f1067c2e9f06e7c089efd67bd61ef027bad9ee2e7b789ed967b529ecfe7b229ec207ae11eafc7aac1ea647a861e9cc7a601e9347a3a1e89c7a141e80479ee1e76c79c81e6ca799f9e62879749e57c794c1e4da79239e44278fd9e3aa78bc1e2a478961e1da78661e14c78401e0b4781a1e02677f69df8e77d09def677aa9de5e77871ddd077481dcd477221dc3c76fc1dba476d61db0276ad9da6a76801d9b4765a1d91c76341d884760e1d7e275e59d74075bd1d6a875971d61075711d578754b1d4e075251d44874ff1d3a674d41d30474ae1d26c74881d15274419d0ba741b9d02273f59cf8a73cf9cef273a99ce5a73839cdc2735d9cd2a732b1cbf272dd1caf6728f1c9be725c9c92672369c88e72131c76071c51c68c71811c57c714c1c4ee711c1c3f270dd1c2f6709e1c20e70691c13a702f1c0486ff51bf926fc79beaa6f979be126f719bd7a6f4b9bce26f281bc2c6efa9bb766ebe1ba7a6e7f1b97e6e3b1b8646df49b6fa6d889b55e6d269b41c6cf19b3706cc69b2a66c8c9b1dc6c619b1306c3b9b0ac6c1a9) else (0xdcb30c8af09020068160480e02806008f0d83288a1e862148420c82204800b11c3e0e0340c8300882007818050120400c0280801804009311c3e0e0340c8300882007818050120400c0280801804009311c3e0e0340c8300882007818050120400c02808018040093318bd2dcb30c8af0882007818050120400c02808018040093318bd2dcb30c8af0882007818050120400c02808018040093128418e0350d02c898230881c0541482608018050111128418e0360d024088160520a82006010d318bd2dcb30c8af0882007818050120400c0280801804009311c3e0e0340c8300a82608c2007c19054120440d0280901805009511c3e0e0340c8300882007818050120400c02808018040093120360c82a09a2287a1885210832088120038450e4360c82e09a2287a188521083208812003c4b1083c0d4320b02888a1e862148420c8220480101203f0e4350c8310a82688a1e862148420c822048011b662ad95cb6492d90ab6372d8c2b622ad852b6092d7e2b5eaad77cb5cc2d6f8b5b52d692b5942d636b5822d5dab568ad588b55bad536b5422d4c6b52b2d492b5142d418b4fd2d3d0b4e8ad360b4cf2d30eb4baad2c6b4a8ad274b491ad222b47fad1dab46b2d192b4452d0d2b41cacffeb3e52cf16b3a3acdf2b3622cd28b32facc54b2f82cb9eb2cfacadeb2982c9d8b25bac8f0b21cac7eab1e02c702b19eac606b1622c51eb12aac42cb0ee2c34eb0b42c252b07a2c174b042ac082b003abfc2afd3abeeeafa12be1aaf622bd1eaf2d2bc40aeee2bb3aaeacaba3eae68ab924ae24ab800add92b6d2ad8dab5c2ad5b2b4eead23ab410acec2b332acb72b290ac84ab19eac45ab098ac0e2afd8abdbaaedcab9a2adf4ab53aacdaab1eaac1aaaf3aab5aaac12aa90aa8eaa9daaa612a92eaa2eaa85aaa012a7a4a9d12a6e4a999aa5fca9622a50aa925aa42ca8f32a36ca8be2a284a881aa1a6a851aa0e6a821aa026a7f1a9f70a7c6a9e9ca78529db4a752a9cb8a70729bc6a6dea9b24a6b629a82a68da99e0a66529948a63ca9874a605297aaa5d2a96e0a596295d0a557294dea524a9432a4ed29336a4aba9258a4742915ca444290b0a416a9004a3e928f4ea3be28ea2a39328df6a35ba8cfaa32ba8c58a300a8baca2d5a8af6a2a5a8a4aa27328944a240a88b6a21aa8814a1f22874aa1bfa86b2a19728606a16c2855aa141284aea113a83d0a0d4a82e8a09d281f6a05ba80f0a01ca7ffe9fe027f0c9fa3a7e2e9f7127d649f3c27c729ef827b4e9eb1a7a3e9e72a79389e27278149dde277049d9ca75a49d44a748a9cfe273669cb7a72609c76271509c37270689bfd26f769bc0a6e849b8426d929b47a6caa9b17a6bfe9ae526b349ab7a6a929a8f269f09a5ca69129a31a687099ff267a699d4266fa99a1a6612996ca65529937a6474))) else (if j<15 then (if j<14 then (0x50930308b01885010832c320811e0480a0108300880c01e04008010830040020300781001c04008001c3107c1102403008011c300781002003008001c300781002003008001c300781001c04008001c300781002004008001c300781002004008001c300781002004008001c30088140300601060c01e0400800c0200070c01e040080100100070e02d2a41023c0c0280820300781023c070100200080c41f0440821c0500801203007810020870100200080c0a5060970308b028890208728320801202087018021c3007810020870100100080c41f0440901083008012030078100200420c0200080c0222841424c0c22c062140420cb0c8200480a0108300870c01e040080108300400203e0e0302bc220801e46114449104310a421064110240120c02f078100200400800203107e1e044090140200480c01e0400800c0200070c01e040070100200070c41f044098200500801203107c11024058100200480c01f878128400a82006810022060030300821e04a100260801a0400881800c0c020878128400a82005810022060030330789d04c0b0140400c80c41e27411024050080120300789d040080100200080c01e27410020040080020300789d040080100200080d01e274140300601070c81e274120280600870c01e27410020030080020300789d040080100100080e02d2a41023c0c0280820300781023c070100200080c41f0440821c0500801203007810020870100200080e01e060970308b028890208728320801202087018021c3007810020870100100080c41f0440901083008012030078100200420c0200080d01e050930308b01885010832832080120280420c021c30078100200420c0100080c01d040080100200070c01e0400800c0200070c41f87811024050080120300781002003008001c300781001c04008001c3107c11026080140200480c41f04409016040080120320c01f878128400a82006810022060034320c020878128400982006810022060034320c020878128400a82005810022060034310c01f878118400982005810020060034330789d04c0b0140400c80c41e27411024050080120300789d040080100200080c01e27410020040080020300789d040080100200080d01e274140300601070c81e274120280600870c01e27410020030080020300789d040080100100080e02d2a41023c0c0280820300781023c070100200080c41f0440821c0500801203007810020870100200080e01e060970308b028890208728320801202087018021c3007810020870100100080c41f0440901083008012030078100200420c0200080d01e050930308b01885010832832080120280420c021c30078100200420c0100080c01e040080100100070c01e040080100100071103b0e01a0600e0300a0209318bd2) else (0xb420050100324310789d044094200500801243107c9d044090140200480c01e27410020040080020300789d040080100200080f8380c0220801e2751a4610e4310a420d0d01e27414031080180420320789d0480a4200600880c01e27410020030080020300789d040080100100080c01e0408f01c0400800203107c110250801083008012430078100200420c0200080c0222841424c0c420062140420cb0d41f0549303509018052108328340781424c0c420062140420ca0c8200480a4200420c022030078100200420c0100080c01d040080100200070c01e0400800c0200070c01e0400800c0200070c01e040080100200070c01e040080100200070c01e040080100200070f8382dc302bc220801e2030088140300601060c01d040080100200070c01e0400800c0200070c01e040080100100070cc1e2741302c050100320310789d044090140200480c41f27411024050080120300789d040080100200080c01e274100200400800203e0e0302b4a9294222842027c1e274c0d01e274140300601070c81e274120280600870c01e27410020030080020300789d040080100100080c41f0440901083008012030078100200420c0200080c0222841424c0c22c062140420cb0d41f054930348b018052108328340781424c0c22c062140420ca0c8200480a0108300870c01e04008010830040020300781001c04008001c300781002004008001c300789d040080100200080e01e274184400c0280820300789d040070100200080c41f04510020870140200490c01e0400821c04008002030294184400c22c0a2240821ca0e41f065110348b02809220872838078184400c22c0a2240821ca0c820049100208701802203007810020870100100080c01e040070100200070c01e040070100200070c01e040080100200070c01e27410020040080020380789d0600c028081c300789d040070100200080c41f0440821c0500801203007810020870100200080c0a5060970308b0288902087283907c1925c0d22c0a0248821ca0e01e060970308b028890208728320801202087018021c30078100208701001000807c1d044090140200470c01e07410020040080020300781002003008001c300781001c04008001c300781002004008001c300781002004008001c300781002004008001c300891e0500c018041c300741002004008001c300781002003008001c300781002004004001c300789d040070100200080c41f27411024030080120300789d0400800c0200080e02d4781023c0c0280820300781023c070100200080c41f47811020870140200490c01e0400821c040080020304781825c0c22c0a2240821ca0c820478120208701802203007810020870100100080c41f478110240420c0200490c01e04008010830080020300891e0)) else (if j<16 then (0x480a002c350861d05611024870180580a012c340861d05210020870180480a002c3408a1e05210020870140480a01800c0c01e040080100200070c01e040080100200070c01e040080100200070f8380c0af08820079164510e43106410d0c01d040080100200070c01e0400800c0200070c01e040080100100070c41e27411024054100200490c01e27410020040080020300789d040080100200080f8380c0ad088200789d459144390c4190438320789d0480a0190400880c01e27410020030080020300789d040080100100080e02d4881023c0c028084190428300781023c070100200080c41f0440821c054100200490c01e0400821c04008002030488184500c0280821d06410a0e41f065150340a0248821d06414b0e01e061140300a0208741904283208012020870190400880c01e0400821c040040020378be1e062100308b0280801202800c0e425874198440d22c0a0240580a0130380961d062100308b0280801202800c0c01d040080100200070c01e040070100200070f82d87817050930481023e0a8200480a00383e0b4a905c1424c120408f0320a820c0f82d87817050930481023e098220701202800f0e4258741925c0d22c0a0248821cb0e0258741825c0c22c0a2240821cb0e02687c188440c22c090208701602804d0de30878188400c22c0a0208701202800d0e42587c198440d22c0a0248821c0580a0138380961e062100308b0280821c0480a00343809a1e062100308b0240821c0480a00343809a20062120308b0240821c06808c0de2f878188400c22c0a0208701202800d0e425874198440d22c0a0248821c0580a0138380961d062100308b0280821c0480a00343809a1e062100308b0240821c0480a01800e0c01e040080100200070c01e040080100200070c01e040080100200070f8382dc302bc220801e20300741002004008001c300781002004004001c310789d044090140200480c01e27410020040080020300789d040080100200080f8380c0ad2a4a5088a10809f0789d30320789d0480a018021c300789d040080100100080e02d2a41023c0c0280820300781023c070100200080c41f0440821c0500801203007810020870100200080c0a5060970308b0288902087283907c1925c0d22c0a0248821ca0e01e060970308b028890208728320801202087018021c3007810020870100100080c022478144400c4200601102400b0d01e274144400c4200601102400b0c01e0400801c040080020300741002004008001c300781002003008001c300781002003008001c300781002004008001c300781002004008001c300781002004008001c3e0e0302bc220801e469184390c4290834300881403108018041c300741002004008001c300781002003008001c300781002004004001c330789d04c0) else (if j<17 then (0x1c3e0e0340c8b10c02c0a22287a1885210832088100280131183e0e0340c8b10c2298962187a1d862148420c8220400a0050470f8370d0322c4308b62588a1e85e148420b8220781002801411c3e0e0330c8b10c22b89e2187a1884e1082e088120300a0050470f8380d0310c02a09a2287a1885210832088100180120c01d040080100200070c01e0400800c0200070c01e040080100200070c01e040080100200070f8380d0320c2220821e20300781001c04008001c300781002003008001c300781002004008001c300781001c04008001c470f8380d0320c2188300a820a11c3e0e0340c83088a1483006810b0f8380d0322c4302be2d8ae2989e2588a2107e1e875111c3e0e0330c8b10c0af8ae2788a2186e1484e0c82c058120350460f8380d0322c4302be2287a18852108320881002801211c3e0dc340c8b10c0af88a1e862148420c8220400a0048470f8380cc322c4302be2287a1885210832088100280120f8bd0e0b70d0322c4302be220821e30470f8380cc322c4302be228520c01a0434460f8380d0322c4302be298962187a1d862148420c8220400a0054470f8380cc322c4302be2b89e2187a1884e1082e088120300a0054470f8380d0310c0af0a82688a1e862148420c82204006004c300781002004008001c300781002004008001c300781002004008001c3e0e0b70c0af0882007880c0220500c0180418300741002004008001c300781002003008001c330789d04c0b0140400c80c01e27410020040080020300789d040080100200080f8380c0ad2a4a5088a10809f0789d30380789d0600c028081c340789d0500c018041c300789d040070100200080c01e27410020030080020380b4a90408f0300a02080c01e0408f01c040080020302941825c0c22c0a2240821ca0e01e060970308b02889020872830088a1050930308b01885010832c340781424c0c22c062140420ca0c020478124400a4200641002400b0d41f2741544c0d42c060150440cb0c81e274124400a4200641002400b0c820478124400821c0641002400b0c820478124400a4200420c02400b07c110240500c0200470c01e040080100300800203308a1e052100200601202800a0d42187415844090180580a0128340861d052100200601202800a0c01d040080100200070c01e040070100200070d0228781023c0c8200601202800b0ec2d4881023c0e0310b82a0841904303408a1e0408f02e070180480a002c390861d065150340a0248821d06414c0e021874184500c0280821d06410b0d42387c158440821c060150480a01303408a1e05210020870180480a002c3508e1f05611024870180580a012c3408a1e05210020870180480a002c3408a1e05210020870180480a002c360922005a120208701905412022c3308a1e05210020870180) else (0x809020874190234302bc1e040080100200080c01e274100200400800203007810020870100200080c01e04008010830080020300741002004008001c300781002003008001c300781002004008001c300781002004008001c3e0e0300902027e1e469164490e42906408e0c01e040070100200070c01e0400800c0200070c01e040080100100070c01e040080100200070c01e040070100200070c120069120380a226084190228300781002004004001c3009120059120390a01885811022c300781002004004001c300a82608c2007e1e8751a459124390a419023c3008d20055120350a0180581203408c0c020878128400a8200681002800b0c020878128400a8200681002800b0c020878128400a8200681002800b0f8380c0af0902047e1e469164490e42906408f0c024480164480e4280641604408b0c01f874128400a8200681002800b0c020878128400a8200580c02800b0c01e040080100200070c01e040080100200070c01e040080100200070f8380c0af088200791a459124390a41902383008920051120310a01804408a0c01d040080100200070c01e0400800c0200070c01e040080100100070cc1e274134480b4280501003408b0c01e27410020040080020300789d040080100200080f8380c0220801e2751a459124390a4190238380789d061120300a02106408a0d01e274144480c428060110228300789d040070100200080c41f27411024030080120300789d0400800c0200080c01e27410020040040020380b5200408f0300a02106408a0c01e0408f01c04008002030480184480c0280821d06408a0e01e061120300a0208741902283007810020870100100080c022480144480c4280601083408b0d01e051120310a0180420d022830078100200420c0100080f8380d0310c0af0b82c0a82809a2207e1e38470f8bd0e0b70d0320c4302be220821e34470f8380d0310c0af0b8280981c8620c026083c470f8380d0320c4302be188300a820c11c3e0e0340c4302bc2c0a2220721483005810f11c3e0e0340c8310c0af88a1483006810d0c01f478114400942005410020050030470f8380d0320c4302be2287a1885210832088100280120c02a2a426294222841f0789d283e0e0302bcad2a4a5088a10801f0789d3430098a5060970308b0240821ca11c302bca5060970308b02809020873030088a1050930308b0140420ca0c0af088a1050930308b018050108330380789d060970308b0240821ca0e0b70789d060970308b028090208730340789d050930308b0140420ca0d0b30789d050930308b01805010833038098a50408f0308b0240821ca0e0b72941023c0c22c0a0240821cb11c3e0e0340c8b10c02a09a2287a18852108320881002801311c3e0e0340c8b10c02e09a2287a1885210832088100280131)))))) else (if j<27 then (if j<22 then (if j<20 then (if j<19 then (0xc02004c0c01e27410020040080020300789d040080100200080c01e0400821c0400800203007810020870100200080c01e0400801083008002030078100200420c020008118290942107c1e07418050120400c02808018040080048330841e04c1002c080140400c02000c0c01f078110400902005010020040030300781002004004001c3107c9e0440900c0200480c01d040080100200070c01e0400800c0200070c41f27411024054100200490d41f274154480d4280601504408b0c01e2741001c0400800203107c9d0440900c0200480c01e27410020030080020300789d040080100100080c01e0408f01c0400800203907d1e065120340a0248821d06408c0c01e0400821c0400400203507d1e055120350a0180521083408c0c01e040080108300400203107c1102403008011c3107c9d044090140200480d41f274150340601470c41f274110240300801203907c1925c0d22c0a0248821ca0d41f054930348b018052108328380789d061170310b02909021072c340789d051130310b01905011032c320789d049110290901905009012c380b5250408f0310b02909021072c320811f049110208701905009012c320811f049110290901083009012c3007d1e04510025080150400801400c118290942107c1e07419054120440d02809018050080148470f8380d0310c02a099224791845110431084100140120c01e04008010020040020300821e04a1002a0801a0400a002c300821e04a1002a0801a0400a002c300821e04a1002a0801a0400a002c3007e1d04a1002a0801a0400a002c300821e04a100260701a0400a002c300821e04a1002a080160300a002c300a82608c2007e1e46515449114350a425064150240520f8380c0af090208791a459124390a4190238300991f065110340a02608419054090134470c0af4801a4480e02a08419022c3008d1f05511035090180581102404c0c0af09120059120390a01a04408b0c01e040080100200070c01e040080100200070c01e040080100200070c01e040080100200070c0af0811e0491002908019040090030320789d049100290801904009002c320811e049100208701904009002c320811e049100290801083009002c302bc200480a018021c300a8260881f0789d46515449114350a425064150240520f8380c0af0882007c1e2751a459124390a4190240300991f061110300902087419054090134470c0af480184480c02809020874190234300891f05111031090140420d02404c0c0af08920051120310a0180501083408d0e01e274184440c0240821d0641502404d0e0b70789d061120300a0240821d06408d0d01e274144440c42405010834090130342cc1e274144480c428060140420d0234380991f0408f0300902087419054090134382dd324801023c0c02) else (0x10020870100200080c01e0400801083008002030078100200420c020008074154440d4240601502404907c1d044090140200470c41f0440821c050080120320801202087018021c3107c110240420c0200480c8200480a0108300870c0262941825c0c22c090208728470c0af2941825c0c22c0a0240821cc0c0222841424c0c22c050108328302bc222841424c0c22c060140420cc0e0262941023c0c22c090208728382dca50408f0308b02809020872c3107c11020870140200480c8310801f04811020870180500801303107c110240420c0200480c8310801f0481102809010830080130300781002004008001c302bc1e040080100200080c01e0400821c0400800203007810020870100200080c01e0400801083008002030078100200420c0200080c01e040080100200070c020878128400a8200681002800b0c01f878118400982005810020060030310c01f044090140200480c02f07810020040080020300781002004008001c3107e1e044090140200480c41f044098200500801203107c11024058100200480c02007e1e048118400a0260801805810020060040310789d044090140200480c81e274120280600870c41f0440821c050080120320801202087018021c3107c110240420c0200480c8200480a0108300870e01e2741825c0c22c090208728382dc1e2741825c0c22c0a0240821cc0d01e2741424c0c22c050108328342cc1e2741424c0c22c060140420cc0e0262941023c0c22c090208728382dd302941023c0c22c0a0240821cc0c41e27411024050080120320c41e274120440a0240601402004c0c41f0440821c050080120320c42007c120440821c0601402004c0c41f04409010830080120320c42007c120440a0240420c02004c0c01e27410020040080020300789d040080100200080c01e0400821c0400800203007810020870100200080c01e0400801083008002030078100200420c0200080c41f878110240500801203107c11026080140200480c41f04409016040080120320c4300821e04a1002a0801a0400801800e0c83187a108220480070c61e8420881200183287a108220480060ca1e8420881200183287a108220480060c41e27411024050080120320789d0480a018021c3107c11020870140200480c8200480821c0600870c41f0440901083008012032080120280420c021c380789d060970308b0240821ca0e0b70789d060970308b028090208730340789d050930308b0140420ca0d0b30789d050930308b01805010833038098a50408f0308b0240821ca0e0b72941023c0c22c0a0240821cb0c41e27411024050080120320c41e274120440a0240601402004c0c41f0440821c050080120320c42007c120440821c0601402004c0c41f04409010830080120320c42007c120440a024042)) else (if j<21 then (0x2508010830080124320c42007c120440a4200420c02004c0c01e040080100200070c0af07810020040080020300789d040080100200080c01e2741002004008002030078100200420c0200080c01e04008010830080020310789d044090140200480c81e274120280600870c41f0440901083008012032080120280420c021c300a8a9098a5088a107c1e274a0f8380c0af2b4a9294222842007c1e274d0c0222841424c0c22c050108328302bc222841424c0c22c060140420cc0d01e2741424c0c22c050108328342cc1e2741424c0c22c060140420cc0c41e27411024050080120320c41e274120440a0240601402004c0c41f04409010830080120320c42007c120440a0240420c02004c0c01e040080100200070c0af07810020040080020300789d040080100200080c01e2741002004008002030078100200420c0200080c01e04008010830080020380dc25062100300b02809020072c34088a105110032080140420ca0d0b3088a105110032080180501083303107c114400821c05008012432080124400821c0600880c026294184400c22c090208728470c0af294184400c22c0a0240821cc0e01e274184400c22c090208728382dc1e274184400c22c0a0240821cc0c41f04510020870140200490c8310801f04910020870180500801303007810020870100200080c01e0400821c04008002034088a105093032080140420ca0d0b3088a105093032080180501083303107c11020870140200480c8200480821c0600870c0262941825c0c22c090208728470c0af2941825c0c22c0a0240821cc0e01e2741825c0c22c090208728382dc1e2741825c0c22c0a0240821cc0c41f0440821c050080120320c42007c120440821c0601402004c0c01e0400821c0400800203007810020870100200080d022c78148200601404c0b0028360d43409022c80160520a8200601404c08e0d022c78148200501302c070028300791d040080100200080c0290942107c1e07518451124410c4290841904409004838074184400c0280841904409002c34074144400c4200601102400a0c01e07410020040080020300781002004008001c312bc20078120400a0200601002000c0c41f47811020870140200490c820478120208701802203107d1e04409010830080124320811e0480a0108300880c0264781825c0c22c090208728470c0af4781825c0c22c0a0240821cc0c0224781424c0c22c050108328302bc224781424c0c22c060140420cc0e0264781023c0c22c090208728382dd1e0408f0308b02809020872c3107d1e0440821c050080124320c420478120440821c0601402004c0c41f478110240420c0200490c8310811e0481102809010830080130300781002004008001c302bc1e040080100200080c01e0400821c04008002030078) else (0x220801f0789d459144390c4190440300992206114030090208741905410c11c302bd22061140300a0240821d06410d0e01e274184500c0240821d064150430382dc1e274184500c0280902087419043438099220408f030090208741905410c0e0b74d1220408f0300a0240821d06410d0c41e27411024054100200490c8310789d04811028090190400801303107c1102087015040080124320c42007c120440821c0641002004c0c01e040080100200070c0af07810020040080020300789d040080100200080c01e274100200400800203007810020870100200080c01e0400821c0400800201f0440901403008011c410d02c088180541424d114420982006014043c41300340881805815050934491082a08018043c4430e382b49b0681906097051124400c82a083c382dc34088180500c22c0a0240821c06010e0e02687c188440c22c090208701602804d0e0b78ca20062120308b028090208701a023838098a5060970308b0240821ca0e0b78c0a5060970308b0280902087303809a1e060970308b0240821ca0e0b78781825c0c22c0a0240821cb0e026294188400c22c090208728382dca5062100308b02809020872c3809a1f062110308b0240821c0580a0134382de32880188480c22c0a0240821c06808e0e026878188400c22c090208701202800d0e0b78c21e062100308b028090208701202800f0c41e27411024050080120320789d0480a018021c3107c11020870140200480c8200480821c0600870c02a2a426294222841f0789d283e0e0302bcad2a4a5088a10801f0789d3430098a5060970308b0240821ca11c302bca5060970308b028090208730380789d060970308b0240821ca0e0b70789d060970308b02809020873038098a50408f0308b0240821ca0e0b72941023c0c22c0a0240821cb0c41e27411024050080120320c41e274120440a0240601402004c0c41f0440821c050080120320c42007c120440821c0601402004c0c01e040080100200070c0af07810020040080020300789d040080100200080c01e274100200400800203007810020870100200080c01e0400821c0400800203007810021070100200080c01e0400841c0400800203007810021070100200080c01e0400801c040080020300781002004008001c312bc20078120400a0200601002000c0c41e27411025080140200490c81e274120290801802203107c11025080108300801243208012029080108300880c02a0982207c1e2751c465184350c42909420f0f8380c0af0882007c1e2751a4610e4310a420f0c0222841424c0c420050108328302bc222841424c0c420060140420cc0d01e2741424c0c420050108328342cc1e2741424c0c420060140420cc0c41e27411025080140200490c8310789d04811029080180500801303107c11))) else (if j<24 then (if j<23 then (0x230470f8380c0ad2a4a5088a10801f0789d34380c0a5060970308b02809020872c340c0222841424c0c22c060140420cc0e0b70781825c0c22c0a0240821cb0d0b30881e050930308b018050108330382dca5060100308b02809020872c342cc222841424c0c020060140420cc11c3e0e030088200789d06014048100300a020060100200130e030078180400c0280821c0601002000d0d0300881e05010030080180420c02000d11c440ec382b4a5088200781a0600e0300a020f128410ec340902228420078160500e03006010f1103b0e0ad0681825c14048100380c02808383b0d0220500e0308b02808018042c310789d044090140200480c41f0440821c0500801203107c110240420c0200480c02a2a426294222841f0789d283e0e0302bcad2a4a5088a10801f0789d3430098a5060970308b0240821ca11c302bca5060970308b02809020873030088a1050930308b0140420ca0c0af088a1050930308b018050108330380789d060970308b0240821ca0e0b70789d060970308b028090208730340789d050930308b0140420ca0d0b30789d050930308b01805010833038098a50408f0308b0240821ca0e0b72941023c0c22c0a0240821cb0c81e274120280600870c8200480821c0600870c8200480a0108300870f8386dc306bc220801e20470c1af0600c028081c30088140300601062f4b72bc220801e46114449104310a42106411024011318af478184400c02808419044090030af0891e051100310801804409002c3e0e0300882007918451124410c42908419044090044470c11e061100300a0210641102400c0c022478144400c4200601102400b0c020478124400a4200641002400b0c01e0400801103008002030078100200440c0200080c021478134400b4200501003409003033078134400b4200501003409002c30078100200400c0200080c01e040080100200070c4af0801e048100280801804008003034088a105110032080140420ca0d0b3088a105110032080180501083303b2ea3829c184400e0340c22e0a820c07c110240540c0200470d42387c158440821c060150480a0130360922005a120208701904808a0d026488184500c0240821d0641504304a0d0b38c122061140300a0240821d06410e0e022878184500c0240821d064150430382dc22878184500c02809020874190434380992205210030090208741905410c0e0b74d122052100300a0240821d06410d0d42387c158440821c060150480a0130360d424880168480821c0601504808c0d022878148400821c0601202800b0d022878148400821c0601202800b0c41e27411024054100200490c81e274120280641002203107c11020870150400801243208012020870190400880c02a0982207c1e2751c455144350c41905410f0f8380c0af2b4) else (0x90028384c11e0400c0280841904409002c340891e051100200601102400a0c02a0982207c1e27518451124410c429084190440900483e0e0302bc220801f0789d46114449104310a421064110240140c026478184400c0240821d0641102400d11c302bd1e061100300a0240821d0641102400f0c022478144400c42005010834090030302bc22478144400c420060140420d02400e0e01e274184400c0240821d0641102400d0e0b70789d061100300a0240821d0641102400f0d01e274144400c42005010834090030342cc1e274144400c420060140420d02400e0e0264781023c0c0240821d0641102400d0e0b74c11e0408f0300a0240821d0641102400f0c41e274114400942005410020050030320c41e274124400a420064100200500343107d1e04510020870150400801400c0c8310811e04910020870190400801400d0c41f47811440094200420c020050030320c420478124400a4200420c020050034300789d040080100200080c01e0400821c04008002030078100200420c0200080c01e04008010020040020310a82608c2007c1e06415048110340a0240601402005211c3e0e0300882007818050120400c02808018040080048470f8380c0220801e06014048100300a02006010020012324c630cc02f4ba2dcb30c8af090220801e38c62f4b72bc220801e06014048100300a020060100200120f83007818050120400c02808018040080038310981f064110340a02408018050080134380c01e060100300a0200601002000c0e030078180400c02808018040080030c630cba2dcb30c8af068180380c0280834b72bc1e060100300a0200601002000c0c42307c150440d02406014040080130340c022078140400c0200601002000c0d0300881e0501003008018040080030c9300ba2cc322bc24088160500e03006010e2ccaf0881e0501003008018040080030300781002004008001c300781002004008001c300781002004008001c470f8380c0220801e06014048100300a020060100200120d0300881e0501003008018040080030300781002004008001c300781002004008001c380c01e060100300a0200601002000c0d022078140400c0200601002000b0e030078180400c028080180400800322f0781002004008001c310c01f0440901402004807c1e0440901402004707c110240801402004707c110240501002004711c440e0220801e2741a0600e0300a020d11c410ec342b4220801e274160500e03006010f0e034088180500c0280821c06010b0c02007d1e048114400a02508018054100200500403007d1e04510025080150400801400c11c3e0e0340c0af09020068160480e02806008f11c32088200789d068160480e02806008d0e032080180480c0280821c06008b0d03208820050120300a0180420c0)) else (if j<25 then (0x100200070c01e040070100200070c01e040070100200070c01d040080100200070c01e0400800c0200070c01e0400800c0200070c01e0400800c0200070c01e0400800c0200070c02f07810020040080020300781d040080100200080e01e0600c0280818340881e0500c018041c382b4180400c028081c4711038088200781a0600e0300a020c0d0220500c02006010711c410ec3408820078160500e03006010d0e034088180500c028080180428c62f4b72cc322bc2408820078a318bd2dcb30c8af068180380c0280830c62f4b72ccaf09022058140380c0180434480fc390d4310c0240801a058120380a018023c320a82608c2007c1e068160480e02806008e0c826080190480d0280902006008b0c823080150480d0280601404008b324c6110410f83b0e0340c830090220801e384730cba2dc340c830068180380c0280834c9300ba2cc320c024088160500e03006010e0c01f078120400a0200601002000b0c02007812040090200601002000b0c020078120400a0200501002000b0c8af080120280600870c81f078124440a4240641402404b0c82047c12444090200641402404b0c82047c124440a4240501002404b2bc20078120400a0200601002000b11c3e0e0340c8306bc2a098230801f06415048110340a024060140200573183e0e0340c1af0882007818050120400c02808018040080050470f8b70d0306bc220801e06014048100300a0200601002001411c3e0e0b30c1af0882007818050120400c02808018040080050af0781002004008001cc62f4b72ccaf0882007818050120400c0280801804008004c1e0400801002404001c3007c1e04810028080180400901000c07810020040090100070c0200781204009020060100240400301e0400801002404001c300801e04810028080140400901000c0821e04a1002a0801a0400901800b07810020040090100072bc20078120400a02006010024040030380789d061100300a0210641102400c0d01e274144400c4200601102400b0d022478144400821c0601102400b0c01f478114400942005410020050030300811e04910029080190400801400c0781144009420054100200500281f47811440080150400801400a07d1e04510025080100200500283e0e0300882007c1e27518451124410c4290841904409004c470c11e061100300a0240821d0641102400e0c022478144400c420060140420d02400d0e0b7078184400c0280902087419044090038342cc1e051100310801805010834090034382dd30478100300a0240821d0641102400e0d0b30891e05110020060140420d02400d0c81e274124400a4200641002400b0c820478124400821c0641002400b0c820478124400a4200420c02400b0e01e061100300a0210641102400b0d01e05110031080180440) else (if j<26 then (0x81f8501183009812830080130480c82a09a2287a9d862148420c82204800e0e43209a1e8621083208a1e04800b0d43288a1e852108320881283800b120310a82608c2007e1e06415048110340a024060140200530e4310981f064110340a02608018050080138350c42307c150440d02406016040080134300741002004008001c300781001c04008001c300781002003008001c390b82809aa588a1e07218832082c4b0d42c0a222a861e07214832042c450e42e0981c8629785210832082c480c42a098230801f87819054120440d0280901805008014c390c42607c190440d028098200601402004e0d43108c1f05411034090180581002004d0ca2287a18852108320881200283287a188420c8220480080d83288a1e852108320881200283107c1102405008011c320c4200480a018021c3187a9d044090140200480c41f04608a1c0500801203107c1102604a0c0200480e61ea7618a5e0ca2e08a1c90d61ea7614a4e0ca2e04a0c90e426a9610a3e0ca2e08a1c90c61ea74110240500801203107c11822870140200480c41f044098128300801203287a9d84208812001c3287a1082287812001c3287a1082204a0e001c470f8380d0310c0af0b82c0a82809a2207e1e3c470f8bd0e0b70d0320c4302be220821e34470f8380d0310c0af0b8280981c8620c026083c470f8380d0320c4302be188300a820c11c3e0e0340c4302bc2c0a2220721483005810f11c3e0e0340c8310c0af88a1483006810d07d1e04510025080150400801400b120310aaa909aa588aa187a9d28390c426a9618a5e0ca2e08a1ca0d43188aa1852938328b8128328470f8380d0310c0af88a1e862148420c8220400a00444a120473183f0f8390e0350c8310c02e0b02a0a0268881f87941284811cc6110410f83b0e0360c83088820878f1103b0e4382dc350c8310c02e0a0260721883009821111c440ec390e0b70d8320c2188300a820d128410ec350d0b30c8310c02c0a22207214830058111128410ec360d4342cc320c2228520c01a0438470f8380d0320c43088a1e862148420c8220400a0044310aaa909aa588aa187a9d243109aa5862978328b82287243188aa1852938328b81283243187a108220480060c42a6a426695226851e67490c4266951865d0c62d0861c90c5226851464d0c62d0460c90c01f478114400942005410020050030300781002003008001c300741002004008001c300741002004008001c300741002004008001c300741002004008001c300bc1e040080100200080c01e04008010030080020300741002004008001c300781002003008001c300741002004008001c300781002003008001c300741002004008001c300781002003008001c300741002004008001c300781002003008001c300bc1e040080100200080c01e04007) else (0xa4250841f0781d06014048100300a020060100200120cc21078130400b02005010030080030300781002004008001c300781002004008001c300781002004008001c3e0e0b70c0220801e1c300881403006010611c3e0e0340c4302bc2a098230801f06415048110340a024060140200570c01f044090140200471203f0e4350c8310b82c0a82809922478d1203f0e4350c8310b8280981c4610c420d1203f0e4350c8310b0284881c4510c410d0c01f044090140200470c0200480a01802183007d1e04510025080150400801400c0c01f878128400a82006810022060030300821e04a100260801a0400881800c0c020878128400a820058100220600303007e1e04610026080160400801800c120310a9a9099a5489a14799d28390c4266951865d0c62d0861ca0d431489a1451934318b41183283007d1e04510025080150400801400c0c01f874128400a8200681002800b0c020878128400a8200580c02800b0c51e4410841100183007e1d04a1002a0801a0400a002c300821e04a1002a080160300a002c300741002004008001c300781001c04008001c300781002003008001c300741002004008001c300781001c04008001c300781002003008001c30080120280600860c020878128400a8200681002800b0c51e441084110018300821e04a1002a0801a0400a002c3007e1e04a1002a0801a0400881800c0c020878128400982006810022060030300821e04a1002a080160400881800c0c01f8781184009820058100200600304b1203f0e4350c8310b82c0a82809922478e1143c0e4350c8310b8280981c4610c420d12c420f0360d4320c42c0a122071144310438460f8380d0322c4302be298962187a1d862148420c8220400a0054470f8380cc322c4302be2b89e2187a1884e1082e088120300a0054460f8380d0320c2298962187a1d862148420c8220400a004c470f8380cc320c22b89e2187a1884e1082e088120300a004c360c8314891e461144410c42104400c0c41f878110240500801203107c11026080140200480c41f04409016040080120480e42a09a2287a9d07218832082c480d42a09a2287a9d07214832042c3107e1e044090140200480c41f044098200500801203107c11024058100200480ca1e8420881200183287a108220480060ca1e842088120018480c42a09a2287a9d06415048110340a024060140200520e4310981f8601183208a1c0601402004d0d4318881f8501183009812830080130300741002004008001c300781001c04008001c300781002003008001c3909a1e862978328b82287243588a1e852938328b81283243909aa5862108328b82287243588aa185293832088128324480c42a09a2287a9d06415048110340a024060140200520e4310981f8601183208a1c0601402004d0d43188))))) else (if j<31 then (if j<29 then (if j<28 then (0x40070100200070bc1e040080100200070c41d044090140200470c01d040080100200070c01e0400800c0200070bc1e040080100200070c41d044090140200470c01d040080100200070c01e0400800c0200070bc1e040080100200070c41d044090140200470c01d040080100200070c01e0400800c0200070c01e0400801c040080020380b4a905c0c028081c300789d040080100200080c01e27410020040080020300789d040080100200080c01d040080100200070c41f278110240300801203107c1102403008011c2f0781002004008001c300781001c04008001c300781002003008001c460a4250841f0781d06014048100300a020060100200120c41f0440900c0200470c41f0440900c0200470cc21078130400b0200501003008003032078120280600860789d044090140200470c81e274120280600870789d0440901402004707c9d04409014020047074110240500801182f0781002004008001c300781001c04008001c300781002003008001c2f0781002004008001c300781001c04008001c300781002003008001c1e274120280600860c41f0440900c0200470a4250841f0781d06415048110340a024060140200510bc1e040080100200070c01e040070100200070c01e0400800c0200070bc1e040080100200070c01e040070100200070c01e0400800c0200070cc1e2741302c050100320310741102405008011c300741002004008001c340741424c0c22c062140420ca0c01e0400800c0200070bc1e040080100200070bc1e040080100200070bc1e040080100200070bc1e0400801002000707c1d044090140200470c01e074100200400800201f0440901403008011c30078100200400c0200080c41d044090140200470c01d040080100200070bc1e040080100200070c01e0400800c0200070bc1e040080100200070c01e0400800c0200070bc1e040080100200070c01e0400800c0200070bc1e040080100200070c01e0400800c02000707c1d044090140200470c01e074100200400800203007810020070100200080c01e040070100200070c01e040070100200070c01e040070100200070c01e0400701002000711c3e0e0340c8300882007818050120400c02808018040080050300781002004008001c300781002004008001c300781002004008001c2f0781002004008001c310741102405008011c3107c1102403008011c310741102405008011c3107c1102403008011c312bc200480a018021c300741002004008001c300781002003008001c310741102405008011c3107c1102403008011c300781002004008001c320c020878128400a8200681002800c11c3e0e0300882007818050120400c02808018040080048380c01e060100300a0200601002000c0d0300881e0501003008018040080030460) else (0x300801182f0781002004008001c300741002004008001c300781001c04008001c2f0781002004008001c300741002004008001c300781001c04008001c340891e051100200501102405002c380991e06110030090200440901400c0c41d04409014020047080120280420c02184a104380d8350d0b34c93088a188520c8200681100bc1e040080100200070c01d040080100200070bc1e040080100200070c01d040080100200070c01e04007010020007118290942107c1e07419054120440d028090180500801483007810020870100200080c01e040070100200070c41d044092200500801203107c110248800c0200480c41d044090140200470c41f0440900c0200470bc1e040080100200070c01d040080100200070c41d044090140200470c41d044090140200470c41f0440900c020047118290942107c1e07418050120400c028080180400800481f0440821c05008011c320801202087018021c1f0440821c05008011c2f0781002004008001c300741002004008001c300781002003008001c2f0781002004008001c300741002004008001c300781002003008001c310741102405008011c200480821c0600860bc1e040080100200070c01d040080100200070c01e0400800c0200070bc1e040080100200070c01d040080100200070c01e0400800c020007118290942107c1e07419054120440d02809018050080148380991e061100308b0240821c0440901400e0c01e0400800c0200070cc22878148400821c0601202800b0d421874158440921c0601602804b0d021874148400821c0601202800b0cc21878138400821c050100380a00303308a1e052100200601202800a0d42187415844090180580a0128340861d052100200601202800a0cc2187813840080140400e02800b0bc1e040080100200070c41d044090140200470c01d040080100200070bc1e040080100200070c41d044090140200470c01d040080100200070de2f878188400c22c0a0208701202800d0e425874198440d22c0a0248821c0580a0138380961d062100308b0280821c0480a0034378be1e062100300a0200480a002c390961d066110340a0240580a012c380961d062100300a0200480a002c2f0781002004008001c310741102405008011c300741002004008001c2f0781002004008001c310741102405008011c300741002004008001c380991e06110030090200440901400c0c01e04008010030080020300781001c04008001c370941e05c1002c0902007018040080034300781001c04008001c300781001c04008001c300781001c04008001c300781001c04008001c3408a1e0408f02e070180480a002c3408a1e0400b81c0601202800a0f82d87817050930481023e098220701202800f0f82d8781705012042098220701202800d0c01e)) else (if j<30 then (0x70c01f878118400982005810020060030470f8380d0320c22287a1885210832088100280100c8af0821e04a1002a0801a0400a0030310821e04a1002a0801a0400a002c300781002004008001c300781002004008001c300781002004008001c300781002004008001caf08012028060086128410ec360d0330c83009022058140380c0180440300781002004008001c300781002004008001c30088a1050930308b0140420ca0c0af088a1050930308b018050108330300781002004008001c300781002004008001c30098a5060970308b0240821ca11c302bca5060970308b0280902087304a11c46110410f83b0e0340c830090220801e3c300781002004008001c300781002004008001c300a8a9098a5088a107c1e274a0f8380c0af2b4a9294222842007c1e274d1203f0f8390e0350d0320c43028300821e04a1002a0801a0400a002c300821e04a1002a0801a0400a002c300821e04a1002a0801a0400a002c470f8380c0240821e068160480e02806008e0e0300801a0480e02a080180228340c024080160480e02806810022d464f5374cd2f0882007818050120400c0280801804008004c1e040080100100060c01f078110400902005010020040030300781002004008001c300781002004008001c300781002004008001c300781002004008001c300781002004008001c300781002004008001cc62f4b72cc322bc240801a058120380a018023caf0781002004008001c3107a1d044090140200480c41f04409012030080120300791d0400801002204002430078100200440c022040024c62f4b72cc322bc240801a058120380a018023caf0821e04a1002a0801a0400a002c310741102405008011c300741002004008001c300781001c04008001c3107c1102403008011c300781002003008001c3007c1e04410024080140400801000c0c8af08012028060087318bd2dcb30c8af18c62f4b72cc322be2287a188521083208810028010118290942107c1e07419054120440d02809018050080148460a4250841f0781d06014048100300a020060100200120dc25078170400b0240801c0601002000d0cc2107c130440b02405010030080130330841e04c1002c080140400c02000c11c3e0e0300882007818050120400c02808018040080048470f8380c0220801e06014048100300a020060100200120c01e04008010830080020300781002003008001c3107411024052100200480c41d044090140200470bc1e040080100200070c01d040080100200070cc21078130400b02005010030080030310741102405008011c310741102405008011c460a4250841f0781d06014048100300a020060100200120d0b3091200591202a0801a04408b07c110240420c0200470c8200480a01083008707c110240420c02004707c110240) else (0x400c028080180438440ec382b41a06097051124400e0300a020e0c8200480a0100218b30891e051100200601102400a0c01e040080100200070c01e0400841c0400800203007810021070100200080c01e0400821c0400800203007810020870100200082bc1e040080100200070c8200480a0200600872bc1e040080100200070e034088180500c0280821c06010b0e0302941825c0c22c0a0208728382dc1e060970308b0280821ca0e0b7294180400c22c0a0208728471103b0e0b70d0320c01a0600e0300a020e11c440ec382b4a7294220801e068180380c0280840440ec382b41a06097050120400e0300a020e0ec380d022060140380c22c0a02006010d0c820048080180218342cc222841424c0821c060140420cc4f9bd0ec386a5124451063c0e0300a020d0e130478184400c0280801102400b0e0b72951063c0c22c0a0240821cb0d022284144400c820050108328342cc22284144400c820060140420cc0d0222841424c0c820050108328342cc222841424c0c820060140420cc1103b0e02d0681805c14048100380c028083838098a50408f0308b0240821ca0e0b72941023c0c22c0a0240821cb0e0262941825c0c22c090208728382dca5060970308b02809020872c300781002004008001c300791d040080100200080c01e47410020040080020300789d040080100200080c01e27410020040080020af0781002004008001c320801e0480a018021caf0781002004008001c4711038088200789d068180380c0280834471043b0d0ad088200789d058140380c018043c470f8380c0ad2a4a5088a10801e274c12847318441043e0ec380d0320c02408820078f11c440ec382b4a7294220801e068180380c02808404a1043b0d024088a10801e058140380c018043c300781002004008001c3207812028060086128410ec340902208420078160500e03006010f0d01e2741424c0c22c050108328342cc1e2741424c0c22c060140420cc12c2c0a02408c220842007c1c058150380d0180540471103b0e02d09c26094220801e068180380c0280844380789d060970308b0240821ca0e0b70789d060970308b028090208730af0821e04a1002a0801a0400a002caf0821e04a1002a0801a0400a002cc62f4b72cc322bc2408820078a318bd2dcb30c8af068180380c0280830c62f4b72ccaf09022058140380c0180434300781002004008001c300781002004008001cc9318c3300bd2e8b72cc322bc2408820078e318c32e8b72cc322bc1a0600e0300a020d324c02e8b30c8af09022058140380c0180438300781002004008001c300781002004008001c3107c1102405008011c3007e1e04610026080160400801800c2bc1e040080100200070c020878128400a8200681002800b0c8af080120280600870c41f0440901402004))) else (if j<33 then (if j<32 then (0x8204409c2506818442081c384791d0600c0280821c8111224791d0681882070e0b74791d0408f0308b028890208730380941e074180300a020872438094180300a020871c440b4290941a0609782080e0b70941023c0c22c0a2240821cb110290881e0741a0620820380b425088200781d42080ec2d0941e0740e0320420384c0250408f0308b02889020872c382dc250408f0308b02889020872c448e02d068184420c82a0825320801a4480e02a084190224382dd1e062100308b02889020872c448e1224781a060978320a820a0e0b74781023c0c22c0a2240821cb11138094220781a062104310a420b11e320941e06a120380a42206808b0e0b7094188400c22c0a2240821cb120470c8240821e4490a41890e4380c920069120380a82106283e4c01e060140481042104409002c444e02d068184310a1c384c01e061100300a02104409002c384c01e061100300a02104409002d3209820069120380a41880e2300941e062100300a02204808b0e0b70941023c0c22c0a2240821cb0e02d062100300a02070e232080188480c0280881a0228378c0a5078188400c0280821e0480a0034378bca5078188400c0280821e0480a0034448e0220781a061108320a820a110388c0220801e4610c42908283b8d01e8500e0310881a0424478c81e06a120380a42206808a0e2302941e274188400c0280881202800d0de2f2941e274188400c0280881202800d0c01e040080100200070d02347c154440902006014044090130390e02647c194440d0300a0240801502404e0c01e0400801103008002030078100200440c0200080891e0511002005011024050028340891e051100200601102400a0e130478184400c0280801102400b0d0224781444008018044090028384c11e061100300a02004409002c30078100200420c0200080c01e04008010830080020af0781002004008001c342cc22478144400801805010834090034384c11e061100308b0280801102400c0d022478144400821c0601102400b0e0b74c11e061100308b028090208701102400f0c8200480a0180400870d0b30891e05110020060140420d02400d0e130478184400c22c0a020044090030c9300b72cd326bc2408818058140300a0200601102bc1e040080100200070d0b3088a105093030080180501083303b0e0a70600e0308b0280824380d022060140300a02087018042c340c0222841424c0c22c06010832c340881e050930308b0180420ca0d0b3088a105093030080180501083304a1043b0d8342cc320c024088160500e030060110128410ec340902228420078160500e03006010f0ec380d0220500e0308b0280801804304a104380d024088a14811e060160500c028080180445471103b0e0ad29ca5089204781a0600e0300a021010434088180581424d124) else (0x941e0600c0280881d0024470781a0380a225081c473183e0e0320c430092220821e408c11c382dc320c43006a1803a0c02a08408d110380882007a0818440881e06818042081c470781a0380a820021c38478100300a0208740080e11e0400c0280840070e1304781023c0c0280821d04409003038078180300a020001c38078180300a020001c440881e2741a06010420811c1e2741a0380a42002203807a1d0600c0280821c80e025478180300a0208720380789d0600c0280800081102d2a41e068180410820384c026078180300a0210224384c8a50801e068180380c02808408c0e0b70951e0408f0308b0288902087313229420069120380a82106408a0e0b72b4a7098a587a188320a820b110c38e0a72941a064184420c82a08303b2e9342b4a5089140380d032084190434394c8a50801a4480e0280982106408c0e1302941e061100300a021044090030382dd1e062100308b02809020872c4430e384891e06819060978320a820c0e0b74781023c0c22c0a0240821cb0e1324811f0408f0300a020874190230483183209020879124290624392dc324801a4480e02a08418a4c82629420069120380a4189318382dc2e0a0262961883209820b11cc61103b0e0b7098a58620c82a0830382de3429422062140300a0240821e06810e0e0b78c8a5080188480c028090208781a0238382de302951e060970308b028090208734382dca50789d060970308b028090208734382dca5062100308b02809020872c382de3229420062120300a0240821e06808e0e0b78c0a5078188400c028090208781202800f110c38e0ad2a4a506819060978320a820d0ecba8d0a7294222851e8500e0340c22e06810f0e0b72941023c0c22c0a0240821cb110c38e0a90881e2741a064184420c82a08383b2ea388d0ad8889b06097050934400e0340c22e0a8220681140ecba8d0ad2941e276140380d0310881a04384731a322941e2741a8480e0290881a0234382de302b4a50882007c1e275184310a420e11c398c8a50789d06a120380a0250881a0238388c0a50789d062100300a0220480a003448318320c4240801f8791242906408c0e4b70c8314801a4480e0280982106408d0e532098a50801f069120380a02506408d0e0b70941023c0c22c0a2240821cb0e1302941e061100300a02104408b0e1302941e061100300a02104408b0e13448921052100300a0208741904303b4d122484148400e03208419042c384d1224841023c0c0280821d06410c0e0b78781825c0c22c0a2240821cb0e0b787a1d060970308b028890208730382dc25062100308b02889020872c382dc250408f0308b02889020872c38094180300a020071c44094220789d0681805d0824470941e2741a0380a02508808a0e0250789d0600c0280880091102d2a4250681805d0)) else (if j<34 then (0x41825c0c22c0a2240821cb0e01e274180300a0210720380941e0600c0280841e0024380941e0600c0280841c8110220789d068180410820473183e0e0320c02408820079022c3e0b4a907818050120410024440b4a90781a0601042080e0272941e0600c0280840090e0262941e0600c0280840090ec27294220780e0300841090e026294200781a0600e0300a021023047318a50789d0680e02a08408a0e0b74c0ad294220801f0789d820b110c3294220789d06819060974420830470e4a50789d0680e02809821022c382941e274180300a02102400a098a50801e0680e02a084089318384c02e0a0262941e820911cc61103b0e0b74c0262941e820b110c32b4a92941e0681906110820b0e4262942007c1e0680e02809821023038098a5078180300a0210024382941e0600c02808409002444094220789d0681805d0824470941e2741a0380a0250824440b4a90941e0681805d0824250809f0781a0380a0250824380951e0600c0280821c81102d0951e0681825c08204811cc60f8380c830092220821e408c11c390e0b70c83006a1803a0c02a08408d318382dc300b8280991e820911cc61103b0e0b70c02647a08284811cc60c8310c02a098248882007e1e408e0e4382dc320c4300981a8600e8300a02608408f0e02d078188400c028082038078180300a020001c2047c1e0680e02a0800880e02d478180300a02070e020478180300a02002203e0781805012040001c440b51e0681885c1002080e01e0600c0280800070e01e0600c0280800070811e0680e02a090200220382dd300821e069120380a82106408c120478fa380d83248820478991c440e4380d8324610c0290828324c0240821e0480a0180224324c020068120380a82006008a0e4384c5300b82809aa587a1883009820d11c440ec390e0b74c93087a188300a820d0c8314c0240821f8781202806008b0c8314c020068120380a826080180230204781a0380a820021c2007d1e0680e02a0982002243e8c12d07818050120420881202800c0e23049c1e062100300a0220480a0030388c125078188400c0280841e0480a0034204781a0380a0260800880de2f2941e062100300a0208781202800d0de2f078188400c0280881202800b0e025062100300a02071102d0951e0681885e1002090e027078180300a0210020380981e0600c028084008294208781a0380a0240840890e02d4951e0600c0280820380809f478180300a02080f82d07818050120410020440b61e0681805c1042081102d0881e0681825e0820378bca50789d062100300a0220480a0034378bc1e062100300a0220480a002c44094220781a062101c3e0b41e060140481040081102d0941e0681884108203809c1e0600c0280840080e026078180300a0210020a50801f0781a0380a8210224380) else (if j<35 then (0x8243e0e0320c024888208781202806008c11c320c02006a180480e8300a82006008d0c8200781a0480e02a08018022847718440ec380c02007a188320a820c0e23029c1e062100300a0220480a00303b0e23429c2207a140380c0280881a043438adc220789d0600c02a09020a11c382b4a5088200789d0600c02808303b0e23488818050100380c0280881a0434382dc1e060970308b02809020872c382dca50781825c0c22c0a0240821cc0c82047c1a0480e02a080180228380d022478180500c02808018042c380c8240811e060120300a02006008c128470e0302951e0600c02a09020b0e2b72951e060100300a8240828380c8240811e060120300a02006008c0e0300881e060100300a020040080030320811e068120380a02006008a11c440ec38adc30478180300a020b110382b51e068180400c02808283b0e0340891e060140380c028080180434320811e068120380a82408018022c38078180300a020001c380c01e060100300a02004008002c38adca5478100300a8240824440e0220781a061100300a020a110382b41e068184400c02808283b0e0342b422060144400e0300a02006010e0ec342b41e0500e0310801804283b0d022078140380c42006010a2ddaf078184400c0280841102400b110c38e0a74781a06418051108320a820d51dc64c91e0691203a0c02a0801902303b2e8342b51e0500e0340c22e080180434384c11e061100300a02004409002c3b2ea382b4a726c18051100380d0308b82a083d32099204781a4480e8300a82006408c104c08d0ab0891e06016054144420881a04384430e382b5a94781a06418051108320a820e0e0b78d0a50891e062140300a0240821e06810f0ecba0d0222851e0500e0340c22e0801804383b2e83408818050934400e0340c22e08018043c384c11e061100300a02004409002c380789d0600c0280841c811c380b425088200789d0600c0280830380b525078180300a0220024470e0b70c830068180380c02808408c0e0262941e0600c0280840090e026294200781a0600e0300a0210230380951e0600c0280881c81102d4781a0621702070e0b729420878180300a0240821d0230382dd302961e0600c02809020872c382dca50801f878180300a0240821d0234382dca5078180300a0240821d02400c098a50821e0680e0280840890e0b74c02e0a0262961e020911c440ec382dd30098a58780828382dca5088a1478188500c0280902087810e0e0b72951e062100300a0240821cb110c32b4a54781a0641825e10020b0ecba0e0a729422478188500e0340c22c0a022044039098a50821e0680e02809021022c38098a5078180300a0210024382941e0600c028084090024440b4a906818041081c382dc250408f0308b02889020872c440b4a90681805c1042080e0b709) else (0x2a41e06010101e2740841c411c380c82082850c80a08380c92002844880c0826294200290214c60e0b74c0a514a507808400411c390e1320800a1a380c8264800a15470c8268284121470e4320982082872b4ab0601483058891803030e4384c8260800a18398e0320992002864880c08254780821c40951e0600810470e43809a20143202820621408250780821d001429078184404120470e43809a0a181883028880c084811c390e02682868961e0611082058940a40830b4184403098200290210470e1328982002864e22002838e0324800a11228600c0c18442080d470ca0a0e1e46014030489418442081025020870c2d060970c25020870c390e02682842b60c08384c0ad078184400c0280841102400c0e01e0600c0280818386dc22078180300a4240824384c0a5078184400c02808411022c470c81e068120380a82006008a0e0302b4a50882047c1e8620c82a0830384c0a50789d061100300a021044090034382dd302941e061100300a0240821d04409003c470c81e068120380a82006008a0c9af09020078120280600890c9af0801a0480e028080180228c630cba2ddaf078180300a020a0e030078180400c0280801002000b0e01e0600c0280818470e0220801e0600c0280824382b4a72941e0600c0280)))))))
def genIndex8 (j : Nat) : Nat := if 7 ≤ j then 0 else (if j<3 then (if j<1 then (0x27692177934b4507240b9906afc0000034d026de49050c0d02a4c12b52081a038cf0003c000f0001831df4bbd92abf000340724486bc000c0a93c00064aebc0007086ec8bbf4e43c000346d81a1af0002d8b7b4ae51abb9074689c0008dbc000a6152529d5015c2ae5a50388242a0428c245507044881a6a97c000f0003c0006c7e582a3c032b1203f0003c000f0001e2e596893cb6720057c000d2ba3c000908d58c00a4a4fc000f0003c000f0003c000a0eefc00070d67c000f0003c000f0003c000f0001532ef00020a8180c29c9bbf0e37c0006c0da22a2f0003c000f0003c00074cd61add32db00b27f6bffc0000220dc287c108a41dfb056cc219302573008b01b3c000ccf215a22d0b43c14160e23c000f0003c000f0003c000f000040a7f000141aef00020a6e602221423f0003c00060e4f4240469cbc000f000352e556c52317bf0003c000708ba91b354145cbfa14b6c4a20f0003c34bb0a4bc00080ddc825f6509100acf0003c000f0002c362f0000831960b264ae1805ba007580603c000f000151f6f0000db70f0002035d20dee40a10076f82b5f000181ffc0624034221063c000603f40325d0109410ff29965332f000340bbb0591706bb0bf0b1b9708684a0d64ac15254c47cbc000f0000929c14c144122d42ff31916495fc0004064d588934baa4382d0fd601e516a75c23c548014093c044a83a7605dbc00032a6091a75094fc000f000180b6f00039343f0c4942e83c1185089f040803e67082d010464a87c000c0ac10be8f0003c000f000289d1c2e53c00002f6641b5f0eeb4237f0003c00050f3393e2f03e143ad229ffc0a994974382000420c00183810c1c4032a0800c00200021448a910a28086000d9090600486ca0439b0408000440800200440050034710042428114041004e083ad56040800818b932a3400200085800c0861d0a0020000000000014ea90c2c08a060c20120181820a1038d000000618082070008104020c5800c307810c24301062828174041811c00b02301c018065c2060a10282001011c0e304063000119000860214100060618301080068020242120c4418202100840210018142020004003091e085030c08202300030416040000418005040c08100448216e1800e060818b000801102100050c04080220020c060020e02301002204302020c381001800b0a042880a2c3810008103000808000882000018010001c710040c09a1414480020000c00100810000e89003068038001050004a021404b8000002810008081020468d202828604084890e00101003c0881c0800102080060604a011e0c5840400005121030a0600d810a2000012300060018080020080002002011870300060c1031c00c01044010302240810c288011800a0000105020a1d0891e34081220000500242820410182) else (if j<2 then (0xd7bc00090d73c00044acfc00040bb9c119601b6431af0003c0f6f000392581c18301f8f6fa91234c0be5c1a160b28886b74c47423ee6b92022fa2f25494184c8e8bde569d41c09f0003c000b297b410cf0003000bf0000041a10f6fc000f000293192097bc00022a5003dd907d503663280fc000605c4c3cef6f9bc000f000098bbf0003c00020f2cc0d750500c26794a5ec12824b33c0009495b4221b087fc196f0000c334f0002c3c3d48309b9b42e5bc000f000300df8080cc2d1f0003c000f0003c000a08ca038f82e23d23c0049151ea706a7c000b2b53c8b8f0000819182c8ec2c3f0003c0009047f0ba920cc60b9350b5fc00040813c000621f2cb63f000353f4b04d7c00084e5bc0002c117c00015047c05cd200d9a1c2057f12bf2019bc000b46794007a0f57032ef0002c139f00001a33f0003c000828e8811ad2bfed85570214833aa01d2da68f00018288f0001c01d702ac11b2f00035237c2e2bc00076603c000f0003c000a4d219bc490437c00026f34c161f0002540840ac819ff02dbd4001e2b7d83ab6022a0271300d600c6f0003c000a0b594be7d0986d39e20427c000a0363c000f0003c395f00ca5052f00031a34207759310905b3c000f0003c000dc0dfc00042e1b12a3f275c4349b6883c00040937c00090b4e0006d0c7e488060933c00004e37c000f000382dcf0003c000cc4e24bbb800b3c000f00005322f0001f05ff0003c000f0003c000748be83c55265fc000a0574807ff0003c00044bd74010f00014ae3507bc02ccd0ce3c000b0b51139ad0c1fc000e060982e5f0001321ad241bc000e0841c1c6f0003c2cbf0003c000f0003c0003088fc000f00000108f0003c000c0f8c41fbe02f7c000a68ab4329f0003c000f0002c19ef0000419220dc5c36b703f3c000f0003c000f0003c000b49a3c000949b41a0ff0003c000e03efc00034cefc000d0bc7c000e277082e474d11c3bca2d88104ee0a894026f000383532cf2a834710619fadd10b3992a6d0e03c25d22a03c00024f1d427a62dd280aee242d4357709e55a773667b827700e6b3385d0bb7c000a0371c2a624a9543d3f0001319a60cf743b9f00008bf24c6e943a0a0b8a4acc249e3415986a1780cf36e7bc0002481389d8f00001276eef3843f0ac5f47005f000181cbb078a1a13f0003c0005090441b8021804987f0002417f009999a8fb0307c00080c9fc000f0001930100e078a4c20a7f021234f351aa3f0003c0002046081f6309a553d19242b806f3051ad25bf0002c009049f3c000c0bef0248e42fbca4d7036bc2f512d7403b584ccfc000f0000015cf302130632038851a4021ed81c73100c01caf00024065048d7000af0003c00060ebad3706056b3b90f000271bca0fee4037acf03c000f0003c000905edc131c48abc00080bd1c00460364c) else (0x11f55066940d23432f020fa0ecdd050046c7805e309fa433ea0767c000e28c503f840c1740db123f7c000006d3c00006c0cc205f0003c000f0000432af0003c000f0003c000108a7c000f000382dee5037c00082433c000f0003c000f000392ca00273940af00014063f0003c000ac6ed5aa8f0003039e10734cc18f0003c000e6e620132a06f1caa2a00d801cee0263c0007eeef72bd250788299f0003c00030277c000f0000c87df00007a6df0003c000f00007049a4841c37854c2bc00072f948153f00015053f0002105cf0002326df000288d3b0e2f00a460a97c000f0003c000f0003c000f000272f5f0003c000b08d313b9f04b7c00000f598b098079ec3f27101fc3a9f000349bf94a93c0002c19f89958240bc000f00014372f0003c000f0003c000f00010a82c2f365231f0003c000f00014aac868b7c00040aa7c000f0000005d8ed88000cf000000f5f0001930d40f02f2f960657c000f003f03edc01a3c00010aa3c0002668fc000f0000c087f0ff3c00060b9b532510967813000cbdb3c21085c4be95c4f5814f40167c000f00014c1350086840884957c00090f63c000b08518250200eccbbf547b18016e1012834f1016e81aaf00018368843478151f4b27c34882624490f44f6a04156702a8907d6faec162f0798c39c30acec0c2a0973c0002494cd27bf0003c000b6de7c00070a6903a5b682849ea0015a51b0f0003c00022c3fc000f0003c000dc4ffc00072db780fe30ea35b0af0001c18e8220bc000f000241d20050c411c40d538b0674f1bc000b0295840f2489bc000f05ae40ecf0003c000005f492a2d08c793f342dfc02fdf0cb1806bf0001541f209194291f00018031d614d80baf0003c00060a75c137f0890c1b9f0001b19b80c27c00080cc1cb9c36defc00060063c00024f3bc000f00005aa4f0003c000f0e24ca9ff0003c00074837440530ff7c00000ffb839985026814c80a50c03070193bba7bcd73c000304cc5a31c28cf401bf0001004af0003c000f0003c2587108f1aeaf0000440260622c106b09f290c8f00008b2ab08a2933d700e7c000f0000420c74e3e80084468fc000323121ae5f0003c00012cd38157b0a9cd364f000342c77007bc000f00001afd5c17b0398365a0f05a80e9b7035f0003c000f4327c0004c663c000c2420b06590ba74a5f00c8e0a321482c028df0001d250d0ec2321b907f9c98a20ed983af40e4b8a5010a3fc000701dbc2a09100600bc409b34a1bf0003c000f0003c00066e53c000c0c890a2ab1058014bf0003dc163413df3e3f0003c000848cd9b61bef12013df0003c9d5f0003c000f0003c000f0003c000f00029aa2f0003c000f0001433cf000000d444f858b6b6081f0274f00004126f0003c000f000203f4f05fbc00024cc7c00000926441ec07a8c308f00028373a))) else (if j<5 then (if j<4 then (0xf0003c00092ae0939d34d27c2ddc000a4310348e00b84700fb128d4016852f150b0603acf0003c000f0002c8fe766b00c1e20c449407f00020a22f00034152f000182b1f000203698288c93286efdfc000b03bd40b3f0003c00046d57010ba084488c832f7c819df0000c2d5f0003c000e0f280bbcf00004275c4b3a83a4f0001524aa0103c000d02c4432b90dda8011568f7c00080856422d20037c000f0003c000225c4440df000180e0f0000c1afe47e18a27f0003c000f0003c00092784437ff000212ecf0000d359c0dfb82dbf0002c996606f502e390393d327e09e2424f20183c000f00000103249254b98c1093c000f0000b097e01dfc000f0000d32130b17d96d44a19437a20c1881ac62f03c00054ca8c1839013193ae9651143fff0003d2c0b217198c0a059a03daf0003c00094153cacaf0003c000aee170320f0000933ed05c3c000f0003c000e04d3c000f0003c000f0003c000f00010beef0002c1d3f0002d336ccf560a4f32ce752bc54be7c000800cfc0006ce2442ef5ee3ccc1f122ffc000105430168407169c0710233c00050253c0eeb2df988fbf00029b9dcce3f0270104439b56f00030071a6bf1534f449dfc000f068389ddd01e3c000f0003c000f0000c0458c65c5938b0690919f4032052145481e521fe3017c000f0003c00090a38185962cd773cef0003c000f000101a646c4fc000f0003c000f0c608b703ceead994705088281f00011296f00030410fcf5bc000949a4c0e8f0003c00060d4bc000f000280d0600fd0290f0003c000f0000d388f00030000f00020bfbf0003c000f0003c00062327c00042ddd4289f0aa88144e011d81cc5076bc000807c9016ab6d6401f1f0000b15c14787c000c69c5c2b61632fc000a0cdab19ce22dec364f0003c000e8b9b124fd6ca940e6408ed43c2d101bc000f00034185f0003c1b3f0002c0fa80f4283a300c3dc2f7f0002005ff000000f3f0003c000f0001835a60fba0af6f00028421f2414c0e7f00028a4ef0003c000d0c074986a491b52a81cbee529150cfc82af40583c000f0003c00010f4bc000508ce5a45f00028934f0003c000f0003c000f000103dfa434bc1d0508ac438764e6143f3f000142eaf0002c26b6269f9324901f54400f0000818401044002a127e542a16c01800eae032c936600d7cc3d7628a482f010d31985ca65ffc000f0000905bf0003c00090faf8129802184a26505ebc00064c39d28cf0003c000f0003c3dcd26e3c000f0001c1bee105fc000f00029bb5f0003c000f0002b13940327cafd8105302b4021fb9bdf506ebc00090a1ac1e8f0723c000f0003c000f0000d252cd02fc0001015741f0002df017400880122bd082bcb68e0ab882cd20dd74337b276d017294cd1d240745a89221f0003c000f0002caf310a56808f0506cc1b7d029a) else (0x93a4d2cbfc000025cb52c5b298fc000f0003c000f00000227f00021aa9f00028121f0000d96ac0113c000f0003c000f000080cdc4936c181f000070a3a087bc000f0003c000f0003c000f0003c00052a9d8c06a04bfc00020effc00064f26b2ddf0002418bf0000184e30347c000f0003c00012da8c93bf0003c000e23f3c000f00018a5cf000280f4f0002c054305cc0b088059fc268e07e48208f0003440bf0000407ef0002802240b62c0703ef8d4a83e028bc000404ebc00060db7c0001292bc000f0003933800afbc000f0003c000f0003c000729b2c16330f10890900d9fc000d4969c136c2e4883be942dec14af0003c000908c3c000d2b4040b2f0003c000f0003c000f0003c0001296b80ff72400802df0002c1bbf000203d1f0003c000b06c3c390f0002305d86f57c000f0003c000f0003c000e0e0d434ef0001428b1ca6382bd7046eca92f05bd41b19095d4343f0003c000f0003c00030b1bc00020127c0009041eda2cf000283f9f0003c0001680bc000f0cefc000348fd4358b0fdfc000f0003116bf0003c000f0c000081222a7c00000c87c000146a942479c0d240cc5ce4bc000f0003c000b078fc00013039c0e9f0a78c0e372f0cc067f009c9a9c90ce7c000f000242bff00030a95f6f18427d70a28d3d6d0edd10cf80e1a8304a0483c40a00e8bc000f4dc780c5f1067c000d013bc000d005c4111f000191a03298bc000c02114190a00f08b6530637c000f0003c000d0febc000f00034b66f0000c0ddf00014bcca02c3c000f0001524c308e3c00042843c000668a3c36c0090d4420f0003c000f000241cff000201eba09ffc0006048fc00026fc549d2f0003c000f000182adf0003021812e4403158011bc000f0003c000f000201fdf000151f14500fc000f000052dcf000092f8168e2018cf0003c9b9f0003c000f0003c00032e1ed1b7f0002023df0003c00080e44040980095b145349210365f000341d4f0003c000f0003c0008cbf3c000f0003c00090f27c000f00020b17f0003c0001496741c2f0003c000506b7c00044c83c0003480bc000f0000020190f7a92b2f0003c0001c5c2d1abd084fc00000093c0003c123c000900a2c2841026900ceb0b13c000f0000836a7066cc28cf0000c3bda05d7c34df0002c3e02c069c117f0003c000f00038413d0235116c3104bc000c03cbf1a2f0a0201b6f0003c000429c94a4902c87c0002075bcae6f09abc00076dc48b3e30f670a0eb09c9c0f034abbc00090578019f22217c00042a998a67e0ed390c0f0001c36e10f87c000a0d8fc00094cdfc000f2e97c000c4697c0000cd5782e7d098973ddf000282736098f02fff00038256c4b214023f0000c06994d1a032de4cc10bc244fc202c8f00000209503858062e0c0c014d00557c000f000340ebf0001419850497c000)) else (if j<6 then (0xf00024169b0c704998b00bf8a1c4068e8a60b6f74123200948133c72a17c000f000182dab01b9131bf000081d7b0c5bc0008217fc00022e93c000b46a3d33af00038285a0aebc000a01ccc04fd0df3c000f00001bf33c50fc000f000182e1f00008bcbe056011a654ac5f137a28764360f0003d3fd80f23c00010c5fc000d28878154608e891ef928d38255f00021847c0994023914c5a43c1e0cd60a4b82814cad104c9ac090f0003c000a04ac40f110c4c03500283f80de34b11124bc6de341de40946d2b7a025b8a1fe044d9a4ef000282f875089812ef47f282cf44e999341d0793c000f0003c000a0ee153eab61a9029330457c00010bc8d363643100b83648e5c1b230d1bc000f0003c000f0003c000ecf139420b4a7bc000e68dbc000f0003c01ff000182bb5c627c000f260d1347f00000379f0003c000803dc41dcfc6e1119df0003c000f0003c000b00d3c000f0002424e56e41c2f6925c3c000185b68ade60c2e52952024810d40025fc00041070cb2030dc0c244f0003c000a0225c9d314fe94904f0003c000f0003c000f0003c000c09bbc000f00021a32c01e78114f0000409e10763c000246a7c00084c274bdc14ea59c06705dc82b840983c00092b4c82aca03960a48f0003491022407c000f00010187a4cfc490d5cf4bc000f0003c0001268a92791059741ece2b73c3e46295c02268103183e7ccf69d3acf070c4a44f00005280f0003c000f0002904bf0003c000a0407c8cc54c2ec00e34edfc000a4abdc40ec02f9f21d12efbc000804179378503b60314f0002124ef0000413cf000001f350837c000f0002d2cdb0eaa802bf0003c0007c5cf0053f0003429b44ca502ab88ba3c000c04ef506af000191932ef0a4197f000049da72ad211eef0003c000f0002435bf00008050f0003c332f0003c000f0003c000d0af012a9f000282f34043bc000f0003c000e23044b4ff0003c3f62ef2bc000f0003c000f0003c21c32187808002b97c00090f1b41c0723ebc8d0e46bf199d32eafc000f0002c3b280b83c000c4e1a4985f0003c00040e2bc000f0003c000b023b007af0003c000f0003c000f0002c2b7907254b3010b7c411df0002820022227c000069d991b53c61fc000e096c42b9f083bc000d06641b09f0002ca12064fb42c2b067041799092bc000203545340f0003c000a031f4355b0877c0d6b0d03c00090267c00052cae425a407b6c22ce2610c083f0003c000f0000c14ef00025852f0003c00074dcfc0009434fc00044a2bc00050c33c0001217908bef000243a1f0003c01a404a819f484fe75afbf27ea001920c9990d0a0208d22c30df4c9be33013c000d07a44149f0003804de07dfc000f0003c000e02bfc000f0003c000e049c00a010d87c00020313c000f0001bb89f00018178e664dcbd8c03e51a69f000) else (0xf0002d04df0001c1e0f00008a027107e7af5c0c38841d7012e40b4f000258c720e5340c330e7f88c76488bc0003308fc145a063cc25442d47c0008069fc00086f23c000f0003c000f0003c000f0003c000f0003c0007016100a3f000041bff0003c00052302003a80403c00020e13c000c6144c05150fc44bbdb0bf841fcf0003c000f0001d864f2ff3c000f000343cd34cbd59ec06d89d3a1d2844c8fff0000036ff0003c000f000103eff0003803880787c00070a0bc0004281c0862b21fd02fa049f7c000f000301f4f0003c00070d06039680f1fc00090187c000f0001541af0003c000f0002818a12fe5d856f00008298f00000b2ee45b5c09ba0ca18302f00020029a0e6fc000f0003c000f0003002ef0003426f7022fc2c0aceefc000b0fa74baa90017539f5c6861b05b4608c1c48027e411ebcfb55339f0002c012f00020884f0003c000942ca83e5f0dd2c1ee62dcfc000f0003c000f0003c000f00008202b431fc00040b67c22ab05f3c000c4fbbca24d6a86718fa4972530cdee8bc000f0002c043a0c6f12e900f3fc000f000000bf36137c000f0003c2d2f0003c000f0003423f900737196f00024091f0002739050696439d94607c000c4b92ca544ce88038e20653c000e5049cb76d5086ca28a04b1013ebcd8bc16d70300c96dd70069194547f80a8a901efc0007004fd2f07088bc00070c7bc00020d5bcbc132de973f7f0003c00014dca841b941a3c000dc172d16f0c19801a8f0003c000b0d45931c7d033813f0092fc000feeebf3a7f000343eaf0003c000000815ae9f0003c000f0003c000e2f93c000f0003027b446bb9406f0003c000602a3c000a0d2880b8f00009ba6a6b094225804e3c148f000082ec202b6181a30ccd43d4d0d11c04124a2381472869c91d9f27988b22546b543e20000c1bbcc0e17c0008055918c4f0003003df0859834520050c90356e7c42eba0c3542642014943e8f0000028380a597165fcda9007cf000143ec7045bc000f0003c000d2d69029c40122839780a5d81fa145a3c0003601b33bcd0ec7c0b5f0002c324f6fe840aa3075401a2847cec06a149e91beef0003c00))))
def genData9 (j : Nat) : Nat := if 15 ≤ j then 0 else (if j<7 then (if j<3 then (if j<1 then (0x5486ff3aa417f9d510bfcea305fe75146ff3a8a17f9d430bfcea10dfe75082ff3a8217f9d230bfce8985fe740c2ff39ea37f9cf50bfce7905fe73c42ff39cc17f9ce51bfce7285fe73886ff39c417f9ce10bfce6885fe73182ff398a37f9cc50bfce6105fe73042ff396a37f9cb50bfce5885fe72982ff394a37f9ca50bfce5185fe72842ff392217f9c860bfce428dfe72142ff390417f9c810bfce3a85fe71c82ff38cc17f9c651bfce3285fe718c2ff38c437f9c620bfce2305fe71146ff388a17f9c430bfce210dfe71082ff388217f9c351bfce1305fe70946ff384a17f9c230bfce110dfe70882ff384217f9c060bfce028dfe70142ff380617f9c021bfce0105fe70042febb6a17f5db20bfaed885fd76982febb4a17f5da30bfaed105fd76842febb2a17f5d920bfaec885fd76142febb0417f5d810bfaeb905fd75c42febacc17f5d651bfaeb285fd758c2febac437f5d620bfaeb085fd754c2febaa437f5d520bfaea885fd75182feba8617f5d421bfaea105fd75042feba4617f5d130bfae8185fd73d46feb9ea17f5cf20bfae7885fd73982feb9ca37f5ce50bfae7185fd73886feb9c417f5ce10bfae6885fd73182feb98a37f5cc50bfae6105fd73042feb96a37f5cb50bfae5885fd72982feb94a37f5ca50bfae5185fd72886feb94417f5ca10bfae4885fd72182feb90a37f5c850bfae4085fd71d42feb8e417f5c660bfae3285fd718c2feb8c417f5c610bfae2305fd71142feb88617f5c420bfae1a8dfd70946feb84437f5c051bfae010dfc76942fe3b4617f1da20bf8ed085fc76542fe3b2417f1d910bf8ec285fc76082fe3b0217f1d720bf8eb885fc758c2fe3ac437f1d620bf8eb085fc75582fe3aa617f1d521bf8ea905fc75442fe3a8617f1d421bf8ea105fc75042fe3a2617f1d030bf8e7885fc73842fe39ac17f1cd51bf8e6a85fc73482fe39a217f1cc10bf8e5885fc72842fe392c17f1c951bf8e4a85fc72442fe390217f1c560bf8e2a85fc714c2fe38a417f1c151bf8e090ff370443f988421fcc1510fe606887f302443f903221fc41510fe206887f102443f803221fac8220fce4310fe632c43f319221f94c910fb6611877b50943bba8ca3bed8260df2c0306f676c437abb6217e9c051bf4e010df970146fcb80437dddb10beeec885f671982fb38ca17d9c630bece3105f671182fb388a17d9c430bece2105f671042fabb6217d5d910beae3305f571942fab8c617d5c620beae3085f571182fab88a17d5c430beae2105ee72182f7390a37b9c850bdae4305ed72146f6b90a1779cc60bbce628dde73142ef39841775cc60bbae628ddd73142eeb98416f9d030b7ae81857e75182bf3a8615f9d421afcea1057d75182beba8615f5d421afaea104fe76c427f3b0a13f9d8209faed884fd761427ebb0413d5db10) else (if j<2 then (0xfdc0d10fee05887f702443fb3b621fd9d910feceb887f675443fb39e21fd9cd10fece5887f672443fb38cc1fd9c650fece3187f671883fb38ac1fd9c460fece2287f6710c3fb38841fd99710fecca887f663c43fb31a21fd98b10fecc4887f653c43fb29a21fd94b10feca4887f651147fb21e21fd90d10fec65887f632443fb10843fd85910fec2b887f615443fb09e21fd84d10fec25887f612443fb08221fd81b10fec0c887f605c43fb02a21fd80f10fec06887f602c43fb01221fd5db10feaec887f575c43fabaa21fd5cf10feae6887f572c43fab9221fd5c660feae3287f5718c3fab8c41fd5c560feae2307f571143fab8861fd5c420feacb887f565443fab1e21fd58d10feac5887f562443faa9e21fd54d10feaa5887f552443faa88a3fd50f10fea86887f532443fa8b221fd45810fea2b887f515887fa8aa43fd45510fea27887f513443fa89621fd44910fea20087f506c43fa83221fd41710fea0a887f503c43fa81a21fd40b10fea04887f476c43fa3b221fd1d710fe8ea887f473c43fa39a21fd1cb10fe8e4887f465c43fa32a21fd18f10fe8c6887f462c43fa31221fd14f10fe8a6887f452c43fa29221fd10f10fe886887f415c43fa0aa21fd04f10fe826887f412c43fa09221fd01b10fe80c887f405c43fa02a21fd00f10fe806887f402c43fa01221fbc9b20fde4c907ef25c83f792a41fbc8621fde41107ef20083f7390c1fb9c851fdce4287ee32843f719221fb8c810fdc4290fee20483f6b90c1fb5c851fdae4287ed32043f693241fb49720fda4a907ed21087f690041f7cd130fbe61187de73183ef398a3f79cc50fbce6107de304c3eeb98c1f75cc51fbae6287dd73083ee9a261f74c030f7ce8187bd740c3bfab6a1dfd5950efea7a877f53543bfa96a3dfd4b50efea4a8f7f52543bfa8ca3dfd4451efea12877f50143bf3a8c1df9d430efcea10f7e75083bf28aa3df94150efaea3077d750c3beba843df5d420efaaca877d53543bea96a1df54951efaa4a877d51147bea80a1bfd8260dfced886fe761437f3b041bf98160dfaed886fd761437ebb041bf58060bfeeda85ff76c82ffbb6217fdd950bfeec905ff76442ffbb0a17fdd820bfeec085ff75c82ffbae217fdd630bfeeb10dff75882ffbac217fdd560bfeea985ff75486ffbaa417fdd510bfeea185ff75086ffba8417fdd410bfee9185ff744c2ffba0617fdcf10bfee7085ff73582ffb9aa37fdcd50bfee6905ff73442ffb98217fdcb10bfee5085ff72582ffb92a37fdc950bfee4885ff72042ffb8ac17fdc550bfee2985ff71482ffb82a37fdc121bfceda85fe76c82ff3b6217f9da50bfced185fe76882ff3b4217f9d950bfcec905fe76442ff3b0a17f9d820bfcec085fe75c82ff3ae217f9d660bfceb185fe75886ff3ac417f9d610bfcea985fe7) else (0x2c95dc4a9125231282293724984a4a8124389198488ea424120188f7f477da39dd1c0a8d8a467ea31e517d88b5f457b22a35142489974489a2261103a87a2439821ad50c6285b6429da12dd089c83e541b520c950554822f40f5205bd01e880a640159fec0fec47ee73f361f80cfb7c7d313e761f29cf8347bd53dc81ed08f5587a5e3d081e5e8f25878de3c049dcacec64756f3a5a9cfece682728738fd1c590e18a6ff0378d9b918db186cdb36199ade4d5906a2034bc1a340d050679b3382999e0cc0c655e325698ff0c696629a310b18648c1f8605d2fe817d0cbd7e5e4d2ee917580b9ca5c6a2dfc16e18b64c5ab42d1c966f8b27458b62c0b95e04ae0c56942b11156c0aa7c54ba2a1f94f34a6b652e9293b94814a31450f4283c93ff89f184f1a2754138909b644d4026671317097c24b6f257e92a2c943249d424c792528920a48b7243d920fc8ff447b523b811c888da84686231c117a88b38452a22729128088b6441621e410de8865842de21481090883e841a6209e9037480fa40381ff98fe947eae3f091f500f9007bc03d9b1ea68f39079083c241de20ed9076083a381cb18e2a46fde37351b660da406c7235be1a820d0bc66b432b219128c73861f2302417a78ba305ba42d06161d0ad94552029bb14730a0684f1a26d31303894ec48de23ac116b88808425a20580fe587d883d501dee0e9a071e837801afd0d140654c30fc17bb0b73058442a9c147909d204b8424181137083103e7c1d940df506900312c16ec0ab304ef0242410680771034e0171c09e4042601a8809f0036000db000300003ffaa261ffd4530ffcea987fe73543ff29aa1ff90d50ffc0a987fd754c3feb9aa1ff59510ffac6887fd548c3feaa261ff54e20ffaa7087fd53543fea9a41ff54d10ffaa2b07fd514c3fea1aa1ff50d20ffa6b187fd054c3fe21aa1fed4250ff6a0a87fb20883fd90241fec4210ff620887fb06943fd83461fec1a20ff60ca87fb06483fd82c61fec1620ff60b087fb054c3fd82a41fec1510ff609187fb044c3fd81c21fec0d10ff605087fb02443fd380a3fe9c021ff4c0307fa50143fd18061fe88020ff420087fa06843fd03221fe5c051ff2e010ff950143fc90041fe44010ff20d287f9068c3fc83441fe41950ff20c907f9058c3fc82c41fe41610ff20a987f905483fc82a21fe41130ff207087f903443fc81421fe40910ff00d087f806443fbbb621fddd910feeeb887f775443fbb9e21fddcd10feee5887f772443fbb8221fdd9710feeca887f763c43fbb1a21fdd8b10feec4887f753c43fba9a21fdd4b10feea4887f751947fba8aa3fdcc910fee2d887f716843fb8b221fdc5810fee2b887f715887fb8aa43fdc5510fee27887f713443fb89621fdc4910fee21087f710043fb83621fdc1910fee0b887f705443fb81e21))) else (if j<5 then (if j<4 then (0x1509846200f8642a12088341409030140401588c3e1c0d0643014894421f0f074301409040180a040180802002e471f0e06632180ac4e2110078301309040160a040140803010017240fc7235190c45426118803e190a848220d050240c05010056230f87034190c052251087c3c1d0c05024100602810060200800b91c7c38198c8602b13884401e0c04c24100582810050200c04005c0a408d1e7e8ec746f1a33b518128b25454da276d10f2871742fea138d079282c140eea02c4fee67ea13ede9f364f75a7a5d3cc59e29cee8a76bb3ae29d4ece88a73bb39989ca9ce43a70cd37f49bd7cddaa6e4b36b39b254d7626b2735219a6e4d1aa684b33b399b74cca665c9329f992d4c85663a1310d9829cc03a5f932f219757cb8d25af52cc096034ade655c72a3b94c9ca3ae50bd27d193a6c9b264caf25dc92b549352491f241d91e7c8e2a467922f79154c8992442d21d19094c822a400d1f5e8f6d478a63b271cfd8e3846f6a36771a8a8d22c672a32f918e68c35c5fe62f5717668b7ec5a2e2c7b15cb8abec542e297b14788a19c4fba27531364898fc4b6a252b125088bdc437220570f9e878d43a7e1c490da086adc345a19a30c8c85ffc2eea16eb0b308575c2a0a13fd0995848d422c6106d07d683b6c1c360d37065682fb416360a5b04bb823b40f5e064d0299810ac066a023f009b802b3fe4dfd46fdf27e97bf2adf83cfba37d8b3e875f30ef8d67c36bdfa5ef24f7177b573d9a5ec48f5df7acd3d579ea32f4d47a47bd129e732f30379293c715e216f06c77eb3bcdddd30edf976a8bb2edd84aeb98757cba945d340e901743a39fe5ceeae70c7348b9859cb90e50e722a38eb1c608e2927110386b9c278e0f7705938191c03edfd16fc637cf9bdf2de996f0f376f9ba98dcec6e3d37069b750db486d6b369d9b41ad9bf6ca6b63fdb11ad83f6be6b5e21ae74d6ec6b4f35941ac04d5b46ab335461a94cd45869f7b4e85a6a6d30e6964b4a11a47ed1d668a4b4381a136d0566808b3f319f0ecf15673fb37399a82ccfc66573311597eecbb265b6b2ca195c6ca9e652cb2851939ec98a6483322e190e6c82e63f031d958dd4c66f62f5b15c189c6c456620430f0d86eac3306175b0a9984c2c21c60ebb0649829ac1086061b01f97fe2bf525f62af8bd7b44bd5d5e87af32978f8bc375df92eeb576d0bb235d6f2ea417496ba065cdc2e5a9725cb8e05c4dae1597022b7c35bbaadcc16dd6b6a65b30ad8056b8ab5805a9dad3d96962b46c5a13acf89673ab3585989acb156500b20e58c52c46161a6b08e5824abfed5f6caf3257572b8cd5bdcada9568e2b2a95894abe155aa2ab89543ea94a543aa9ec94ddea62c52b4a93b948c2a3cb5176a883d4262a0804fe7a7c793cda9db34e8127145379a9b374d59a689932ea98c44c09a5d652d) else (0x100602810050200800b1187a37198c4602f110803c180a048200c050200c04010015230f87034190c052251087c3c1d0c05024100602810060200800b91c7c371a0c8602d12888401e0b85024100582410070301004005c8e3e1c0cc64301589c42200f06026120802c1408028100602002e471f0e06831180a84c220f8783014088401809040140802008017251208e44208fc7c3b1c8e06a34190c46079288e44208f876381b0d064302c8e3e1c0d06430110803c180a048200c050200c04010014238f87034190c044200f0602812080301408030100400508e3e1c0d06430110803c180a048200c050200c04010014238f87034190c044200f0602812080301408030100400508e3e1c0d06430110803c180a048200c050200c04010014230f46e33188c05e2210078301409040180a040180802002a461f0e06832180a44a210f8783a180a048200c050200c04010017238f86e34190c05a25110803c170a048200b048200e060200800b91c7c38198c8602b13884401e0c04c24100582810050200c04005c8c3d1b8cc623017888401e0c05024100602810060200800a9187e391a8c86229128843e1e0e8642a120883414090301404015c8c3e1c0d0643014894421f0f074301409040180a040180802002e461e8dc6631180bc44200f0602812080301408030100400548c3f1c8d4643114894421f0f0743215090441a0a048180a0200ae461f0e06832180a44a210f8783a180a048200c050200c04010017230f46e33188c05e2210078301409040180a040180802002a461f8e46a32188a44a210f8783a190a848220d050240c05010057230f87034190c052251087c3c1d0c05024100602810060200800b91c7c38198c8602b13884401e0c04c24100582810050200c04005c8c3d1b8cc623017888401e0c05024100602810060200800a9187e391a8c86229128843e1e0e8642a120883414090301404015c8c3e1c0d0643014894421f0f074301409040180a040180802002e471f0e06632180ac4e2110078301309040160a040140803010017238f86e34190c05a25110803c170a048200b048200e060200800b91c7c371a0c8602d12888401e0b85024100582410070301004005c8c3d1b8cc623017888401e0c05024100602810060200800a91c7c371a0c8602d12888401e0b85024100582410070301004005c903f1c8cc64311509842200f86426120882c140902810060200ae471f0e06632180ac4e2110078301309040160a040140803010017230f46e33188c05e2210078301409040180a040180802002a471f0dc6832180b44a22100782e140904016090401c0c04010017240fc7233190c45426108803e1909848220b050240a040180802b91c7c38198c8602b13884401e0c04c24100582810050200c04005c8e3e1c0d06230)) else (if j<6 then (0xd0301471a0793a14060180838c83c9d090280c021c601e4e8400e040100081887d3a110480c040120601e4e8401003010008180793a1004010020020702d548411e0c05020818078208f03810040020621f088210e05010048180782008438100400208e30528612e0c4582912084396390f8652e0d4582812884394380f0612e0c458291208439434110501087030107190802408438180438c03c100421c08010010310f8441204418080240c03c100401106020010301128428930622c0c850220cb1a87c2a9306a2c0c054220ca1a07828930622c0c850220ca19080240a0220c0438c03c100401106010010301027c2491052240c8501204b190782491052240c8501204a190813e12488200c8501204a190813e1248829120401204a190782490052200c8401200a190813c1248029100401200a240fc7235190c45426118803e190a848220d050240c05010056238f87034188c054261107c3c180a044200c048200a040100400b91c7c381a0c8602210078301409040180a0401808020028471f0e0683218088401e0c05024100602810060200800a11c7c381a0c8602210078301409040180a0401808020028c96330d80bd5d2dc6cb3192bcb2511c4822100786220ec701a0c038180a04124a208ec6c34120882c14070300c04358cbd5bacc64af110803c180a048200c050200c04010014238f87033190c05627108803c1809848200b050200a040180800b9207e39198c8622a13084401f0c84c24110582812050200c04015c94411c0d4682c1308c44180a8501809040180a044894411c0d86824110602c14060281006021e441d8e03418070301408248e3e1b8d064301689444200f05c28120802c1208038180802002e461f0e06832180a44a210f8783a180a048200c050200c04010017230fc7235190c452251087c3c1d0c85424110682812060280802b9187a37198c4602f110803c180a048200c050200c04010015238f87034190c044200f0602812080301408030100400508e3e1c0d062301509846200f8642a1208834140903014040158903f1c8d464311509846200f8642a12088341409030140401588c3f1c8d4643114894421f0f0743215090441a0a048180a0200ae481f8e46632188a84c211007c321309044160a048140803010057230fc7235190c452251087c3c1d0c85424110682812060280802b9207e39198c8622a13084401f0c84c24110582812050200c04015c8e3e1c0d062301509846200f8642a12088341409030140401588e3e1c0d06430120803416090381406011e471f0e0683118088401e0c05024100602810060200800a11c7c381a0c8602a130883e1e0c05024100602810060200800b11c7c381a0c8602e13088401e0c05024100602410060200800b11c7c381a0c8602c14088401e0c05024) else (0x2648188a84c211007c321309044160a048140803010053238c05627108803c1809848200b050200a040180800991c602a130883e1e0c05022100602410050200802004c7c300f060281208030140803010040038883b1c0b434180b8502410070301408387c30168782e140904016090401c0c04010010238e45a2713094421f0f074381a0c8381a0a04a2381689c4c251087c3c1d0d0601c0c05020f1d0cc4e210d84c1a0c058281006028100678e462260f864220d050241006028080270e0601e0c040180a040180802001839188983e190883414090301404013470300f060200c050200c0401000c1c0c03c18080301408038180802001a39188983e190883414090301404013470300f060200c050200c0401000c1c0c03c180803014080301004003064200d0481c0a048200c02286e2f0f060200c050200c0401000c1c8c44a1d0c8441a0a048180a02009a38180943a180803014080301004003470301387830100582810050200c04003870301307830100602410050200802003892351589c46221087c3c1d0e0582a0e068180a8924682b1388c44210f8783a160a03818060220351888c3e15088341206028100401346830110782810060200c0401000c1a8c4461f0a8441a09030140401306830110782810060200c0401000c1a0c0441e0a0401808030100400306a311187c2a11068240c050200c0401386830110782810060200c04018080068d060220f050200c040180802001836190904016090381406028100460cc5e220f050200c040180802001835188843a15088341206028080260d060210e850200c040180802001834180883c140803010050200802003490321509846200f8783a1a0b0481c0a0300901a8c846200a8481a0a030140803011a32188c0401e090401408030100400346430100782410050200c0401000c190c0401e090401408030100400306430100782410050200c0401000c190c460200f048200a04018080200800e188bc401e0904014080301004003064300f8742410050200c0401000c190c0401e090401207030100400306430100782410050200a0301000c238c844200f0743416090381406011a32188803c12088281206028080260c862200f848220a048180802009832188783a12088281206028080260c862200f848220a0481006020098300f0401004010007180782008020080038c03c100401004001c601e080200802000e3e1c2dc60af110803c40c04414060180830c04012050180430c03a100401004001c601e080200602000e300f0401004008007198793a1305814080320621e4e8441205010048180793a1004010040020621f4e8441205010048180793a1004010040020601e4e84010040100081f0e060ad54a9444a11027c3c9d30701e4e860180a040e350fa742a0)))) else (if j<11 then (if j<9 then (if j<8 then (0x70c83e1d0924414890321404812c64204f849220a448140602409631180803c1208028100602009020034621d088240a02008e321807c3c12080281006020090200346430100782410048200c04012040068c43e110480c04011c6430100782410050200a04012040068c45e200f048200a04018080240800d1887c3a110481404012064300f8742410050200c04012040068c860200f048200903818080240800d1887c22090280c0401206430100782410050200a03012040068c4601f0f044200904014080200800d190783a12480291006420090058bc3c100401004001c64310f048229005025100602a100401401e300e8401004010007180782007020080038c862200fa7824114802812880200802803c601e080200602000e300f0401004008007180bc3c100401004002064310f074241148028128803015080200a010180783a1004010040020601e080200e04010008190c4401f4f048229005025100401808028040601e080200803010008180782008020080200209248239187c381a0c8602d158a85227130944622108803e1e0eae49200e86a34198c8602b1388c44210d85428130683016060281006c1208e3f1f0e470351a0c862301509846200f8642a120883414090301404016c8e3e1c0d0643017888401e0c05024100602810060200800a91c7c381a0c8602210078301409040180a0401808020028471f0e0683218088401e0c05024100602810060200800a11c7c381a0c8602210078301409040180a0401808020028471f0e0683218088401e0c05024100602810060200800a1288e46221047c3b1c0d0643012088401e3c94411d8d86833190c048220b0501c0c030110238f870361a0c862301208034160903814060122461f0e06832180a44a210f8783a180a048200c050200c04010017238f87033190c05627108803c1809848200b050200a040180800b91c7c381a0c4602a130883e1e0c05022100602410050200802005c92331589c4622108803c1b0a850260d0602c0c050200d4240c45426118803e1e0c85424110682812060280802991c7c3818088401e0c050241006028100602008009120622a1308c401f0f0743215090441a0a048180a0200a8471f0e06022100783a180a048200c050200c04010013238f87030110803c180a048200c050200c04010012240c45426118803e190a848220d050240c05010052238f87030110803c180a048200c050200c04010012238f87030110803c180a048200c050200c040100122391076381689444200f068300e0602810792c6a2c1409046211007c38160a8381a0602a04a208ec682411084401e0b0501c0c03010f19090401f0f0682c12070280c02308c3d1b8bc44200f0602812080301408030100400488e301689444200f05c28120802c1208038180802) else (0x5789044160a0381806021e471f0e06831182bc48200d058240e050180481187c381a0c860af14894421f0f074301409040180a0401808020030471f0e06632182bc5627108803c1809848200b050200a040180800c11c7c381a0c460af15098441f0f0602811080301208028100401003047198ac4e21100793a1b0a850260d0602c0c050200d3238c454261107c3c9d0c8542411068281206028080299187c3818088401e4e86028120803014080301004004c8e301689444200f274301409040180a040180802002648188a84c211007d3c9d0c85424110682812060280802a11c602b13884401e4e86028120803014080301004004c8e3015098441f0f274301409040180a0401808020026471c0b44a22100793a1a0c038180a041c481a8a84c211007d3c9d0e0582a0e068180a811c682b13884401e4e858280e0601808711c642a130883e1e4e8682c12070280c023c8c3d1b8bc44200f274301409040180a040180802002646188a44a210f8783a190a848220d050240c05010053230c052251087c3c1d0c05024100602810060200800991c602d12888401e4e85c28120802c1208038180802002848188a84c211007d3c9d0c84c24110582812050200c0401548e301589c42200f274301309040160a040140803010014238c054261107c3c9d0c0502210060241005020080200507c30168782e14090411e0c050200c040100101f0e05aa90b850241047838180a041a3e180b43c170a048208f0582410070301004004472250e8652e0d4582812884396381287430970622c14890421cb1c0cc4e210c04c160a0421c0c050200ce1c0c44c1f0c04418090421c0c0501004e1b8c03c18080301408438180802001a39188943e190883414094421c0c0501004f1c0c04a1e0c040180a0421c0c0401000e1c8c44c1f0c844160a04a210e06028080278e060270f060200b050210e06020080070e060260f060200c048210e06020080070e0642610060240c048210e06011837178783010060281087030100400347231128743211068281288438180a02009e38180943a18080301408438180802001c381809c3c180802c140843814080301000f1c0c04c1e0c04018090421c0a04010040078d4421d0aa4c1a8b0301508832c68210e851260c458190a04419634188883e140883012050220c0401346630110782810060200c04418080068d462210f854220d048180a84418080270d060210f050200c04018088301000d1a0c0441e0a0401608030110602001a34180883c140803010050220c0400346832110802812060280a0441808c198bc441e0a0401808030110602001a35188843a1508834120602a110602009c34180843a140803010060220c0400346630108782610058200a04018080068d060220f050200c0401408830100400)) else (if j<10 then (0xb444200f0742c14070300c043c621f0e8441205010048188742209028080238c03c1d0802008020010300e8401004010007178782008020080038c03c100381004001c621f088240602008e300f04010030100071887c2209028080238c03c100401004001c5e1e080200802000e300f0400e040100071887c2209018080238c03c100400c04001c944723110823e1d8e068321809044200f1e47220ec702d138984a2210078341807030140844922b1388c44210f8783a160a0381806021e4b160a0482311084401f0e0582a0e068180a8128823b1a0904421100782c14070300c043c3e1d088240a02008e300f0742008020080040c03c100401004001c62300f8441205010048180742008020080038c03c100400c04001c601e080200802000e310f8441205010047180742008020080038c03c100400c04001c602f0f0401004010008230a44a210f8783a38cc42130581408031c62300f8441205010048239107c3818088401e2068220a0300c0418643118080240a030088180742008020080038c03c100400c04001c601e080200801000e3310878260b028100640c43e1e088240a020090300f04010040100071887c2209028080238c03c100401004001c601e080200802000e471f0e068321809044200f14380f060180a040c351187c2a0d0301471a0883c14060180838c8401e090280c021c601e0801c0802000e310f8441203010047180782008018080038c03c100401002001c601e080200802000e3816860200c050207180782007020080038c43e11048200a020090300f0401004010007238f87034190c034180703014083090391509846200f8703419070341409388e441c088401e0d0601c0c05020c1a088280c040180838c84012050200c021c601e080200801000e310f8441205020080240c03c100401004001c8e3e1c0d06430120882c14070300c043890351509846200f8702c15070340c05388e411d8d044200f058280e060180868c840120501808021c601e080200801000e471f0e0683218090401a0b0481c0a03008f238c844200f0682c12070280c0230703210060240c050200c02286832110802812060280c04011648190a84c231007c3c1a0b0481c0a03008f1a8c846200a8481a0a030140802308c3e1c0d06430578b4562a1489c4c251188842200f8783aa91c7c38198c860af1589c46221086c2a1409834180b0301408035c8e3e1c0d06230578a84c231007c3215090441a0a048180a0200ae461f0e06832182bc44200f0602812080301408030100400548e3e1b8d0643057888401e0c05024100602810060200800a91c7c38198c860af110803c180a048200c050200c04010015238f87034188c15e2210078301409040180a040180802002a461f2f470b71a0c860af12088401e348e3e1c0cc643) else (0x180a048200c050200c04010014238f87030110803c180a048200c050200c04010012238f87030110803c180a048200c050200c040100121c0c03c180803014080301004003070300f060200c050200c0401000c1a0c0441e0a0401808030100400306830110782810060200c0401000c1807c2209028080238c15e20090280c021c621e4e8441205010048190793a12050180438c43e110421c0a020090321004810870300871887c22090220c0401206420090280883010e30152a44ca5112843e1e4e943e1c0c15ead54a9444a11007c3c9d346026528612e0c458241087288e3057a9430970622c14090421cc1808942144983116050220ca182bc44a10a24c188b03014088330701e4e8612e0c4582410872870b70f27430970622c14090421cc1a0793a144983116050220ca1a2cc3c9d0a24c188b030140883307026528411e0c4582410872870b7528411e0c4582812084396310f2742209028080240c8621e4e848220a048180a020098310f8441087028080240c862200f8482208438180a020098310f8441204418080240c862200f848220a0481106020098300f0401004010007182bc3c1004010040020601e4e8401004010008180793a1004010040020601e080210e0401000818078200843810040020601e0802008830100081807820080220c04002066301084c16050200c81a0c044210a04c180b0301408033066210f04c16050200c81a0883c14098301606028100658c43e110481406020090300f0401004018080040c03c100400c04001c5e1e080200802000e310e8441205010047180742008020080038d0451e0a44010060281205002c6c351a09045200b052240a040180a04811e3411478291004014090280c00b1887c2209028080238c03c100401004001c5e1e080200802000e310e8441205010047180742008020080038e04d1e0c440180904012050180184a208ec6c34198c8602411058280e0601808812456271188842200f06c2a1409834180b0301408034c94411d8d04822108803c160a0381806021e1f088240a030100471807820080200c040020703712860200c0582812080396300f0401007020080040bc3c100401004001c621d088240a02008e300e8401004010007180782008018080038c03c100401004001c5e1e080200802000e310e8441205010047180742008020080038c03c100400c04001c883b1c0b434180b850241007030140838601e080200e04010008180782007020080038c03c100381004001c8c3014894421f0f0748238f87030168a44a22108803e1e0e9a4614894421f0f0743418070301408348e441c088401e0e868300e0602810691852251087c3c1d0e0582a0e068180a711852251087c3c1d0b0501c0c03010d240a84c231007c3c1d0e0582a0e068180a791c823b1a0))) else (if j<13 then (if j<12 then (0xc43e110480c04011c8e3e1c0d06431182bc48200d058240e0501804891c622a130883e1e4e8642a120883414090301404014c8ec619088401f0f2743416090381406011e38188983e18088301208438180a02009c385b8c840180903014090421c0c023468311107c2811060240a04418080268d16632110802812060280c050220c0470c03c100401004001c8e3e1c0d0623057888401e0c05024100602810060200800a91d8c3e5e8e16e34598c8623057888401e0c05024100602810060200800d11c602a130883e1e4e86028120803014080301004004c8ec61f0e060221007c3c9d0c05024100602810060200800a8e060260f060200c048210e06020080070e16e300f060200c0502410870301004003c6830110782810060200a04418080068d16630110782810060200c050220c04003c90471f8f872381a8d06431180a84c231007c3215090441a0a048180a0200b6471f0e06c34190c048200d058240e05018048120622a1308c401f0f0642a120883414090301404014c6424100783416090381406011639188983e19088341409040180a02009c3210068240e050200c02246a311187c2a11068240c05020080268d8642410058240e0501808022c601e080200802000e300f0401004010007180782008020080038c03c100401004001c8e3e1c0d06430185e1e080200802000e300e8401004010007180782007020080038c03c100400c04001c944823b187c381a0c4602e160a8502611888401f0f264a2411d8c44208f876381a0c86024110803c811076391c2dc6831180b850260e064300d0602812084c8e441d8e470b71a0c8601a0c038180a041e4a208ec6a34598c4602c1408c441c0a8501a0c0301408a128823b1b0d468b3190c048220b0501c0c0301111c0b85026528883e1e0e064300d060281208408e441d8e15aa71329444200f068300e06028108928682c1408c44a10f87838150a034180602811125324823b1a0904622508803c160a038180602224614894421f0f0743215090441a0a048180a0200a4441c0b84c1c0c8612e14088401a0c05024108111863b1c2b434190c25c281208038180a04203b5d0e068220c0501c0d0622c140803010f238f870361a0c862301208034160903814060122471f0e06831180a84d228f4622910864220801802448188a84c231007c3c190a848220d050240c05010053240a84c231007c3215090441a0a048180a0200a24b160a04823108803e1c0b0541c0d03014f240c848200f8783416090381406011a39188983e19088341409040180a02009c3919080341207028120803008b1a8c4461f0a8441a09030140802009a361a8c848200b0481c0a03014080234601e080200802008008238f87034190c044200f0602812080301408030100400508e3e1c0d06430110803c) else (0x8020080038c55e200f048200a0401808020018311807c2209028080240c86020090280c021c621f0f0441205010048190803c12050180438c43e11048200a020090321004814080300871887c2209028100401206420090280c04010e32188c0401f0f04822100502410060281004010024471f0e06831182bc5c2c150a04c23110803e1e448e3e5e8e16e34190c460af12088401e388e3e1c0d06230578b850260e064300d060281208488e3e1c0d06431182bc3418070301408388e3e1c0d06230578b05023110702a14068300c050226471f0e06832188c15e2411058280e0601808811c702a130883e1e4e87032180683014090420476311070221007c3c9d0d0601c0c05020f238d054261107c3c9d0e054280d060180a04408ec6208ec68ad110803e1e4e858280e060180889186229128843e1e0e8642a120883414090301404014c8c29128843e1e0e8e385b8d044180a03014090421c0c043462300f8441205010048180803f1e09046200a04c200c05820080300406431180803e12088281206028080268c03f1e08c40130802c1004018018310f8782209028080240c43e110481404011c6a230f854220d048180a02009632188803c12088281206028080260c43e11048200a02009032188803e12088281006028080260c43e11048140802009032188803e12088281206020080260c03c100401004010010300f0401004008007180782008020080038c03c100401004001c601e080200802000e300f0401004010007180782008020080038c03c100401004001c601e080200802000e300f0401004010007238f87034188c15e2a1308c401f0c85424110682812060280802b91c7c381a0c8623057890401a0b0481c0a030091238c454261107c3c9d0c85424110682812060280802991d8c32110803e1e4e8682c12070280c023c70311307c30110602410870301404013870b7190803012060281208438180468d062220f850220c04814088301004d1a2cc642210050240c050180a0441808e180782008020080038c03c100401004001c601e080200802000e300f0401004010007238f87034190c048200d058240e050180478bc3c100401004001c601d080200802000e300f0400e040100071807820080180800391c602a548994a225087c3c9d2c8ec61f0e060ad54a9444a11007c3c9d3870301329430970622c12084396471c2dc60a50c25c188b0502410873468301128428930622c0a04419634598c044a10a24c188b0301408833470260f0612e0c4582410872870b70f0612e0c4582812084396341107828930622c0a04419434598883c14498311606028110660c43a110481404011c702652860200c4582410872870b752860200c458281208439634112842893060200a0441943459889421449830100602811066)) else (if j<14 then (0x90c4602a1309044200f87a250a834093238e470b7190c460269006831120703014090441a0498fa602e16aa43c180b85024108441205003c883e9c0b5521e0d0602e1409042190a841e38980a04ea50f062200c05828110481400f1c4c04ca50f062200c05024110481400e238e05a25110803c1d0c03014083076389a09d4a220f062280e0602c14088341101c8e26426528803c1a0c4481c0c05024110681223218cc048204f878240a03008b190813e1e0d0481c0a04c200c02308838168963c1a0c25c200c05020c1d8e26827910612e1408038180b050220d04407037980984a1e0c05e200c05828120803c1205004870300f060200c0502008020016385b8963c1047831160a448210e61186029128843e1e0e86028120803014080301004004c8c29128843e1e0e8e33180843c130802c10050200c04003466210982c0a04018e311807c3c1108024100502008020034621f088240a02008e300f0401004010007180782008020080038c03c100401004001c8e3e1c0c044200f0602812080301408030100400486830110782810060200c0401000c180782008020080038c03c100401004001c601e080200802000e38180783010060281006020080060d0441e0a04018080301004002c6430100782410050200c0401000c180782008020080038e0601e0c040180a0401808020018300f0401004010007190c0401e09040140803010040030601e080200802000e32180803c12080281006020080060c43a110481404011c621f088240602008e2f0f0401004010007180742008020080038c03c100381004001c601e080200602000e300f0401004008007238f87034188c15e2210078301409040180a040180802002a48630fd7a395b8d56631182bc48200d058240e0501804a0c43a110481404011c621f088240602008e4614894421f0f074301409040180a040180802002433108782610058200a04018080060c4601f0f044200904014080200800d238f87034190c044200f0602812080301408030100400508e3e1c0d06430110803c180a048200c050200c04010014238f87034190c044200f060281208030140803010040050944723110823e1d8e068321809044200f1e4a208ec6c34198c8602411058280e0601808811c7c3818088401e0c05024100602810060200800911c7c3818088401e0c05024100602810060200800911c7c3818088401e0c05024100602810060200800911c883b1c0b44a221007834180703014083c94411d8d04822108803c160a0381806021e471909044200f8783416090381406011c441d8e05a1a0c05c281208038180a041c38180783010060281006020080060e064200d060240e06028120803008d1a0c0441e0a0401808030100400306c341909044200b050240e060280c05020090180782) else (0x883e9c0883c9d0d0602e1409042190a841e47190793a1a090381409840180460e03c18060281030e16e220f0612e0c4582912084398385b8883c1d0c25c188b0522410873470b712c7830100622c14890421cc1c0c03c9d0c040180a0401004003070250f060180a040e471c09444200f060180a04144823b187c381)))))
def genIndex9 (j : Nat) : Nat := if 12 ≤ j then 0 else (if j<6 then (if j<3 then (if j<1 then (0x9a0190ac2daa0c878335916dd0d9820e45167fd1a5983c294783c684757abc551134f8c26ed0258c4d733344c011153d341cfa38a300203cf63446b80a213288d5582805a60428838e9676d467fdd56f8df6c02898019007fe00b555ae9f673639c2407811738dae0f090a0027f00009ac891a0fc000f0003c000f0003c17b00f13426d05689067610c5a04a2b12e2028df000140981cb67026f50b67c3bca049f0354f0003c000f0000b24ec1b7e8299748f79e35f000306d9e0ca7c000b020700f9b0b461ee5f0003c00080905c6a0f000281fe7cda71a4144e9fc000f0003c000f0003c000f0003c0000105000216071c04011c050c16032b0701502000081b1205150b222e000700000324021545000f040005040010080301040e1a18050b080d27034f000708001705110b002700080003000010220e16100000020000000a0101090700020f001602171c14259f0003050a0b05020e03160b041401000009030d0505021a0f1d0502040106270402000001070209020505110b5915031b00020a04080012020300000f06020102010112092003030907021601020f03050900ac0a070000080f040101010110000404070101090018170d140a0002050542001300011402040200210c0a290605000107070403101307050b0701250e07010104000103070c00040006220109041012000200030000021c1602030602072c000008000e011e120013020000100006080001070000150002120003040d090103201d010b0008000000010501000502040a09030001180201050c0b00060105010304000007090d000005050a000402060308030408030804001c26080115021a04010002011c010100180302021203000102060000010104030c1b0111060c1902061a0908030a0300030301000302090403000505030302110d0025050004000410020703010000091c04151b0100000303002c0303000003210101001d0e010f000c02060800010604021c0f00000004000202110700000601060204050b08010b01000202141000011c19000507020002060418060108001300070300040005010701020c01000e060300000001000103020a1204050d0405100802000819010000000403040c040104020500070100030014150e1200010f01060505040002020400001201080101010007002102000f060003000e000500060602000200030401010a00000402000a000403040203000108001a1a000000070a070d1202000310032303080000000001150201100606020200000202000405080f0005000c030a10000101000301000207040a00000721030102040300040e0700030804080005010103000700050a0001070a00000001030502000102000c0904040c04011d060005020002020500030101020a000e0200020104050100040708) else (if j<2 then (0xfc3c000f0e4fc000f231fc000f0003c000206e8c63db3bb19a6ae0e2a08caf0002c4a9f0003c000f00009a9af000245a0f0001c3a1f0003dacdf000100adf00004cd8d138550bf716ec755df0003065430e9c5e69f0000160af7bd3c00093859d692f0000866300513c0001063b9d60f0003c00090baa869c94c9ccec530ecfc000f0003c00030563815da090fc000f0003c000810f7c000fcf5bc000a1974da657005e755aa36dfc000f000200d2f0003c000a1af7c000d182d062883ba3c000f0003c000c22a3c000f0003c000f00018389f00004033f0003c000f0001420c019c251e5a10cbc00053b57c000178e3c000f0002dee2f0003c00010c2e827cf0003c000f00e643e2f0003c000f0000c44d60a56404df0002861810f9e06060004a0261f0003e5cef000081e6f00027344f0003c000f0003c00001a33c000f000041a190a45006ef0003c000dcaff731af000332a0d1673c000f0003c0003caa341311c76fc000f00015e8e20f4bc000f0003064af0002567af0003c18700a53c000605200101f0003c0003475fc0001399dc5ca3d4d6b1488340d4308f56cb4db9769c405a5602f55d79f000180ccb1a4e0138969fbc000911d612ae600af9df8d47cf5182f00021591c096a03c8a12d488b6b2cf84ecfd081296cc21b6e449b0d571b3daf00038bb7f460e81a6f1203b006b10dfc000f0002c67840cdbc000d1737c000d578bc00090598f658956c7c000f0003c000f00039e0082cf3c000a5881c146f48ebc000f00034523a027692e1f000142d4dcf2b72fb7025543149494d84a1803fd557e83ae8c52b914f505c4f0c43c000c0c6c88cd9042745f2279abc000a0e5fc000f000303a2109abc000a040bc0006153fc000858b58dbce49dfc000f0003c00070f37c313d5245453222a2f04a4f12c63028b0a3f82e8b09a515f780f5e0069c04444aa9f000341a832a9395fa90c3e05682c7dbc000f000100ca60c33c00094aa88330ace5dd252d0fcdc5fc705d048d3716c7c0000156bdeed4004fc000f5627c000f0ea9831ac2a28c2502582f400840fd3c000f0003c0b652fca46d2910f20e5550a3a43eaf0003c000f0002013220d370e44f0003c0003d894c541259c245ac274f3c000000e0c05341aa842f67558c06a8f2a424aa10121471eb9c93c0319951ac40e462a4a900830a4d42fdc08a3424ff1786f5d77001fc000c15f3c00085a33c000113d3c000f0003c000f0003c0008163a15a6f00015d7696be7c000f0003c5bef0002463fa12dac116fc9798e21d1ba013f4d05b3c00070dbf267b2598a530d26ca9017ac04434b49f0003c000e49d7c8aa1171580d850ecb0602615ef039dc14d0caa0e4b1600fe306f3c00041b8a75cd8398c41a790fb9526a277c319fc25695c67be0a27c00027bbf0b0753183c0004015440) else (0x12b53736c303510328bb6732ca804f53196c579cd7d786ef3d5ba42b78023444307018c433ed3715524bf000046c98179dc210f0003c000a3303c000558421da4151669e01a183bc274f00021adff0003c000e1acd4a9df0001846ff0000002f6157ac004f336902d5f000284ac817894578eca17f2b6830028d9725650c2b6015bdd39b00cd07349f0003c410f000300bcf0003c00051bb180528ce0bc00010481131ef024dc425f0003c000b040f020ff0003c000f0003c00010d7fc000f00024e663124ad287f0003c0004cecbc00023607c000f04f3057f5118c459ef00014df7f00017279f00008ea1f2a724273f00034aab8079203044337ac6cef000296a1f0003c000a755ac35e83397c00030cb3c00095993c00023313c000f0003c0008cacfc0001516fc00040c8a46ccf0001010d0102c836723287c000b6b6c912fb0df7c0f2339970351f0002ddfc60dd903e0b199fb242c03bc4bfac580e4567f0003c000f00009250f00028673f0003c00014a7bc000524acce3cf0003c000f0003c512f0003c000f000286ca9121fc000f0001020304bbed360c054bc000ecef395c8c0d9bc00075a6bc00070053c000f0003c000f0003c000f00034e58f0003c0000162405fdf0000409bf0003c000f00038128f000394f9f000180a4f0003c000f0003c000f0003c347879fbcdcaf000388c2900b39b183193d4511f00028ec8f00000e9a50569960df00018225f0003c00070763c000f00015e09347afc0007395fc000334a70476769998a9ff0003c000b025d434a457ffc0009461604e4f09f8e08ff1918c4eef0d8fc000f000204eac3bc17558a149c1a3af0002427df0003531250fa545e8f0003c000422920441ec960cc61b186bc00000a0c44dff0003c000f00004e26716e7c000475efc000c074c85a11ccc00a9e33851892af00019d7ef0003d642f0003c000e7733c000f000282de90d8bc000f000291e7700dbc000f0002805bf0001b2e6907f780ecf0003c000f00011dd56ca3b5e9ef0003c000f00028282f0001126b01593c00086791041ff00004062f00021615c59bbc0005050e752ed45ef8a8f40b755e99e181f015b0cb77c000a3a53c000f00004160c44c6de95f0003c000f000252ba94d7fc4c96c76888bf00deac1a3117bbc000907181592a00c3c000b09b3c00025675de5df0003c000f00000cdda158e1a52f000244fc22d5bc000f00020a8ef0000c1fcd0cef441b50ce18655606763492b17b7c3f29476ed808306228156f000042907d8114464f066fc000f000143e6f00018644517d90bbaf0003c0005679fc000a59f14e92f000283adf0003159a509ac8cf4f000101e2f0002b21c1079d165410b9fc02db0593c000d102bc000f000119b243a8bc000e12bd329d5cd3ec0ebf2c8fc000f0000de66f0003c00030))) else (if j<4 then (0x474f004c058a000b9008cf1ae4c188e01f8518c7c0006c02bc000f000040c8b69a603b9d10ba011b46b30b1e9f0003c000011e485a4c01418018d01afc000d22f9001cf0003c000f0003c00033a9fc000f000084b3b160502f9d0cf7c00023041c31d2c7843421e1babc000f000281c2f10e7c0002761e88c83757c7000f0001d600c13e3c000f0003c000f0002c5dbf0003c000f36dbc00050497c000f0003c000f0002d66ad4bc9321813802b4e4c0e1a42ce50e13c000e0cbb71fa41563c000708b148c5f000372a910c38165ef0003c8c315094468e9c6e144cf539ae4345e190399b0702a7d314f000383d811339132c102fe034f653de8cdce0d93444f022bd86d54142bc00085bb7c000f0003c000bc5b3c000f0003c000c6a1fc000f0000c653f0000c16ef0003c000f0003c00052031b557f0003c000ccf3fc000b057ec051f0001c371f0003c000f0000c66674593c000f0003d6daf0003c00050bd7c000f1b7b86b4530ec01adfcc0c42b96108342e0b4cb7c000a1a7640dfcce670eebe55dbc00011430c0ee4381bc000937c5cecba2273c000a75e35af8f0000ccc3e69f7c000f0001461bf0000da509143c86d1d199415ee5d5c096c820bbac2b8f0001c4edf0003c000fce03c000f0003c0007cbf203562184b8ed8f00031eeef0003019850d87c0009422dc2df811c691e6f0002d5a1b5797c000f0003c00014dfbc0009185b01a0f0003c000f0002d5f054c3e5373ed567c000f00008411f0003c000f000302ed9cce08415f0001def70125bdde6b19634598f0003c360c0d131428f0000356a24be44cc1f0003c0005561b4394b58f248d1e67fd82a8614b405dd418940058e0ddd83faf22e3c2afac767025f7119f44d9f0003c000c7a22813ff000112b9704b9c388e36efc000f0003c46211452d2c8f0003c000901988bcef00018b4a5195c43bbf0003c000f000083c3f00014548110b048b4f0003c000f0003c000f0003c000f0001c06091b8dd3741028e42aef58261599a3559820ef000342ab7099bc0007070680daf0003c000a77a0418c00f2c4006f0722c626f3b0e86f4548d45512112a1865bf0003c000c135b52d4774efc000f0003c000f0003dee1f00008531f4b2fc000f00030e41312abc000e080bc000e39a7c000f000002fb00c63c4896381e4173f00014aa6759030be6e174ef350f00034472e58789598f0002431c418ae0d85f00029a1e00c7fc000a0757c000c032c0080c4ca0057af5b71535be00a880f13303544f590b4e861557b63c00047a0bc000653a3d01291085c1e98db7fc000d73a3c000f00028317ff7c60dd721337c000f0003c000408bbc000f0003d681f0003c000f0002d2d6f0003c000f0002f5e3f0003c000f0000c2d29156405f37091bc000e0470c30da0b5b45f093a8184f3910258) else (if j<5 then (0xc000f0003c000e13548488b1299b1b691a68410e159f8b15d7476a4215f0000ce98e589bc000a3a00813af0003c0000c937c0004093483b8f19158414b0fc6ceb8e185c65e4305f99e5b318cedad300e92835b738bcd1b0d0e405dc850dd173684cc1e1157f000086792598056b471b0bcd96f00001ddf00557c000f0003c00033693c000f0003c000c2c87c000b523bc000f0002c6d4e6bc8059df1be031bd70a919e93398af85df638aaccb66d39dc0e1365b3c000f00004153e12ea46f5f0000c4e5d55ef43fc60fb3c024f0003c000f0003c000d33e18bb2f0003023ef0003c000879afc00040d6bc00090fe28025d16d7c000a0d2dc6e023a3fc000f000382a7908ae06d0f0003c000e5a67c000d034596a713a8cf514f0003854d06807c000f084bc000a0a05ae31c0a9ac600a2a96ae79615b8c083f00004205f0002716e773dcc694656a99066f371c15b3f0001c1abf19afc000566dbc000f0003c000f0003c000f0003c0003585c45c9007291695016d3c000f00003509f0003c000f0003c000f0001823d2052c328c418f1c4e05cd93c000a072d028040d274e1a959d8c5d7f0002c57e90847c000f0003c000f675dc45910381342fa160bc000f0003c000114430eb0f0003c000f00008482f0003c000b06da86ebf0003c000e1a4a84bb40d56420172a9fd5a9c0f87c0004516af656cc7540452314a88eb736c5c5e05f00004222f0003c000e0de3c000f00025ed74152dc39865acd457df0001817df00020dfbf000255a8808e28029f000086e6b02fb9e39f0000927f31233c000d01ab8183f0003c000b4a6b012f3080306d8568e6c221c0bffc4494153bc000d1bc0c505e16bbc000843584113f00029e9461847c00095798f375f0003c000f0003c000f0003c000a59a44122f0003c000f0002dd7df000216f3f000191bbf0003b23791827c0002171f1dfb208dfc000e06030142f00030147008cb71dfe062c441e178f31265f33a7145d306e30151d01e9353f56ae495c3117e5c45bf77621e8724bb205ad806c7cb4b97b3ec5d1cb738c6ae2019392144ce75c297e16c2c34cf000145d5b4bbb43962c7a94e9ef0003c000f0001145c11323c00000f3a4586b1a2e4e3ef0003427a00daccdbd40d954ef1f0003c000116549dc3f00033009f00039168f0003c000038175a51f0001c2f28155bc0000601ec5974139b72a210a5b92c7878ac442ab0d5fc000f0003c000457a1c593f000381f98c8ba45f7d22d741e040e7e8594d0566812606b2d8234a06ab4585d0251c279b1afbc00000f6983a3604668260dc5da8e04d07a20669b1705dad15391540c2f000f4ec2716f442f170916c65ab1218ede4f0003c000049c59a1af0003c000f000304d8a0be84168f4daa0681f00021e65f0000065ff0003c000757e292d3fc6e7323fd) else (0xb1841b1ddd1a5d4e53f0003c000e58d3c000c088d56eef000140c7808bec0a12174b4dedc59124171b07b7c000f0003c000514fc5ae3f0001c4f6f00014320f0003448ff0003c00012a36d1b2d0f3fc00930fa38403f00009dd9f00021dd644dc8407d30b6fc000f0003c000ad99bc0007053141f5f0002b51af00015686748f859e2f0003c000f000142b1f0003c0001176805cce10ebc00001a8c462da22cbcbd86777bc1f4dcc5a04b4f0000c5ab509e231e37228e407751ae20419f3888c47eb2a30165b5053686b1bcaf9c6d6d022203b4f0002f319e10bc96de16a1b0c5fd06104d9d5d417c27751af2c2eca577c8583f3b37c2b0d11dfc00014db8410bc03b7c0005d4dc968df00014484c0108062af0000de0fa1a7d0638102cd84f9f00010044f000344d2b1a9b5de5f0003c000f0002400a1d6311eaa50bafc00091ad7c000f000105a935af948a6d150bc000118bfc000f0003c0006d143c000f0003c0009ce07c000f0002c3a5f123bc00064d8c8021f000071c7f0001c002f0003c000f00014cea61abfc000f00029ece1d95fc00061077c0005010d46a5f0003c000b12ba1a4f216cfc000899e50cd4f0003c0009523504b9f0003c000f0003d66de5a3f5682f0003c000f00004c47237d3053ef0003c0003033708cea5ab201b7f0003d26107237c000f0003c00080ccbc682839b4d2b53022ac03fcc5a8011f5078fc000f0003c000f0003c000548f3804bf0001cead341d700e810d1ac8a9f0003c0001139fd1e40cdf3c000f0003c000117b3c000f0000e6712043ec0b2f0003c0001597c0c424c5c4c23cf0003c000f0000067dc423af5a3f1bebc000f0003c000f000342bbe01c3c000f0003c000f0003c00014b7fc000357f701ee44ccfc000f0003c000f000083099565fc000f0001017510979130af0003c000d08efc000367fb0a83d04d096b1f00014034a19f1012db1a23c0000532bc000f00024194f000241fbf0003c0009046bc00063713c000815c1c2baf0002539f64a2c83801574fc000f0003c000f0003c000c319bc49ce053cd596315aad968d130a9e2d10fecc1fac4599831eb142601dce2db406c362a0b86507104d0305a098e8054f0dd456e580a94c6cd0141cc649f6d9e05e9610ecdaf4f0003c000d1906811df000273d5c1bcd8619f00020032e1497c000c6bbbc69e002a3c00033b2655d8f000115fca34f6c68f6152bda1df0003c000f000006a220a85b50aa0f9502596d39512db45bebc62291594c2c5c331600d6f1883c00010303c0004129fc000f0002753ced89345fa31bc404ff318fbc000f0003c000103cfc0000d7c4c8c9f00034130839efc000f00028bb5f00014022f0000449ea093acd94f6b1fc216a0327919dd0b13c000f0003c000f000302a04132bc000f00008105f0003c00003abf)))) else (if j<9 then (if j<7 then (0xbc00000a13c000c3854c001a006d03f9c064bc0008117351ba00c0b11f290f2b45a7f00001ad200e3fc000a0bccc25780890f48ec0ede43dbd33597172f0003c00000ace000ef000100cfc363a1e0ef000281aea38b85698f15dfc0008060a1d81f0003c000400a3c0004117a8061115739239f0003c000f0003c000f115d0bb3f0001451df0003c1635138ec056f0001821a71a570ce351377c00035a511e636cacb820bf0000817f0173f3241f00008494f0000536ff14dd0276f0001157de2a8c4114f0003c000f000095d6233dfc000415b3c00090eeb15d921affc000b5a7cdaf1a0ac955fb4ccbc0235dd45a4576e1419cb42f0003c000f0001deea868fbc0000086441b281460568782a880082f000204c131130858d515488392c524c15def0002045d80cc5c5473724fc000f0003c00056803014ee09d70ad0c195b86714659240dcbd0f6ceb991b1a4536914380191c06728cebf000203aff0002819aa5b1d1a7ff0003c000e2a6504a5f00014db0f0001cbf7609203306f00019251f000344cbf0001c307f000384d30169bc0009401ec4c740219c3d907a6e82e250871824c017c4c64cf0003c00010cce12af95b98808b30ce604f1f000080e2f0003c000f0001da223cd17c000f0003c000f0003c55b82a605661f000012d191ba78ee5322ec41c79052bc0007c5d19e0420240b50be0b61ce4cd03391dddc2283c00064dc7c00040b86d1def0001444acc95fc21bf0000024be39b3c000336ccc59165ab692e2912fc8ba4208b7c00031b768613449a5c5dec00d6c664d4b111ab5f0001c61cf0003ce38ac7165254405e7c0006161044b7f000132e5f00019a3cf0000c65e80b5ec52e219b7c000f00039278f000181d1f0003c000a146fc000d0725726e23b1c01bef000044d1a007fc00020db2858761093c000c557d408ca071471e7117fa51d4e108e51dd3118203ac900ee468df000284e2716ca9ab810c93c000f000205b69081bc00030643c000f0001441af0003c000818dbc000f0003c0006003fc0007c8e8835d40d4dda8b401ec0252515aec22a22402f1b4f0003c00031487c000f000008fff0003c000f0003c000f0003029d11467c00051103c000f06f7c000f00028124713a1447375592c037f00038e23137cd48cbb5784c490f0003c000f0003c000f000183def0003c0008c86cb29cf0003c000a12f7035cb7a5d8cdba5613c000b03d71618f00000483a0947c50b901a0c0d71150d5acaf000244c460a728407f000243ccf0003c000b13bfc000f00030b1ef0003c000f0001d27d94c73c00064be2113a57a5a4699e49dbc000f00024443337bac540279784555f0000d578b6867c000f0003f256f0003c000e5253c000f0003c000f0003c000f0003c000f0003c00090b71447b01b07c000a0cadd098f0003c000) else (if j<8 then (0xf00028cd5f0001c25590e798e31805e148c450105524cf0003c0005468fc000203dfe65ee10afc6e10126116e360d60b217c3a7c8c6960a1f72a1a5b77c00019859cebc80e54dec2644f1da64d2a1df012f0001c45ff000286b2d3a9bc000f00000446d5a780e2b2576fc00012a57c00031277c000f0003c0006366bc000f0003c000f0003c000f0003c00075b57c000e2ee3c000f0003c00090227c000f0003c000c187a815c00a1b00d4f0003c000f00030652598c5cea5f0003c000f0001ca86d0d4a0608f0003131190bf3c000f00034560111aa42cb83a5f1569851e3c000f0000434eb2a510065f0003c00030068dee7a3aafc000f0003c000f0003c000f000246b720883c000c425fc000f0003c3b6f0003c000f0003c000f0001400ba0103c000f0003c000f0000529f107b3c000f000282c7c087fc000715258e9b1082a4508f0001c55f10af7c00011a44c2caf00005d941107184e9b191e444ef0002ddecf0003c000f0001f3cdf0001cbc8177e7c4c0d10a7c0003797fc00013bee0244f0002c2bcd22b6d3613c7dfc000e300a135e91837c382417d216e1f0b3435f4e147102c64136a42f7437c0de5c04bc305227ce4fc00051ae7c0005167ecd7fc178e0079b0837c000f0003c000f000188a7f000206756063c0eee4030441df852058073f0003c0001369bc000f0003c00096af7089f97783c000f0003c00061157c000f0003c000f0003f6e2f0003c000f00020149f000242ccf0003c000013fbc000f0003c000f0002b2509574bc000f0003c000f0003c000f00008072001fbc000f0003c000016ab0698f000003ab7c797c000f00030370e5777c000f0003cdd6f0003c000f0000d47bf000003c9f69e0c36eb6b8bc000f0003c400f0000030af000340b4f0003c4def0001c42241633c000a6953d47e819b3815ef0002158076ddbc000f000242a3f0003c000f000244abf0003c000f11a3c000f0003c0f090cffc000d1a840e29f0003d69390b094301f0003c000f0003c000f00003e2421ab6029bf077b428b8116905d4449b281da356afc000f0003c000c1b1c01c08231a1af3700fbc00055a38c350f00034401f00010e5430a8bc00016bb7c00094aee0db25ca2611ae159a3c000f151bc0001172d1b66a128dde9d16598c167f0003c00045a47c000812fa962720a698ca0e04dec3efb39a9c28a0385e51d20674919e0d1805c0db5572bc51ae168c40852cb6bc0003521231cfa36eb8bdd87593c000d14c11e601d418ce4b0339848ae72aa3c00060a16453c2190e45453021d9379f00006e5ea59f58c641115a8e3020dffc000858cec199f0003c00046b1bc000909618e42f00001d7ff00018071500558236f000306f9f2fb883a0f0000c53b13be002f4a67e61ddbf0002862e1ca67c000f0001c68780c9b3284f69d) else (0xac005cf00014207a1bdc59e5c03a7c000f0003c000f0003b6f8f038fc00043bbfd5edf000399d3f00010c9f15a8186d385b6dc1f3f0001c5bfc16e3c000f0001c454c3b8fc000d17e3c00040be1926640b93c000b1763c000f000281b9f0002c569902dcc497f0003c000f0003c000f04219a58e0f580614f0003c000f0003c000a79fe83c5f0003841657893c000f0003c00031586c46ef000041f2f0003c000f0003c000e0b8c003df0003c000802c581b0614d500aad68f70cd060ea5a61bf0000d2b8f00014047918d7c000f05b443c7d37d7c000605a7c0004095183d08012bc000952c3c000f00029d11f00008cce3175b413b42ed283ed35447c000f000003439318fc000f000043ebf000380c3415128bc420f4e812ce155d0cb4f0003c000f0003c000f0003c0008067b0e1df1b9e0bd9f000388d230043c000f00012e2bc179bc000f0003c000817ab8253416ea5e789334bc000f000286dc0356fc000f0003c0001039bc00060827c000f000245c2f1403c00045a5c0e2dc089fc000f00028daff0003c000f000240de609c3c000f000280fd10400865cf0000cbfd567588dc6f00039577618cb92caf00031a213c7789a9f7ca3c72ff0775140ddf00005af0e0367c0008760bc0004cc08039bf000155ec413b31a2020b99007f83adbc000f0002c1af7075bc000f000072de44d6bc000d1667c000d5973c000e5a5bc000317bf994810016c32502350c40554c43c000f0001d5c531aed9de75228a5ab4313cb02e5b04d6cddcf0001c162e0df3c0003098bc000f0003c0001035492faf0003c000b68efc000d7786c520f0003c000c0553c000f0003c000f0003c000a4b57c000f000188c1512cbc000a0cddc3bf3076cd5e06d9563605f0003c000f0003c000f3893c000f0003c000f0003c000b4b27c000819de9deff0003c000c0b26037b30c1bc000c109b1ee08304b06a7a0e6bc00010604d6b6a077704063017fc000f0003c00000993c00087a03c000e58e25e408130fc25c52286c129a422a4e8a81877c4501193a0026f0002489ef0003c000f0003c0007d477c000548d89e0cf00039248022f582c8f000304485062a04c623b0645c8f00031a8afc7a3c000b0ec181e5a4a1bc000f30c7160ff0000832a877f95a6ca158bc000f0002908ff0003c000f0003c000f0003c000f0003c000f0003c000e09ffc000f0003c00012d33c000f00034342c2f4fc00022d37c000f00034b9f6d25100aea6aefc000f0003c000a18a688cc806d501c4f00030ed9c3bdfc0001493d8404f0003c0000fbe3425690ab3c000f00004d69f0003c0009d237c00080fd8463b8723bc000f0003c000f0000c1d9f0003c000f0003c6cf71245c8bcc0c030359119fbc000b7a135614f0003c000f0000c4b0f0aa67515f0003c451e1373c000619ebc00))) else (if j<10 then (0x65c1987c00012a5d0eac52e8c5a729122af315f0003c000c1b6b76cf2cd2b40e5501218123b10b7c000718b34572f00016672f00003517e22c2c64df07c175acf00011675f000341cde15d1011741967c000701d2c38160efa42fe40af9c5712027f403c0023e036d70f773bd8306b2ca96602bed5b08106203d461049812a6782985e4610fdc150f0000c327501bd04a00317b16caf00034e72a56808438e32d7c000b13ebc00003a73c000122c7c44561b90cb919ef37c000f0001358e51333557cbc988c161211b5843ef1410455dd3a5bc000914a671d293bc801d0f00030539102ea0049f000145fb34bfac6ab81457c0002d541051300634137fdc76360bf439028e71717650580200784528f0000432f8776b04ad2019e85d07164aca81a3ac601a9f00018b3af0003c000f0000461f818e9c4c5f00024428f00007331f498105548677b01cc707860433ecca54186d484c52eb50cf1b525f0003c000507afc000f00000809b15b745aff000292edf0003c000017fdded590879c53af00000637f0003c000ecdefc000f00010e5bf000396c0e154c169d20e154a805073a80a5211e1558ab0e0dd6d9f0003c000a16580516817974000539b9c1b451ae8822930d23c000f0003c000f0003c000d39a18da562340d678f00020cd9a01d79abcf0003c00030877dd777029a557f705dfc000d4b1a8c620119b41c3d306bc0002561fc000006598436618c3c000700eb2de191623c000f0003417cf00038d99f0003c000014340685e0b0e9613d11c100b85112c86b6805cbda53102814cb9822b3057540df9c115f7abe8217b4a6f848df0175016b234cc805906b8599fd405c3c27215605325dd4e87b389204190ce82059652d215839c54cf145cd09b60b07c000d2daa80e7d32dc8a89f0000dafa94ec3c00011267c5c351773c000a1a4200310086383b52120743bda77dec674d598d1a77f34c2db980393419eb41b5c15e7c0ffc459040c4846fb95a704e1c015ce42716069043fe61aa441bbbc7b3c000c6b27851ee0a7d8ce2b72520e62477e8c621f0002c4f7cd24f8ef930f7f4624c2a23809ec4bc7ccb8012548a91b319d15efa149b4db1e1a2a801d20fd7c00050f5542c0f0003052c7d4ee1e0bf0002c58f65b8119e6213c3c0002339fc00063aa1460a4328b8311a14e19a4250b41137d9031832b7f0002439c80a7bc000e4c4f5d63f0003c000417008e61f00034387f0003c6eef0003447d70ce8c0bbf000303c1819abc00023b69851fe171b04fd278a05619f0003c0004192fc000305bfc0007068bc000601f35323f0003c0007034d4045f000204476c9e84461f0003b451f0002569bd12f2434175be41272d0997c000f67e3c000517af06a400f011a750198016306396634e9f00030502f0003c000f0003c000f0002c6807db) else (if j<11 then (0x353c000f0003c000f0003c000b1b2fc00082a4dc89df0001c427f00000107f0000728dd11f2c2e9f0003c000f0002c435f00000e4857a06d639122e85582e0da3c00061ac34157f00020139f0003820832faf88a560d03c0006cd9703b124ad0427b8c0cada57501dbc00082f37c000b06ff859bf000342cff0002de10448ed40ab814cdc4d020f1bc0009d083c000213ed4402f0001ca85766bb4e4640eb880f4411d0405e1189fc000f0003c000f000080a7a1bda8550c1628c121c33938046a301fc00061163c00050bc3c000405abc000f0f90732bf0003c000f0003c000f0003c000f0003c0003562fc000c1947813e40e2fc000f000283d1f0003c000f0003488ff0003c000e75f05680f0003c000f0003c0001136fc000504638d6d12a109332f0002d60c3183f037360ab7c000f0003c000d1b01528af0bbfc000157f94ebbf000281404065d562ba089bde64905da46acace2ac08e04759c6c843afe48b3e1816d264f0003c00031bcac6899180fc40ed09a001effc8e3c000f0003c00053aa89e03f000145e0108c3c000f00010084d044a19da31830449376a7bc0008f95495daf0001c5a2f0003c000f0003c0005d503c000f00024ee264c99c189f0000006c818119aeff00005a1f8d55706ed5cea7c48bf0003c000b091fc6e5d3a76b377f0003c000a085155b7607df025b24c94c24040ca3c0003c0c740c5204f7c000f0003c23aecf2d4a9b710c773053c9b68e747103c46347099fc000c1b13c0007105f1deab7717c000c478800fbeca8d850145be3c2aa9db63c000f0003c66ee11eb1e11f000052e0e23f90213e0ff7c49ad0dca43a8719a1c1414d3afd677d08fe4239919ca9dfff0e328453911b084445c8e40195e0059c1a530033c000e1a1bca9aa978605f5f000001f6f0003c04e45977c000f0003d5b6c6a6fccd3758d499dda1037c000d3b7e759cc0273724040433c000f0003c000f0003c00015b5f847ff0003402eb0479c524cd7cbc000f00018929f0003c000707abc0001cc23c000b31a29321f0003c000f0003c000f0001c24af1669036af0000110b81023c000f0003c000f0003c000f0003c000d2fffc000f0003c00010a4b0323b22ac4e6f403abc000f000303e3a69afc00080343c000f0003c000f0003c000f0003c000a024502b5f0003c000dc773c000d0037c0002198bcbe0f0002566fb3abb438ddc95614a7f0003daba1092583f74c70cdb04f0003c69b44b71814570248cbb9e127fc000003db0eb2f000155afe0f73c000ec7efc00070413c000a57e640c40008fc000f0003c000f000100b0c0e984136f0001818501b17c0000573299d484cdb82b4c592fc231507c7c00020e67c000f0003c000311944057e394b44693d4dbc000f000282bf113ac1e83f03e1052fd067cd6ce202660648004ce36) else (0xf0003c000f0003d334f0002831510a33f298139298566e79ebc000f0001c25da5013c000e01b7c000f000016ea26f344434c233fc000003f3c0007075cc298f0000d579f0003c000f0003c000d03e980ac018e7c000b11094d8c92f90c5a840da7c0006302ac8b9f00018503b2303c000f000041d4f00015adc749f84cc2822df81d2f0001c5bcf0003419385aa3c000f0003c0000162d5362f0002c32d606cfc000b19bfc000d0de7c000f0003c00021)))))
def genData10 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x494847462d2b2a29272625232221201f1e1d4925211d18b4aca8a49c98948c8884807c7875249403a3534332b272322211b1514130d0c0b060504035920fce4d4c8c4a8988c807c64544844342824181408056473e3834323022201e181412100c0a08060402005120fce4d4c8c4a8988c807c64544844342824181408056473e3834323022201e181412100c0a0806040200511cf8e0d0c8c088807860504840302820181008014483f393532312a2623201f191512110d0a0906050201591cf8e0d0c8c088807860504840302820181008014473e3834323022201e181412100c0a080604020051291d1104f8ece0d8d0c8c0b4b482e2c2a28262423201f2d291c908880786443b381a180e0c0a08252d08f0d8d4b0a0908c7058543834181504a413b3634242216140e0c060434d8c8908068584838281808b463d373331302f22201e181412100c0a08060402005518fce4d4c8c4a494847c787464544844342824181408057463e383432302925211f1e1d181412100c0a08060402005d1cf8dcd0c8c0b4948880785c5048402c24201c181008017483f393332312a2621201f191312110b0a0905040302015d1cf8e0ccc8c0ac9c848078604c48402c282014100c08017473e383431302a26221f1e181411100c090805040201005c0039b375b4831aaf12c3a9a270a432199f01d89c11b39a017e96314b9200f08c10918620328030018003ff51ffd43ff20ffc43fe60ff947fe50ff8c3fe21ff883fe10ff583fd51ff543fd30ff487fd20ff443fc60ff147fc50ff0c3fc21ff083fc10fdc43f510)
def genIndex10 (j : Nat) : Nat := if 5 ≤ j then 0 else (if j<2 then (if j<1 then (0x1c78003c001e000f0004803714c9e000a05ef80034a13e000206b7800273d90284e4d0b0387051ef837d49df83554500a634f0007800150e9258c407f406dc0559e000b35578001454b4a1492a1f81d54239e0006255587e293cf01def0007800042c5816cb066f8000409be000f000483af84dbe000f00078003c00121df20dc8b1ffc001e00048c4f8002426fe000d028f8003c001e000d109f8003c001e000e07130207c0006165c041bb50d0b7101ef20bf185a250e56261612ce0391c5514a11e01978003c000e07a8033a092e90e12a158128285eacb4000c3d0a7429e54547ee0c440878000d86a616e50f47a6f60473a8b8805628557c001824d60d20b6e0831a2068a0c178003c0010e982156e278a435661b84631912ebc001c1dad01f709cd44e921067d2278003051241f3031a98447c001e000f00051a5bc001e000442de02020a835918a03ba0553c00001aa76c4f26fbc0018112406a78003c001e000f000686e873b8a8e4f000303771947223cf00002a8281a3e000f000586879c2fe000f0007800102e86234d058f8003c0013835e08878001853744a16698308d804be6143a12a90907c0012ea83036f8002ca11e000f0007800358c9e195f0001e97fc001e000f00078874833a01e9065c7893373b300e80007408bfdc9079eb1225f04ed94141a070042b0427c001a29680fa6942bc001e000c209f800344d3d10f7127780030038ea12350cd2627c001e000f0000280e43b72009f0001e114427de865f0007800081ebe000f000780011c1be000d12b78000b441e000a14ef80039a89e07bf0007800154160a8680b07837bc001669cd1252808cc0e2b9b9f00078003c001e000b6f621402812e4a1a9230fa353d409e03c829eb284f0a7e823df00078000c4f4c163f031b675883c3e000f4ab4683fc0002237f00078003c001950ff00078000005be000e11af800233686027f68cbba77c0002001f00078003c001e000370c78002843de00010f1eaa6bc001e000620b208a2028f8127f000480744347e000f00078003c001e000f0003199e9539e0009155f8000833de000801b70a2a83630169b2f14298f02bfe000c54cf8000d001a442654970462441c408128315404620a1400070482a80033c83c300e1c43c204b08834638f2810407480813c405000210b0002520cb20604604c5823800820c11c40001010811410c030000708404c0ca0492411070430c11410800002870801810821822d34c130a2486044c20020800671c24c608301310001f10300000c0440560064011931091c30253050540c710000f0412c03c30952c645500704a08f78e0831070000000420060411016d40030040420002010460170802012470012460001400525810032401c13873c30060440802c95060051016820480410c52092c0482) else (0x41b84961122028850c70107f000326529bc86288409ff8003c00021403cefd07e998e1c052f0002a40fc000c0d234dc787214c2be000f0007800082c9e000f00070a08c4d982081457d86fc844b8e4c20d778003c001e000d0d01a658f4e8c1f612f6f8003c0004200f000780030475e000f0007800098c5a11ac6de504d4c549a1f1d075204c7013fe000f000400d7c0014232f0001682183ffe0002533c098bc001e000f00078003c000ee7cf0001029ec947e1c9f000237a3c001e0f672e549a08930de000a116500e2c15fe000f0007800140b9e000f000314308a07e000fd51f8003c0002ea0f0004871a844202141148c053f0d0de000750678003c001a0498012e085bc001e000f0004aaa1c134f9ba612d55ab7933fc0e0907938a4340528022f000296fe4481e000c09698a1fc00159c1f0001e49f401e028146db78001048a80c2f000596be82a1e000f0007800240cbe000650687ab31504c1c0902c006385ad681e08751f80014382a13d400a1974588bbe000dc98e86a5c03f60c9650ba03b5d48342093005a88ccc339e000f000466124419e286e05a369f7c000c472f0007819b40dfe000f08cc26a7c001e000f0004e547c001629cf00078003c000801be0fbfb65d81e7e000f00078003c001a8b0f000685c1814d40c052572b2c3c00160c8125258855025de000f0005a88bb47b40763097aa51b0022ea48bd2a4b7a7d52eed03123029a3554306242f00003a5d8d41f936571f01703c245e5fbd6e1f80018095a49ff0007800183a2d836707a2090dc288b9483092316c3032c24a8f00046949845302aaf123e00a0710520d8608c78003c000c62cf0001010e83d5e000f000409c6415201c2f0001254f8ba5e000263a78003749fe00060d178003c001a026e0c4a00f401b7e0008c419a7464a0e2d6df208f80025aac45067340780014477e000b0b8f8001041be0002554f8003c001e000000cf8003c300a0b6f14bd05ced2a5e00030be78003c0000982c03e78003c001e0003c9d8874bc00005da8002ce97bc000e10e13546690381d945c9f2238e24d831e49d25113f8002c111e000f0002e590ca80e183f000780014303e000f00039a9e9041e000807e684abc001e000f0006da84c3c5e00010a4325fbc001e000f0003889b5301e000600d7800043cbe000634f937109926a159f00078000c51b383850f5c8487f38de000f00030a3a8267201050cdb0397c000217be0ee4823142934e3ff00069ab2b2b1e000f0007a9cf7421a166a49806383c001e000f000780008425616f8065f1a2453bbe000c6dbf8003c0016231d0f7496dfc000e197701858a0f449fe000fc5bf8003c000c59af254f8000c3fd8002b4f3508bbc001e000447af8000854342a7f0007800141c799e02023ea65fc00165db4d4d1a11f00a7e000d1)) else (if j<3 then (0xd1b84f3385625dc70f389fdc8254248e6dff8003c00186a360e77800384b9a101424f561bfc0008c4f374ff8003c0012d9af0003a6d7f43e6d4982c92243ef0ff60faf0003a61ed8b80004406e400bbc001a21ac078f8003c00140fde0b578002c0d3e1d3f00078003c0018e99b051d613f01efe0005129f8003cc9c8211f000780039d2be000510578003c001e0005d07289f2c21bc045f0001e7574328a1b6f000326dbc001e00000bf9e9d7c001e000f0005067d7367858be07ca224f414189e8601a22357c001e50b93290a5afc001a0adf00078000b1b6b2a1430f78003c0002092a0c2e9103c0010060f000425b702afac5af0007b662d34161450331f800352a9e000f000780020d34a9a2f0001040072d1e000f00009517c001e000f000518314956615cd08f687f3c000406ce4a2a3683f4a10d5254cc78002d3d22cf5c1395637bc001e1e690ac685ac04a83959204c682b8c16741d4c05f709e4db8060c5f00000113c001e9a8c02b229f34121287f20c9f80013357e000f0007800304c9e0009128f8003402fe00061507800302e5e00001058842fc001609bf00040087c001614af00000a57736a0201f00058a6bc000005bdc6c7690cc4c7003a2094894f8445b01af313ad024c44d68033e4c9f0228c1b52132f00068366954260cff00028021c0b50c41f00078003c001054b7442f8003c001e000f0fd989c180d441bdf0004118d909fe000f00078632cd3c81262220f8002c2616048031f102dd4c1b058d8101e87cbc48d4087e02faa6bf41084852328dc980cb3dda012d51f5079c9bb46091c6ec78003c001e000f0007800142468156f00078003c000c23ef000534f7c001e000a146384ebc001e000f0001005bc00040a1f0002094bc001e000f00078003c001e000f000734efc00089b0404178000c1702e4dfd35f8003c00179edc51f8886f42a58192614fb6583c001e00010786b157c000ad47f000381af00ff5955f00078003c00061b08089f8002c40528350531780030014e27df000780008317e000f000780015bc7e21f06aa48aa5dc97a184a05d083bdc32001c750127035f437de0006069c815c818ee108c13f3b6efc00004ff202cd98fc5559605d90309822c440f4614e01f9a527c001e000254b18813c001445ee0fce91098207046936ca21811c35b40720b51406a14cb12aa7105e4888bc000223fa0beb17b10aa9e000f0000875e83972120f000084144199e0000133204dbc0014da9f00078003c000e064f00078003c001e00020a6002e5dbb62dd9f00011a04882ac1fddd3b217f141cc89b704a198587043979c38118285dfc001e000f00078000f437e000f0003393bc001e000f00078a4fc001e000f00078003c001e000154ff8003838be000e0cd1004cb4d9e000533178003c000c0aa2d36fb6d684) else (if j<4 then (0x94073e1515951082562ea9f00019689c296822314a2302cbc055e00010261896d409cba51f0005e8f3c000607864dff80034959e000f6c17800234a7e000f130112968b21e000d14948547348b0074f00048663c001a0bbf00078003c00186482018c825504b1e0008133f8003f36d20ee52c8f8000c12ca22af0003854e8831e000f0007b7b752664de6108a4045470b6ad7ef0002a702c3c90138f0003818884f6858f7015b6204030de00050167118ab4deac726096720dfc001e0008c4078003c00081b260ee804760cdde00056d0980efc001e000103878003c001e000f0007800080abe000f0007800145308128f000780024283e000f000780014081e0b0f0007800383d8c61a50ba8b85381ce99ef942e512b7c001e000e08b4b16fcc25e000f00078003c00141f5f00078003c001662df00060338523260ff62e1801f7c001e000f00078003c00040fbe06fe02a3155aeda25c947619904bd093d809e6027bcb0741254020f917d850be000f000780015b01c102f00008926c53dc0a4f00028621c0bde000c0ae88666800ecdbd7cabf2193c0008a9df0001b78b34f9e000514a50264028de000f00038737338be000f00078003411fe000f00056157b4dd2020b0d67800104f1e000108278001dbcfe0006280880bfc001e000c6a28a6234395e00090dd98273c001a1cff00038763c0000841f00078003c001e000f145f8003c001608df0005e35fc00104a2f0007800243dbe11fa309f031181d3e000b1087800184dde00044ec58152082f250542f40971308b828559137f8000c26982057433e8238531d49daf000115b96545e000f0004141288290542670af203e1ce621a6f087f021bc0010117e0637810b53e2e66adce2702afc073ae0a90f83e4f342f2ba1ca32cf8001dc3bc16790e67800103798050a0ad301b8416be000a6d5393fb9c24420ef000780029c33c27650bb4a93403aa52ada0e1e829540f26015a0af361cf84ef29db34ecd8a9883662265c0c3883e0d0b5c018f000582fedb7c80d080e836143d49641d904d54e353c001e00024317800383157e9a623ef800051c6a21782d0f8032400d1aa4ed39c6ab3c001e0006d236832b98cfe000609cea78e149d4000f000505b70d4be000f00078003c001e000f4ddf8001d058410af00078003c000e206f000797a7c000c871f00010865c533e000f00078003c001e000f00078003d9a9a07ef0a1025ff02f0864df0a6b243b528fca4c22c178003c001e000f0004811bc0002e9cc4f2386944b1539268d3da928001837589e4de6a28e4d3a81a7d107f80028323a1b41115f8003c00161d6e328a87108d53261df000506d7c001e000b044f80009c16a09d712b867abc00159d8f00078000133404a64027f8003c000a26a708df8003c000c09470ad80860586ec244f70) else (0x3c000450df00078003c001e037c13478003c001c04be54af800155317930828178000fcdc0003b30cc8078021))))
def genData11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def genIndex11 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x7a7a6b7802a95074307f9e60a233859e8f8052ad284ab366f80304f8008afecf807d6780780608a61fad780092c36d6328ce49d3a38b882cb4f807b08a00a9d26ab353803bfe8124e467804b188d58468686bf8078006c7807807807801e0005383e8b6aa342f807316066bc2837800610a40a383b120f8036a307d69b8a1b89abf09f802ac7807807807807a8e165b578078078028c7807807807801807807803e4f27780401f8078056522180218842cc017801a5200dd9f80780099c39f807807807802a17807807d2f802bcd09780280f290001800278440014db00819)
def generatedLevels : Nat → Packing
  | 3 => (7,8,7,0,0,6,0,genData3)
  | 4 => (87,7,7,0,0,10,0,genData4)
  | 5 => (195,6,7,0,0,13,0,genData5)
  | 6 => (462,5,7,0,0,15,0,genData6)
  | 7 => (1061,4,7,0,0,17,0,genData7)
  | 8 => (1788,3,7,0,0,18,0,genData8)
  | 9 => (686,2,7,0,0,17,0,genData9)
  | 10 => (27,1,7,0,0,12,0,genData10)
  | 11 => (1,0,7,0,0,0,0,genData11)
  | _ => emptyPacking
def generatedIndex : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 2 12 3 8 3 1 genIndex4
  | 5 => lookupWord 37 220 5 13 7 2 genIndex5
  | 6 => lookupWord 86 515 6 15 8 3 genIndex6
  | 7 => lookupWord 226 1353 6 16 9 3 genIndex7
  | 8 => lookupWord 482 2891 7 18 11 3 genIndex8
  | 9 => lookupWord 789 4734 8 18 11 3 genIndex9
  | 10 => lookupWord 307 1840 6 17 10 3 genIndex10
  | 11 => lookupWord 23 139 5 12 5 3 genIndex11
  | _ => fun _ => none
def qF_ : Forest := ⟨507,11,fun i => generatedSamples[i]?.getD (0,0),generatedColumns,[[], [84], [64,49,117], [64,49,116,117], [80,49,84,117], [80,49,116], [112], [112,84]],generatedLevels,generatedIndex⟩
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
theorem genP8_1657 : block qF_ 8 1657 85 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1742 : block qF_ 8 1742 46 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB8 : block qF_ 8 0 1788 = true := (@block_merge qF_ 8 0 881 907 (@block_merge qF_ 8 0 401 480 (@block_merge qF_ 8 0 113 288 (@block_merge qF_ 8 0 17 96 genP8_0 genP8_17) (@block_merge qF_ 8 113 96 192 genP8_113 (@block_merge qF_ 8 209 96 96 genP8_209 genP8_305))) (@block_merge qF_ 8 401 192 288 (@block_merge qF_ 8 401 96 96 genP8_401 genP8_497) (@block_merge qF_ 8 593 96 192 genP8_593 (@block_merge qF_ 8 689 96 96 genP8_689 genP8_785)))) (@block_merge qF_ 8 881 480 427 (@block_merge qF_ 8 881 192 288 (@block_merge qF_ 8 881 96 96 genP8_881 genP8_977) (@block_merge qF_ 8 1073 96 192 genP8_1073 (@block_merge qF_ 8 1169 96 96 genP8_1169 genP8_1265))) (@block_merge qF_ 8 1361 200 227 (@block_merge qF_ 8 1361 96 104 genP8_1361 (@block_merge qF_ 8 1457 8 96 genP8_1457 genP8_1465)) (@block_merge qF_ 8 1561 96 131 genP8_1561 (@block_merge qF_ 8 1657 85 46 genP8_1657 genP8_1742)))))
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
theorem lowGenerated : Lower true (varsX 507) (qG_ 507) 12 :=
  lower_forest (g := qF_) (i := 0) (hints := 51)
    (before_sound generatedKnown generatedPrior) genGeometry genTables
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_meta_57160.ForestCore
namespace PEqualNP.Outside.L_meta_57160
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds ForestCore
def graph (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0,3,1,3,0,4,1,4,2,4,0,5,1,5,2,5,4,5,0,6,1,6,3,6,4,6,5,6,0,7,2,7,3,7,4,7,5,7,6,7] : List ℕ).length / 2,(List.ofFn x).getD (([0,3,1,3,0,4,1,4,2,4,0,5,1,5,2,5,4,5,0,6,1,6,3,6,4,6,5,6,0,7,2,7,3,7,4,7,5,7,6,7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0,3,1,3,0,4,1,4,2,4,0,5,1,5,2,5,4,5,0,6,1,6,3,6,4,6,5,6,0,7,2,7,3,7,4,7,5,7,6,7] : List ℕ).getD (2 * i + 1) 0) false = true)
def coding : Fin 8 → Nat := ![0,1,2,3,4,5,6,7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def roots : List Sig := List.ofFn (fun i : Fin 8 => inputs.getD (coding i) zero)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def codedGraph : Sig := 0xfffffffffffffffffffffffffffffffaffffffffffffffeefffffefefefeee00fffffffffffffffffffffffffffffffaffffffffffffffeefffffefefefeee00
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem wholeBound : Lower true roots codedGraph 13 := by
  have h := lift_ok (u := true) (ms := fixRows 4 0) (raw := roots) (T := codedGraph)
    (xs := [(inputs.getD 2 zero,16,20)]) (by decide +kernel) (qP_ _ (by decide +kernel))
    (qP_ _ (by decide +kernel)) lowGenerated
  have count : (([(inputs.getD 2 zero,16,20)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
def upperGates : List Gate := [⟨.or, [2,0]⟩, ⟨.or, [5,4]⟩, ⟨.or, [9,3]⟩, ⟨.or, [7,1]⟩, ⟨.or, [11,0]⟩, ⟨.or, [9,7]⟩, ⟨.or, [12,6]⟩, ⟨.and, [10,14]⟩, ⟨.and, [8,13]⟩, ⟨.and, [6,12]⟩, ⟨.and, [4,5]⟩, ⟨.or, [15,16]⟩, ⟨.or, [19,17]⟩, ⟨.or, [20,18]⟩]
theorem upper_shape : ∀ g ∈ upperGates,(g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [upperGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem upper_sem : ∀ x : Fin 8 → Bool,
    Circuit.eval ⟨upperGates,21⟩ (List.ofFn x) = graph x := by
  decide +kernel
end PEqualNP.Outside.L_meta_57160
open PEqualNP.Outside.L_meta_57160 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_57160 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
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

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79606_aux

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 504
def zero : Sig := 0
def one : Sig := BitVec.allOnes 504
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

def bit (i : Fin 504) (a : Sig) : Bool := a.getLsbD i.val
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
lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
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

lemma extract {u target} (gs : List Gate) (w : List Sig)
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

lemma b_read (i) (w : List Sig) (j : Nat) :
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

lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

def keepChoices (a b : Sig) (r : List Sig) : List (List Sig) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List Sig} {a b : Sig} {needed : Finset Sig}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : Sig} {ws : List Sig} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def operations (u : Bool) (a b : Sig) :=
  if u then [bin 0 a b, bin 1 a b, bin 2 a b, bin 3 a b] else [bin 0 a b, bin 1 a b]

theorem bin_mem_ops {u d} (hd : allowed u d) (a b : Sig) :
    bin d a b ∈ operations u a b := by
  rcases allowed_four hd with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [operations] <;> cases u <;> simp

def targetWord : Sig := (-1 : BitVec 252) ++ (0 : BitVec 252)

def distinguishes (u : Bool) (i : Fin 252) (x : Sig) : Prop :=
  let l := bit ⟨i.val, by omega⟩ x
  let r := bit ⟨252+i.val, by omega⟩ x
  if u then l ≠ r else l = false ∧ r = true

theorem bin_dist {u d} (hd : allowed u d) (i : Fin 252) (a b : Sig)
    (h : distinguishes u i (bin d a b)) : distinguishes u i a ∨ distinguishes u i b := by
  rcases allowed_four hd with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    unfold distinguishes at *
    simp only [bit_bin] at h
    revert h
    generalize bit (⟨i.val,by omega⟩ : Fin 504) a = al
    generalize bit (⟨252+i.val,by omega⟩ : Fin 504) a = ar
    generalize bit (⟨i.val,by omega⟩ : Fin 504) b = bl
    generalize bit (⟨252+i.val,by omega⟩ : Fin 504) b = br
    first | cases u <;> cases al <;> cases ar <;> cases bl <;> cases br <;> decide
          | cases al <;> cases ar <;> cases bl <;> cases br <;> decide

theorem live_dist {u T k S} (p : Live u T k S) (i : Fin 252) (h : distinguishes u i T) :
    ∃ a ∈ S, distinguishes u i a := by
  induction p using Live.ind with
  | stop _ => exact ⟨_,by simp,h⟩
  | @binary k U a b d hd _ _ _ _ _ ih =>
    obtain ⟨w, hw, hx⟩ := ih
    rcases Finset.mem_insert.mp hw with rfl | hm
    · rcases bin_dist hd i a b hx with ha | hb
      · exact ⟨a,by simp,ha⟩
      · exact ⟨b,by simp,hb⟩
    · exact ⟨w,by simp [hm],hx⟩

def sep (u : Bool) (x : Sig) : BitVec 252 :=
  if u then ((x >>> 252) ^^^ x).setWidth 252 else ((x >>> 252) &&& ~~~x).setWidth 252
def cuts (u : Bool) (ws : List Sig) : BitVec 252 := ws.foldr (fun w v => sep u w ||| v) 0

theorem sep_spec (u : Bool) (w : Sig) (i : Fin 252) :
    (sep u w).getLsbD i.val = true ↔ distinguishes u i w := by
  have bx (p q : Bool) : Bool.xor p q = true ↔ q ≠ p := by cases p <;> cases q <;> decide
  have hi : i.val < 504 := by omega
  cases u <;> simp [sep, distinguishes, bit, i.isLt, hi, Nat.add_comm, bx, and_comm]

theorem cuts_spec (u : Bool) (ws : List Sig) (i : Fin 252) :
    (cuts u ws).getLsbD i.val = true ↔ ∃ w ∈ ws, distinguishes u i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a xs ih =>
    change (sep u a ||| cuts u xs).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, sep_spec, ih]
    simp

theorem target_dist : ∀ (u : Bool) (i : Fin 252), distinguishes u i targetWord := by
  intro u
  cases u
  · change ∀ i : Fin 252, bit ⟨i.val,by omega⟩ targetWord = false ∧ bit ⟨252+i.val,by omega⟩ targetWord = true
    decide +kernel
  · change ∀ i : Fin 252, bit ⟨i.val,by omega⟩ targetWord ≠ bit ⟨252+i.val,by omega⟩ targetWord
    decide +kernel

theorem full_cut {u k} (ws : List Sig) (h : Live u targetWord k ws.toFinset) : cuts u ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_dist h ⟨j,hj⟩ (target_dist u _)
  have ht := (cuts_spec u ws ⟨j,hj⟩).mpr (by simpa using hw)
  change (cuts u ws)[j] = (BitVec.allOnes 252)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using ht

def viable (u : Bool) (k : Nat) (ws : List Sig) : Bool :=
  decide (ws.length ≤ k+1) && (cuts u ws == -1)

theorem viable_of {u k n} {ws : List Sig} (hs : ws.Nodup) (h : Live u targetWord k ws.toFinset)
    (le : k ≤ n) : viable u n ws = true := by
  have hc := live_size h
  rw [List.toFinset_card_of_nodup hs] at hc
  simp [viable, full_cut ws h, show ws.length ≤ n+1 by omega]

def walk (u : Bool) : Nat → List Sig → Bool
  | 0,ws => ws == [targetWord]
  | n+1,ws => (ws == [targetWord]) || (pairs ws).any fun (a,b,r) =>
    (operations u a b).any fun z => !(ws.contains z) && (keepChoices a b r).any fun kept =>
      viable u n (z::kept) && walk u n (z::kept)

theorem walk_complete (u : Bool) (n : Nat) {k : Nat} {ws : List Sig} (le : k ≤ n)
    (hn : ws.Nodup) (h : Live u targetWord k ws.toFinset) : walk u n ws = true := by
  induction n generalizing k ws with
  | zero =>
    have eq : k = 0 := by omega
    subst k
    simp [walk, singleton_list hn h.1]
  | succ n ih =>
    cases k with
    | zero => simp [walk, singleton_list hn h.1]
    | succ k =>
      obtain ⟨U,a,b,d,hd,hs,pa,pb,hab,hf,tail⟩ := h
      have ha : a ∈ ws := List.mem_toFinset.mp (hs ▸ Finset.mem_insert_self ..)
      have hb : b ∈ ws := List.mem_toFinset.mp (hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
      obtain ⟨r,picked,perm⟩ := pick_two ha hb hab
      let z := bin d a b
      have fresh : z ∉ ws := fun hz => hf (hs ▸ (List.mem_toFinset.mpr hz))
      have go {x y : Sig} (p : ws.Perm (x::y::r)) (he : ws.toFinset = insert x (insert y U))
          (mz : z ∈ operations u x y) :
          ((operations u x y).any fun v => !(ws.contains v) && (keepChoices x y r).any fun kept =>
            viable u n (v::kept) && walk u n (v::kept)) = true := by
        obtain ⟨kept,hk,nd,eq⟩ := recover_kept p hn he
        have nf : z ∉ kept := fun hz => hf (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (eq ▸ List.mem_toFinset.mpr hz)))
        have nd' := List.nodup_cons.mpr ⟨nf,nd⟩
        have t : Live u targetWord k (z::kept).toFinset := by simpa [eq,z] using tail
        apply List.any_eq_true.mpr
        refine ⟨z,mz,Bool.and_eq_true_iff.mpr ⟨by simpa using fresh,?_⟩⟩
        exact List.any_eq_true.mpr ⟨kept,hk,Bool.and_eq_true_iff.mpr
          ⟨viable_of nd' t (by omega),ih (by omega) nd' t⟩⟩
      apply Bool.or_eq_true_iff.mpr
      right
      apply List.any_eq_true.mpr
      rcases picked with hab' | hba
      · exact ⟨(a,b,r),hab',go perm hs (bin_mem_ops hd _ _)⟩
      · have mz : z ∈ operations u b a := by
          change bin d a b ∈ operations u b a
          rw [bin_flip hd a b]
          exact bin_mem_ops (flip_flip hd).1 b a
        exact ⟨(b,a,r),hba,go (perm.trans (.swap _ _ _)) (hs.trans (Finset.insert_comm ..)) mz⟩

def startList (u : Bool) (n : Nat) (roots : List Sig) :=
  roots.sublists.filter (viable u n)

theorem start_complete {u n k roots} (le : k ≤ n) (nd : roots.Nodup)
    {S} (p : Live u targetWord k S) (hs : ∀ a ∈ S, a ∈ roots) :
    ∃ ws ∈ startList u n roots, walk u n ws = true := by
  classical
  let ws := roots.filter (· ∈ S)
  have he : ws.toFinset = S := by
    ext a
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact hs a
  have h : Live u targetWord k ws.toFinset := he.symm ▸ p
  have distinct := nd.filter (fun a => decide (a ∈ S))
  exact ⟨ws,List.mem_filter.mpr ⟨List.mem_sublists.mpr (List.filter_sublist ..),viable_of distinct h le⟩,
    walk_complete u n le distinct h⟩

def raw : List Sig := [((((((((38858675*1000000000000000000+228879511595317995)*1000000000000000000+450390597321942652)*1000000000000000000+353571654324886966)*1000000000000000000+557206260261407809)*1000000000000000000+18103030130011180)*1000000000000000000+728840397198877584)*1000000000000000000+475155857222570670)*1000000000000000000+505889651580731392),((((((((43926616*1000000000000000000+80087808421081312)*1000000000000000000+104261431490781940)*1000000000000000000+353780906920609647)*1000000000000000000+313472971476559203)*1000000000000000000+598542638358705073)*1000000000000000000+362315876111864931)*1000000000000000000+656882924183204823)*1000000000000000000+945213997790265344),((((((((47305709*1000000000000000000+497121866775340358)*1000000000000000000+645573322143528880)*1000000000000000000+271290135381993298)*1000000000000000000+643234813579454382)*1000000000000000000+521312473182059108)*1000000000000000000+260517554434994873)*1000000000000000000+382817575984684891)*1000000000000000000+310715145795141632),((((((((50787296*1000000000000000000+553542105696957939)*1000000000000000000+502245763846051683)*1000000000000000000+736229283680229655)*1000000000000000000+769257982767944022)*1000000000000000000+282328869622920967)*1000000000000000000+132637188313563598)*1000000000000000000+245659683246956710)*1000000000000000000+729489156977721344),((((((((52323302*1000000000000000000+595649232796085447)*1000000000000000000+916460025972127393)*1000000000000000000+195568901040314650)*1000000000000000000+236425785173608451)*1000000000000000000+885820867338634282)*1000000000000000000+699478819426962850)*1000000000000000000+20543587616573827)*1000000000000000000+738156606580326400)]
def negativeRows : List (Fin 32) := [0,1,2,4,6,8,10,12,16,18,20,24,26,28]
def positiveRows : List (Fin 32) := [3,5,7,9,11,13,14,15,17,19,21,22,23,25,27,29,30,31]
def cell (i : Fin 504) : Fin 32 := if i.val < 252 then negativeRows.getD (i.val / 18) 0 else positiveRows.getD ((i.val-252) % 18) 0
def row (v : Fin 32) (j : Fin 5) := Nat.testBit v.val j.val
def goal (x : Fin 5 → Bool) := Nat.testBit 3941264040 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 0 in
theorem sample_inputs : ∀ i : Fin 504, raw.map (bit i) = List.ofFn (row (cell i)) := by decide +kernel
set_option maxRecDepth 90000 in
set_option maxHeartbeats 0 in
theorem sample_target : ∀ i : Fin 504, goal (row (cell i)) = bit i targetWord := by decide +kernel

set_option maxRecDepth 90000 in
set_option maxHeartbeats 0 in
theorem sampled_budget {u n} (C : Circuit) (hf : PEqualNP.MetaComplexity.FanInTwo C)
    (hm : u=false → ∀ g ∈ C.gates, isNot g=false)
    (hc : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = goal x)
    (nd : (raw.map (nrm u)).Nodup) (bound : C.gates.countP (fun g => !isNot g) ≤ n) :
    ∃ ws ∈ startList u n (raw.map (nrm u)), walk u n ws = true := by
  have hp : proper targetWord := by unfold proper; decide +kernel
  have e : (execute C.gates raw).getD C.output zero = targetWord := by
    apply bit_ext
    intro i
    rw [← b_read, execute_bits _ _ _ (fun g hg => (hf g hg).1), sample_inputs]
    exact (hc (row (cell i))).trans (sample_target i)
  have hx : targetWord ∈ execute C.gates raw := by
    rw [List.getD_eq_getElem?_getD] at e
    cases hi : (execute C.gates raw)[C.output]? with
    | none => rw [hi] at e; exact (hp.1 e.symm).elim
    | some w =>
      rw [hi] at e
      exact (show w = targetWord from e) ▸ List.mem_of_getElem? hi
  have he : nrm u targetWord = targetWord := nrm_id (by decide +kernel)
  obtain ⟨k,S,le,p,sub⟩ := extract C.gates raw hf hm hp
    (show targetWord ∈ (execute C.gates raw).map (nrm u) from List.mem_map.mpr ⟨_,hx,he⟩)
  exact start_complete (le.trans bound) nd p sub
set_option maxRecDepth 90000 in
set_option maxHeartbeats 0 in
theorem signedStart : (startList true 5 (raw.map (nrm true))).all (fun ws => ws == raw) = true := by decide +kernel
set_option maxRecDepth 90000 in
set_option maxHeartbeats 0 in
theorem signedClosed : walk true 5 raw = false := by decide +kernel
theorem signedDead : ¬∃ w ∈ startList true 5 (raw.map (nrm true)), walk true 5 w = true := by
  rintro ⟨w,hw,hy⟩
  have he : w = raw := eq_of_beq (List.all_eq_true.mp signedStart w hw)
  subst w
  exact Bool.noConfusion (hy.symm.trans signedClosed)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 0 in
theorem monoStart : (startList false 6 (raw.map (nrm false))).all (fun ws => ws == raw) = true := by decide +kernel
set_option maxRecDepth 90000 in
set_option maxHeartbeats 0 in
theorem monoClosed : walk false 6 raw = false := by decide +kernel
theorem monoDead : ¬∃ w ∈ startList false 6 (raw.map (nrm false)), walk false 6 w = true := by
  rintro ⟨w,hw,hy⟩
  have he : w = raw := eq_of_beq (List.all_eq_true.mp monoStart w hw)
  subst w
  exact Bool.noConfusion (hy.symm.trans monoClosed)

theorem minimumFloor (C : Circuit) (hf : PEqualNP.MetaComplexity.FanInTwo C)
    (hc : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = goal x) : 7 ≤ C.gates.length := by
  by_contra hn
  have hlen : C.gates.length ≤ 6 := by omega
  have le : C.gates.countP (fun g => !isNot g) ≤ C.gates.length := List.countP_le_length
  by_cases hm : ∀ g ∈ C.gates, isNot g = false
  · exact monoDead (sampled_budget C hf (fun _ => hm) hc (by decide +kernel) (le.trans hlen))
  · have ne : C.gates.countP (fun g => !isNot g) ≠ C.gates.length := by
      intro eq
      apply hm
      intro g hg
      simpa using List.countP_eq_length.mp eq g hg
    exact signedDead (sampled_budget C hf (by intro h; contradiction) hc (by decide +kernel) (by omega))

def sevenGate : Circuit := ⟨[⟨.or, [3,4]⟩,⟨.or, [1,2]⟩,⟨.and, [1,2]⟩,⟨.or, [6,5]⟩,⟨.and, [7,5]⟩,⟨.and, [0,8]⟩,⟨.or, [10,9]⟩], 11⟩

theorem witnessLegal : ∀ g ∈ sevenGate.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [sevenGate,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
    <;> first | exact Or.inl rfl | exact Or.inr rfl | decide
theorem witnessSize : sevenGate.gates.length = 7 := rfl
theorem witnessRows : ∀ a b c d e : Bool,
    sevenGate.eval (List.ofFn ![a,b,c,d,e]) = goal ![a,b,c,d,e] := by decide +kernel
theorem witnessCorrect (x : Fin 5 → Bool) : sevenGate.eval (List.ofFn x) = goal x := by
  have hx : x = ![x 0,x 1,x 2,x 3,x 4] := by funext i; fin_cases i <;> rfl
  exact (congrArg (fun z => sevenGate.eval (List.ofFn z)) hx).trans
    ((witnessRows (x 0) (x 1) (x 2) (x 3) (x 4)).trans (congrArg goal hx.symm))

end PEqualNP.Outside.L_meta_79606_aux

theorem PEqualNP.Outside.L_meta_79606 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 3941264040 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 3941264040 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro gs o hg _hcount hc
  have hf : PEqualNP.MetaComplexity.FanInTwo ⟨gs,o⟩ := by
    intro g hm
    obtain ⟨op,len⟩ := hg g hm
    refine ⟨?_,len⟩
    rcases op with h | h | h <;> simp [h]
  have lo := PEqualNP.Outside.L_meta_79606_aux.minimumFloor ⟨gs,o⟩ hf hc
  exact ⟨PEqualNP.Outside.L_meta_79606_aux.sevenGate.gates,PEqualNP.Outside.L_meta_79606_aux.sevenGate.output,PEqualNP.Outside.L_meta_79606_aux.witnessLegal,
    PEqualNP.Outside.L_meta_79606_aux.witnessSize.le.trans lo,PEqualNP.Outside.L_meta_79606_aux.witnessCorrect⟩

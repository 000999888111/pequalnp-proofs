import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The graph, restrictions and all search certificates below are for L_meta_116533.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below. The two root certificates here cover the unpinned graph.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_116533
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

-- Remove a last computed signal from a backward derivation. A gate whose value
-- is already available, or is unused by the suffix, needs no entry in the plan.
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

def inputs : List Sig := [(BitVec.ofNat 512 (word80 [0xaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa])),(BitVec.ofNat 512 (word80 [0xcccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc])),(BitVec.ofNat 512 (word80 [0xf0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0])),(BitVec.ofNat 512 (word80 [0xff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00])),(BitVec.ofNat 512 (word80 [0xffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000])),(BitVec.ofNat 512 (word80 [0xffffffff,0xffffffff0000,0xffffffff00000000,0xffffffff00000000ffff,0xffff00000000ffffffff,0xffffffff0000,0xffffffff00000000])),(BitVec.ofNat 512 (word80 [0xffffffff,0xffffffff000000000000,0xffffffffffffffff,0xffff,0xffffffffffff00000000,0xffffffffffff,0xffff0000000000000000])),(BitVec.ofNat 512 (word80 [0xffffffff,0xffffffffffffffffffff,0xffff0000000000000000,0xffff,0xffffffffffffffffffff,0xffffffff000000000000,0])),(BitVec.ofNat 512 (word80 [0xffffffff,0xffffffffffffffffffff,0xffffffffffffffffffff,0xffffffffffffffff0000,0,0,0]))]
def graph : Sig := (BitVec.ofNat 512 (word80 [0xffffffff,0xfffffffeffffffffffff,0xfffefffffffffffffffe,0xfffefffafefeee00ffff,0xfffffffffffeffffffff,0xfffffffeffffffffffff,0xfffefffefffafefeee00]))
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 3) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7)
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
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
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
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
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
  (List.range 9).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def typeWord (t : Nat) : Sig := bin (t/81) (inputs.getD (t/9 % 9) zero) (inputs.getD (t % 9) zero)
def varsX (m : Nat) : List Sig := if m<512 then vars m else vars m ++ [typeWord (m/512-1)]
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else zero
def graphGoal (m : Nat) : Sig :=
  let x := vertex m
  (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7)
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
  | 0 => (word80 [0x1000000000000,0x10000000000000001,0x10000,0x100000000,0x1000000000000,0x10000000000000001])
  | 1 => (word80 [0x10000000000000000,0x10000,0,0x1000000000000,1])
  | 2 => (word80 [1,0x10000,0,0,0x10000000000000001])
  | 3 => (word80 [0x10000,0,0,1])
  | 4 => (word80 [0x100000000,0x1000000000000,0x10000000000000001])
  | 5 => (word80 [0x1000000000000,1])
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
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
def colFree (m z o : Nat) := m ^^^ (m &&& (z ||| o))
def chartGoal (m : Nat) : Sig := graphGoal m
def rawMask (m : Nat) (c : ColumnInfo) : Nat := m % 512+512*(c.1/512)
def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let (z,o,q,s,L) := c
  let ms := fixRows z o
  let raw := rawMask m c
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G &&
    (movedWord ms (subcube z o)==one) &&
    (if q=0 then checkEssential G (varsX free) xs && decide (L ≤ count-1)
     else properB (graphGoal q) &&
       checkLift (fixRows (colFree free q 0) 0) G (varsX free) (varsX q) (graphGoal q) xs &&
       decide (L ≤ prior q+count))

theorem col_sound {u} {m : Nat} (c : ColumnInfo) (prior : Nat → Nat)
    (valid : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (ok : colCheck m c prior = true) : Slice u (varsX (rawMask m c)) (chartGoal m) (subcube c.1 c.2.1) c.2.2.2.2 := by
  revert ok
  obtain ⟨z,o,q,s,L⟩ := c
  intro ok
  let ms := fixRows z o
  let raw := rawMask m (z,o,q,s,L)
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  change (((properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G) &&
    (movedWord ms (subcube z o)==one)) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (proper_of _ ok.1.1.1)
  intro p bank hr ha
  have hh := ok.2
  by_cases hq : q=0
  · simp only [colCheck,hq,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lower_count (proper_of _ ok.1.1.1) xs hh.1 p bank hr ha)
  · simp only [colCheck,hq,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lift_ok hh.1.2 (proper_of _ ok.1.1.1) (proper_of _ hh.1.1) (valid q) p bank hr ha)

def carryOK (old rep : Nat) (swaps : List Nat) :=
  (properB (graphGoal old) && plainWord (graphGoal old) && (varsX old).all plainWord) && properB (graphGoal rep) &&
    checkMap (swaps.map swapRows) (varsX old) (graphGoal old) (varsX rep) (graphGoal rep)
theorem carry_of {u old rep L swaps} (ok : carryOK old rep swaps = true)
    (h : Lower u (varsX rep) (graphGoal rep) L) : Lower u (varsX old) (graphGoal old) L := by
  simp only [carryOK,Bool.and_eq_true] at ok
  exact lower_map ok.2 (proper_of _ ok.1.1.1.1) ok.1.1.1.2 ok.1.1.2 (proper_of _ ok.1.2) h

def boundsBefore (entries : List (Nat × Nat)) (q : Nat) :=
  ((entries.find? (fun a => a.1 == q)).map Prod.snd).getD 0
theorem before_sound {u} (entries : List (Nat × Nat))
    (sound : ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2) (q : Nat) :
    Lower u (varsX q) (graphGoal q) (boundsBefore entries q) := by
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
    exact ⟨hv,rfl⟩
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
  (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  simp only [bit,graphGoal,liftGoal,BitVec.getLsbD_and,BitVec.getLsbD_or]
  simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide),pos 6 (by decide),pos 7 (by decide),pos 8 (by decide)]
abbrev Cov := Bits × Bits × Bits

def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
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
    (lower : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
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
theorem root_index {g top prior k i ws} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g top) (le : k ≤ top)
    (idx : indexedRoot g k i ws = true) : Impossible g.mode (targetOf g) k ws.toFinset := by
  simp only [indexedRoot,Bool.and_eq_true,decide_eq_true_eq] at idx
  rw [←sameWords_sound idx.2]
  exact forest_all g top prior low geom blocks _ le i idx.1

theorem lower_forest {g prior i hints} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g g.cap)
    (idx : indexedRoot g g.cap i (vars g.mask) = true) (hp : properB (targetOf g) = true)
    (ess : checkEssential (targetOf g) (vars g.mask) (graphPairs g.mask hints) = true)
    (all : (graphPairs g.mask hints).map Prod.fst = vars g.mask) :
    Lower g.mode (vars g.mask) (targetOf g) (g.cap+1) := by
  apply lower_impossible (proper_of _ hp) (essential_plain ess).1 (essential_plain ess).2 _ (root_index low geom blocks (Nat.le_refl _) idx)
  intro a ha
  apply essential_ok ess a
  rw [all]
  exact List.mem_toFinset.mpr ha

def Known (u : Bool) (entries : List (Nat × Nat)) := ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2
def extendKnown (old : List (Nat × Nat)) (L : Nat) (carries : List (Nat × List Nat)) :=
  carries.map (fun v => (v.1,L)) ++ old
theorem extend_ok {u old L m carries} (previous : Known u old)
    (main : Lower u (varsX m) (graphGoal m) L)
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

def listPieces {α} (f : α → Bool) (xs : List α) : Nat → Prop
  | 0 => xs.all f=true
  | d+1 => listPieces f (xs.take (xs.length/2)) d ∧ listPieces f (xs.drop (xs.length/2)) d
theorem pieces_all {α f xs d} (h : @listPieces α f xs d) : xs.all f=true := by
  induction d generalizing xs with
  | zero => exact h
  | succ d ih =>
    have ap : ((xs.take (xs.length/2)) ++ (xs.drop (xs.length/2))).all f=true := by
      simp only [List.all_append,ih h.1,ih h.2,Bool.and_self]
    simpa only [List.take_append_drop] using ap
theorem slice_self {u} {raw : List Sig} {T : Sig} {L : Nat} (pT : proper T) (h : Lower u raw T L) :
    Slice u raw T one L := by
  refine ⟨id,raw,fun r => bit_one r,fun a ha => ?_,observe_proper pT,h⟩
  exact Or.inl (List.mem_map_of_mem ha)

theorem plainA {u} {m q cap : Nat} {prior : Nat → Nat} (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (e : (graphGoal q == graphGoal m && (varsX q == vars m) && (prior q == cap+1) && properB (graphGoal m) &&
      decide (vars m).Nodup && poolCut u one (cap+1) cap 0 (vars m) (vars m)) = true) :
    Impossible u (graphGoal m) cap (vars m).toFinset := by
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩ := e
  have h := low q
  rw [e1,e2,e3] at h
  exact poolCut_sound (slice_self (proper_of _ e4) h) [] rfl e5 e6

theorem cut_root {u} {m cap : Nat} {prior : Nat → Nat} {ws : List Sig}
    (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q)) (ci : ColumnInfo)
    (ok : colCheck m ci prior = true)
    (cut : (decide ws.Nodup && poolCut u (subcube ci.1 ci.2.1) ci.2.2.2.2 cap 0 (varsX (rawMask m ci)) ws)=true) :
    Impossible u (graphGoal m) cap ws.toFinset := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cut
  exact poolCut_sound (col_sound ci prior low ok) [] rfl cut.1 cut.2

theorem index_root {u} {g : Forest} {m cap i : Nat} {prior : Nat → Nat} {ws : List Sig}
    (hm : g.mask=m) (hu : g.mode=u) (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g cap)
    (idx : indexedRoot g cap i ws = true) : Impossible u (graphGoal m) cap ws.toFinset := by
  subst hm
  subst hu
  exact root_index low geom blocks (Nat.le_refl _) idx

def essOK (m hints : Nat) : Bool :=
  let xs := graphPairs m hints
  properB (graphGoal m) && checkEssential (graphGoal m) (vars m) xs && (xs.map Prod.fst == vars m)
theorem plain_low {u} {m hints cap : Nat} (ok : essOK m hints = true)
    (a : Impossible u (graphGoal m) cap (vars m).toFinset) : Lower u (vars m) (graphGoal m) (cap+1) := by
  simp only [essOK,Bool.and_eq_true,beq_iff_eq] at ok
  apply lower_impossible (proper_of _ ok.1.1) (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 _ a
  intro v hv
  apply essential_ok ok.1.2 v
  rw [ok.2]
  exact List.mem_toFinset.mpr hv



def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[⟨.or,[6,7]⟩,⟨.or,[0,1]⟩,⟨.or,[0,2]⟩,⟨.or,[3,4]⟩,⟨.or,[5,9]⟩,⟨.or,[8,9]⟩,⟨.or,[3,8]⟩,⟨.or,[4,5]⟩,⟨.or,[8,15]⟩,⟨.and,[14,12]⟩,⟨.and,[13,11]⟩,⟨.and,[16,10]⟩,⟨.or,[17,18]⟩,⟨.or,[20,19]⟩], 21⟩

theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 8 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 14 := rfl

theorem noNotReuse {gates : List Gate} (fit : ∀ g ∈ gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (h : ∀ g ∈ gates, g.op ≠ GateOp.not) :
    ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨ops,arity⟩ := fit g hg
  refine ⟨?_,arity⟩
  rcases ops with a | b | c
  · exact Or.inl a
  · exact Or.inr b
  · exact (h g hg c).elim


def sevenInputs : List Sig := vars 255
def sampleSeven (r : Row) (i : Fin 8) : Bool := bit r (sevenInputs.getD i.val zero)
theorem sevenList : List.ofFn (fun i : Fin 8 => sevenInputs.getD i.val zero) = sevenInputs := rfl
theorem sevenSampled (r : Row) : List.ofFn (sampleSeven r) = sevenInputs.map (bit r) := by
  rw [←sevenList,List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sevenTable : ∀ r : Row, bit r graph = target (sampleSeven r) := by decide +kernel

theorem sevenEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates sevenInputs).getD i zero) =
      (C.wires (List.ofFn (sampleSeven r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sevenSampled]
  rfl

def lowRow (i : Fin 8) : Row := Fin.ofNat 512 (1 <<< ([3, 3, 4, 0, 0, 0, 0, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 8) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< ([3, 3, 4, 0, 0, 0, 0, 0] : List Nat).getD i.val 0))

set_option maxHeartbeats 1000000 in
theorem allSevenRequired :
    (∀ i : Fin 8, bit (lowRow i) graph ≠ bit (highRow i) graph) ∧
    (∀ i j : Fin 8, i ≠ j →
      bit (lowRow i) (sevenInputs.getD j.val zero) =
      bit (highRow i) (sevenInputs.getD j.val zero)) := by decide +kernel

theorem physicalSigned (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k sevenInputs.toFinset := by
  have goalEq : (execute C.gates sevenInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (sevenEval C legal C.output r).trans ((computes (sampleSeven r)).trans (sevenTable r).symm)
  have out := get_rep (u:=true) (execute C.gates sevenInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates sevenInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : sevenInputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ sevenInputs) : ∃ i : Fin 8, sevenInputs.getD i.val zero = a := by
    rw [←sevenList] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = sevenInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run sevenInputs (sevenInputs.getD i.val zero) sub (lowRow i) (highRow i)
        (allSevenRequired.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply allSevenRequired.2 i j
      rintro rfl
      exact hn rfl
  exact ⟨k,hk,eq ▸ run⟩

theorem replaceShort 
    (lower : Impossible true graph 12 sevenInputs.toFinset) (gates : List Gate) (o : Nat)
    (fit : ∀ g ∈ gates, (g.op=GateOp.and ∨ g.op=GateOp.or ∨ g.op=GateOp.not) ∧ g.inputs.length≤2)
    (correct : ∀ x : Fin 8 → Bool, (Circuit.mk gates o).eval (List.ofFn x)=target x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) ∧
       gs.length≤gates.length ∧ ∀ x : Fin 8 → Bool, (Circuit.mk gs out).eval (List.ofFn x)=target x := by
  classical
  by_cases big : 14 ≤ gates.length
  · exact ⟨smallCircuit.gates,smallCircuit.output,witnessMonotone,witnessSize.symm ▸ big,witnessCorrect⟩
  by_cases mono : ∀ g ∈ gates, g.op ≠ GateOp.not
  · exact ⟨gates,o,noNotReuse fit mono,Nat.le_refl _,correct⟩
  push Not at mono
  obtain ⟨g,hg,hop⟩ := mono
  have lt : gates.countP (fun q => !isNot q) < gates.length := by
    rcases Nat.lt_or_ge (gates.countP (fun q => !isNot q)) gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
      simp [isNot,hop] at eq
  have legal : PEqualNP.MetaComplexity.FanInTwo (Circuit.mk gates o) := by
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using fit g hg
  obtain ⟨k,hk,run⟩ := physicalSigned (Circuit.mk gates o) legal correct
  change k ≤ gates.countP (fun q => !isNot q) at hk
  exact (lower k (by omega) run).elim
def g41Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3ff63ff63ff63ff63f,0xf63ff63ff63ff63ff63f])),(BitVec.ofNat 152 (word80 [0x492049204920492049,0x20492049204920492049]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc7fbc7fbc7fbc7fbc7,0xfbc7fbc7fbc7fbc7fbc7])),(BitVec.ofNat 152 (word80 [0x924092409240924092,0x40924092409240924092]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf8fdf8fdf8fdf8fdf8,0xfdf8fdf8fdf8fdf8fdf8])),(BitVec.ofNat 152 (word80 [0x248124812481248124,0x81248124812481248124]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g41C : List ColumnInfo := []
def g41A : List (List Nat) := [[],[83],[48],[48,80],[80,48],[80]]
def g41D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7
def g41L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g41D3)
  | _ => emptyPacking
def g41I (_ _ : Nat) : Option (Nat × Nat) := none
def g41 : Forest := ⟨41,3,fun i => g41Y[i]?.getD (0,0),g41C,g41A,g41L,g41I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g41P3_0 : block g41 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g41B3 : block g41 3 0 1=true := g41P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g41T : checkedTables g41 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g41 0 0 0 = true)
  · exact (rfl : block g41 1 0 0 = true)
  · exact (rfl : block g41 2 0 0 = true)
  · exact g41B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g41G : graphValid g41 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low41 : Lower true (varsX 41) (graphGoal 41) 4 := lower_forest (g:=g41) (i:=0) (hints:=3) (before_sound [] baseKnown) g41G g41T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K41 := extendKnown [] 4 [(41,[]),(74,[16,101]),(82,[16,67,101]),(84,[32,16,67,101]),(100,[32,16,83,67,100]),(104,[48,16,33,82,66,100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V41 : Known true K41 := extend_ok (m:=41) baseKnown low41 (by decide +kernel)
def g29Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe6de3fff03fff1ffe6,0xde3fff03fff1ffe6de3f])),(BitVec.ofNat 152 (word80 [0x648490a2850240206,0x48490a28502402064849]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x19e9c0fffc07fe3f19,0xe9c0fffc07fe3f19e9c0])),(BitVec.ofNat 152 (word80 [0x50e8db2c3161408450,0xe8db2c3161408450e8db]))),((BitVec.ofNat 152 (word80 [0xece607fffff8003fec,0xe607fffff8003fece607])),(BitVec.ofNat 152 (word80 [0x8a7b6b04185892808,0xa7b6b04185892808a7b6]))),((BitVec.ofNat 152 (word80 [0x1b3df8ffffffffc01b,0x3df8ffffffffc01b3df8])),(BitVec.ofNat 152 (word80 [0x891524c08206003089,0x1524c082060030891524]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g29C : List ColumnInfo := []
def g29A : List (List Nat) := [[],[64,50]]
def g29D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xf
def g29L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g29D3)
  | _ => emptyPacking
def g29I (_ _ : Nat) : Option (Nat × Nat) := none
def g29 : Forest := ⟨29,3,fun i => g29Y[i]?.getD (0,0),g29C,g29A,g29L,g29I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29P3_0 : block g29 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g29B3 : block g29 3 0 1=true := g29P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29T : checkedTables g29 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g29 0 0 0 = true)
  · exact (rfl : block g29 1 0 0 = true)
  · exact (rfl : block g29 2 0 0 = true)
  · exact g29B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29G : graphValid g29 (boundsBefore K41) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low29 : Lower true (varsX 29) (graphGoal 29) 4 := lower_forest (g:=g29) (i:=0) (hints:=1027) (before_sound K41 V41) g29G g29T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K29 := extendKnown K41 4 [(30,[16]),(46,[80,16,33,50,67]),(54,[32,16,83]),(58,[48,16,66,81,33]),(60,[32,16,49,65,81])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V29 : Known true K29 := extend_ok (m:=29) V41 low29 (by decide +kernel)
def g43Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3de871ff81fc7ffc7b,0xd0e3ff03f8fff8f7a1c7])),(BitVec.ofNat 152 (word80 [0x81a892451429080903,0x51248a2852101206a249]))),((BitVec.ofNat 152 (word80 [0xc6980e3ffe007cff8d,0x301c7ffc00f9ff1a6038])),(BitVec.ofNat 152 (word80 [0x169adb66193212902d,0x35b6cc326425205a6b6d]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfb978fffffff80fff7,0x2f1fffffff01ffee5e3f])),(BitVec.ofNat 152 (word80 [0x124882040202000,0x2491040804040000492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x66ff03fffffff000c,0xdfe07ffffffe0019bfc0])),(BitVec.ofNat 152 (word80 [0x26464930418040c24c,0x8c926083008184991924]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g43C : List ColumnInfo := [(2,0,41,0,4)]
def g43A : List (List Nat) := [[],[80]]
def g43D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g43L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g43D4)
  | _ => emptyPacking
def g43I (_ _ : Nat) : Option (Nat × Nat) := none
def g43 : Forest := ⟨43,4,fun i => g43Y[i]?.getD (0,0),g43C,g43A,g43L,g43I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43P4_0 : block g43 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g43B4 : block g43 4 0 1=true := g43P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43T : checkedTables g43 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g43 0 0 0 = true)
  · exact (rfl : block g43 1 0 0 = true)
  · exact (rfl : block g43 2 0 0 = true)
  · exact (rfl : block g43 3 0 0 = true)
  · exact g43B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43G : graphValid g43 (boundsBefore K29) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low43 : Lower true (varsX 43) (graphGoal 43) 5 := lower_forest (g:=g43) (i:=0) (hints:=51) (before_sound K29 V29) g43G g43T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K43 := extendKnown K29 5 [(77,[33,99,83]),(78,[16,32,99,83]),(92,[32,49,97,65,84]),(102,[32,99,67]),(114,[16,80,32,99,66]),(120,[48,65,32,98])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V43 : Known true K43 := extend_ok (m:=43) V29 low43 (by decide +kernel)
def g75Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe7d01c7fc0fc7cfe7,0xd01c7fc0fc7cfe7d01c7])),(BitVec.ofNat 152 (word80 [0x51d124928a290a051,0xd124928a290a051d1249]))),((BitVec.ofNat 152 (word80 [0x3f8b8e38fff007f3f8,0xb8e38fff007f3f8b8e38])),(BitVec.ofNat 152 (word80 [0x884b924930c3210884,0xb924930c3210884b9249]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3fe7703ffffff803fe,0x7703ffffff803fe7703f])),(BitVec.ofNat 152 (word80 [0x100024924104020100,0x2492410402010002492]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc018ffc0fffffffc01,0x8ffc0fffffffc018ffc0])),(BitVec.ofNat 152 (word80 [0x200049248208040200,0x4924820804020004924]))),(0x0,0x0),(0x0,0x0)]
def g75C : List ColumnInfo := [(1,0,74,0,4)]
def g75A : List (List Nat) := [[],[99],[16],[16,99]]
def g75D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g75L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g75D4)
  | _ => emptyPacking
def g75I (_ _ : Nat) : Option (Nat × Nat) := none
def g75 : Forest := ⟨75,4,fun i => g75Y[i]?.getD (0,0),g75C,g75A,g75L,g75I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g75P4_0 : block g75 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g75B4 : block g75 4 0 1=true := g75P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g75T : checkedTables g75 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g75 0 0 0 = true)
  · exact (rfl : block g75 1 0 0 = true)
  · exact (rfl : block g75 2 0 0 = true)
  · exact (rfl : block g75 3 0 0 = true)
  · exact g75B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g75G : graphValid g75 (boundsBefore K43) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low75 : Lower true (varsX 75) (graphGoal 75) 5 := lower_forest (g:=g75) (i:=0) (hints:=51) (before_sound K43 V43) g75G g75T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K75 := extendKnown K43 5 [(85,[33,67]),(86,[16,32,67]),(89,[48,65,33]),(90,[48,65,32,33]),(106,[16,80,32,66]),(108,[32,49,81,65]),(116,[64,81,32,50,49])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V75 : Known true K75 := extend_ok (m:=75) V43 low75 (by decide +kernel)
def g62Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf003ff0ff87ff007ff,0xff87fffcd47c560003ff])),(BitVec.ofNat 152 (word80 [0xa4280a201120a45214,0x81102080501c1694a529]))),((BitVec.ofNat 152 (word80 [0xfffc000ffffffff801,0xfff87fc35353a20ffc00])),(BitVec.ofNat 152 (word80 [0xc0302c40a002c06058,0xa01010a425122318c63]))),((BitVec.ofNat 152 (word80 [0xfffffff0007ffffffe,0x7ffcafd11df0001f])),(BitVec.ofNat 152 (word80 [0x140b002c20b008060,0x2c220a00a741086318c6]))),((BitVec.ofNat 152 (word80 [0x7fffffff,0xffff80004d2fe8007fe0])),(BitVec.ofNat 152 (word80 [0x982c08b044c090481,0x30004c100d22c94a5294]))),((BitVec.ofNat 152 (word80 [0xffffffffff80000000,0x33aa61bff8000])),(BitVec.ofNat 152 (word80 [0xe03000c00700e0701,0xc044702118a6118c6318]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g62C : List ColumnInfo := [(2,0,60,0,4),(4,0,58,0,4),(8,0,54,0,4),(16,0,46,0,4),(32,0,30,0,4)]
def g62A : List (List Nat) := [[],[82,67],[33,83],[33,49,65,81],[49,84],[49,66,81,33],[65,50],[65,82,49,50],[81,33,50,67],[81,66]]
def g62D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x57d4d10
def g62D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xc1a0fd20fd10
def g62H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xe0
def g62D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x23440bf
def g62H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x154000043a8,0x2dd080000038c0000,0x31803bbc400000003,0xac000000000000000001])
def g62L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g62D4)
  | 5 => (2,1,3,0,0,4,0,g62D5)
  | 6 => (1,0,3,0,0,0,0,g62D6)
  | _ => emptyPacking
def g62I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g62H5
  | 6 => lookupWord 2 37 1 8 1 3 g62H6
  | _ => fun _ => none
def g62 : Forest := ⟨62,6,fun i => g62Y[i]?.getD (0,0),g62C,g62A,g62L,g62I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P4_0 : block g62 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g62B4 : block g62 4 0 1=true := g62P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P5_0 : block g62 5 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g62B5 : block g62 5 0 2=true := g62P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P6_0 : block g62 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g62B6 : block g62 6 0 1=true := g62P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62T : checkedTables g62 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g62 0 0 0 = true)
  · exact (rfl : block g62 1 0 0 = true)
  · exact (rfl : block g62 2 0 0 = true)
  · exact (rfl : block g62 3 0 0 = true)
  · exact g62B4
  · exact g62B5
  · exact g62B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62G : graphValid g62 (boundsBefore K75) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low62 : Lower true (varsX 62) (graphGoal 62) 7 := lower_forest (g:=g62) (i:=0) (hints:=2167856) (before_sound K75 V75) g62G g62T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K62 := extendKnown K75 7 [(62,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V62 : Known true K62 := extend_ok (m:=62) V75 low62 (by decide +kernel)
def g93Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe1ff00ff87f87ffc0,0x7fff8fffd8b95000f0ff])),(BitVec.ofNat 152 (word80 [0x1440a0a05101100285,0x5012008488941111111]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1ffff0007ff87fff,0x807ff1fc2b1e600f0f00])),(BitVec.ofNat 152 (word80 [0x5882c0c1620a010b06,0x160a0411291e43333333]))),((BitVec.ofNat 152 (word80 [0x1fffffff80007fff,0xff8001ff941fb0f0000f])),(BitVec.ofNat 152 (word80 [0x610b0505802c222c08,0x182c48a01416b6666666]))),((BitVec.ofNat 152 (word80 [0xffe000000000007fff,0xfffffe000be4bf000ff0])),(BitVec.ofNat 152 (word80 [0x800c06060430443010,0x203000c20260b4444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x6442cffff000])),(BitVec.ofNat 152 (word80 [0x1008080040004020,0x40400100000008888888]))),(0x0,0x0),(0x0,0x0)]
def g93C : List ColumnInfo := [(1,0,92,0,5),(4,0,89,0,5),(8,0,85,0,5),(16,0,77,0,5)]
def g93A : List (List Nat) := [[],[64,50]]
def g93D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x4e09f
def g93L : Nat → Packing
  | 6 => (1,0,2,0,0,0,0,g93D6)
  | _ => emptyPacking
def g93I (_ _ : Nat) : Option (Nat × Nat) := none
def g93 : Forest := ⟨93,6,fun i => g93Y[i]?.getD (0,0),g93C,g93A,g93L,g93I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g93P6_0 : block g93 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g93B6 : block g93 6 0 1=true := g93P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g93T : checkedTables g93 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g93 0 0 0 = true)
  · exact (rfl : block g93 1 0 0 = true)
  · exact (rfl : block g93 2 0 0 = true)
  · exact (rfl : block g93 3 0 0 = true)
  · exact (rfl : block g93 4 0 0 = true)
  · exact (rfl : block g93 5 0 0 = true)
  · exact g93B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g93G : graphValid g93 (boundsBefore K62) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low93 : Lower true (varsX 93) (graphGoal 93) 7 := lower_forest (g:=g93) (i:=0) (hints:=1027) (before_sound K62 V62) g93G g93T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K93 := extendKnown K62 7 [(94,[16]),(110,[80,16,33,50,67]),(118,[32,16,83]),(122,[48,16,66,81,33]),(124,[32,16,49,65,81])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V93 : Known true K93 := extend_ok (m:=93) V62 low93 (by decide +kernel)
def g126Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xe007ffffe1ffff9164,0xdc16e000000fc0000fff])),(BitVec.ofNat 152 (word80 [0x44510a204404101144,0xcc00e249249249249249]))),((BitVec.ofNat 152 (word80 [0xfff800fffe1ff8318b,0x3c89500003f000fff000])),(BitVec.ofNat 152 (word80 [0x80602c028040213083,0x3c0140c30c30c30c30c3]))),((BitVec.ofNat 152 (word80 [0xffffff00001fffda3d,0x31312000fc003f00003f])),(BitVec.ofNat 152 (word80 [0x80300b0881400a39,0x31110186186186186186]))),((BitVec.ofNat 152 (word80 [0xffffffffffe000462a,0x8b87903f00000003ffc0])),(BitVec.ofNat 152 (word80 [0x902404c0009824628,0x3861514514514514514]))),((BitVec.ofNat 152 (word80 [0x4984,0x67ec8fc000003ffc0000])),(BitVec.ofNat 152 (word80 [0xe038070110e044104,0x42ec8618618618618618]))),((BitVec.ofNat 152 (word80 [0x2651,0x42404fffffffc0000000])),(BitVec.ofNat 152 (word80 [0x100400800010000000,0x820820820820820]))),(0x0,0x0),(0x0,0x0)]
def g126C : List ColumnInfo := [(2,0,124,0,7),(4,0,122,0,7),(8,0,118,0,7),(16,0,110,0,7),(32,0,94,0,7),(64,0,62,0,7),(6,0,120,0,5),(10,0,116,0,5),(12,0,114,0,5),(18,0,108,0,5),(20,0,106,0,5),(24,0,102,0,5),(34,0,92,0,5),(36,0,90,0,5),(40,0,86,0,5),(48,0,78,0,5),(22,0,104,0,4),(26,0,100,0,4),(42,0,84,0,4),(44,0,82,0,4),(52,0,74,0,4),(66,0,60,0,4),(68,0,58,0,4),(72,0,54,0,4),(80,0,46,0,4),(96,0,30,0,4)]
def g126A : List (List Nat) := [[],[82,67],[33,83],[33,49,65,81],[49,84],[49,66,81,33],[65,50],[65,82,49,50],[81,33,50,67],[81,66]]
def g126D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x30d095539259171d49,0x10c7060f915c87254110])
def g126D5 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (word80 [0x5084293f,0x28c16e6b2a2149c9460b,0x7359510a6ac8905b9aca,0x8842fe5182dcd6544313,0xf09b9ae4b2a2189c84dc,0xd725951086f4c0e6b92c,0xa88627e10735c9654431,0xb0e7c02e4b2a210ef985,0xc8725951086ecbf06b2c,0xc48841fe61751d562443,0x15ee9c12c8b12210df93,0x61d64d4910936caf04b2,0x6a48862b5d3825935244,0x21bf26c3ac7a92214e79,0x259171d4910a75c92c8b,0x86a488627e13835d9524,0x4313f0841aeca9221877,0x85e057654910c3dc2f00,0xbb2a48863620f805d952,0x4421bf26c36e8a92214b,0x591dd36454910c57ba30,0x5b22a48842fe5187d8d5,0x24421f730bb0e0a92218,0xb97661070549108f9cc2,0xe2382a48866c611711c1,0x524433a306b88e0a9221,0xdf9361d6590910956c9,0x708b2c84885a3e4d65d0,0xa4244296f28b2ae32122,0x145f93619751091086fc,0x9b0eb28848843765f835,0x94424430baebc1aca212,0x2186d75e09651091086f,0xcc2cab98848852ee5165,0x5c0424429b726b2ae021,0x2214eb92595701091085,0xfca30eb2a648841fe558,0x759132442ae32b40ee8a,0x82215e192a077454110b,0x34c910ab22a088696d8d,0x82d4d5044339306b90e4,0xa82215e3915c87254110,0xb2cc990ab12a088696e0,0xf5358950442cd325a9ac,0x4a82216c9931c9625411,0xb35c92c9a92a0886966,0xd63d4950442cd325b22,0xa4a8221a5b83d8d52541,0x10b34c96c6a92a0885ca,0x6507254950442e932639,0x2a4a8221761911c95254,0x110ba4c9cc4a92a08859,0xae4d62549504434d706b,0x12a4a8221a698654a425,0x4110db0a9303212a0886,0x9a619528c9504436c2a4,0xc0c64a8221a598654d32,0x54110d34c32a4992a088,0x792d8d524c950442bc12,0x4ba6e2a8221b61825487,0x154110db0c12a528aa08,0x879858952945504433a7,0x7b9aa2a8221d537354d,0x5154110f28b1aa6a8aa0,0x886d8e095254550443cc,0x2c4a92a2a822186f85dc,0x9625411086ecbf06b2e8,0x8874555173547404423,0xe32fc0aa920221c69755,0x895290110cb9c3aa8a8c,0x808847c65f8254640443,0x1b10fc1acaa0221a9b84,0x20d6550110bc8c9908a8,0xa80885e8648845454044,0x2e632b2a2a2a02219d38,0x3dcd5150110b98ca6a6a,0x8a80886cc55382545404,0x43c62a9b12a2a02211f3,0x985d62150110d98c2aa9,0x10a80887585d55248540,0x443e42a8a9242a0221f8,0x1434c92150110c6dc3f0,0x6b2c60884f4e4d81d523,0x4427a726c0ea518221d,0x3174551518c110ce8baf,0x6a8c60884f4e4d85486,0x30443ac2eaa924318221,0xe5391595534c110e2cb2,0xae8a9a60885d464f5454,0x530443a62e8aa2a29822,0x1d517454d514c110f28b,0x2aa690a60886f0e15324,0x85304437830a99242982,0x21dc1754c9214c110f60,0xb2a6490a60887705d132,0x485304421f32fc32a790,0x2215e39760552c8110cf,0x1c3b02a964088674e0d7,0x354720443aa2e6a9aa39,0x221bc3834c951c8110f,0xa0a9a64a8e4088758549,0x71543204421bf26c3aca,0x90221c69765495048110]) else (word80 [0x70c1000c040c04,0,0,0,0x141000028004002060,0x40504001410000000000,0x4104000000010,0x410881002b8204881906,0x14000090410002001000,0x1640422404202,0xc18196408901100002e0,0x2020000004001000b516,0x8ace596b2162ac257eaf,0x15cab6566ac156aaa54e,0xa9150a9e536a614aa925,0x1ea3144a86506a013ea7,0xa4ee9d138a6e4d69a132,0xa624be9712ca564a6941,0x26a4a48e91120a3e4768,0xe11aa3245e8b114a2644,0x68810ea1a42e85108a0e,0x41682102a023fe7f0fc9,0xf63e67c0f69ea3ce790f,0x9de3b6760ea9d239e73,0xe21c13726c4d71ab350,0x694d119f338664cb1933,0x20634c5187308604bf17,0xb2f05d4b916f2d85a4b3,0x1632c0574ad1572a8544,0xa714b290514a113f2784,0xe49b12e2564a09291d23,0x445c879072083f07c8f6,0x1e63c0768ea1ce390708,0xde1b634c680cd19431c6,0x20bc1682c44a89211e23,0x420810fc1d8398700da,0x1a8338640c2164260440,0x5a0a81381a02e0500880,0xe00c00c00217f28c16e6,0xb0ea18cd73e056218950,0x967c9b03b14a4a84cee5,0x181dc1525436c324c08e,0xa92a136992604705495,0x8ddca303b82a4a852e6,0x50805cb6154295f28c32,0xe530aa14cf9361972985,0x50cb4c2b00b94c2a8437,0x66264dcd6154299f24b2,0x6e6b0aa14cf925907358,0x55086fcc6e6312c2a862,0x7a13731896154313b09b,0x98c4b0aa1569905c9521,0x8550c6bc3f06b08c2a84,0x37e4d87d8a515431d72c,0xc06e4aa4411e990e0974,0xd4e20a57c92e8b26a710,0x43de4584dd9538821bf2,0x6c3ea8b0c411e990e097,0x4d4620a57c92e8b26a31,0x437e4d86dd151883552,0xc9c12a8a84418f371602,0x715952087bcc2e238aca,0x9042fe5186dcd5148217,0xf28c3acb18a4166991d8,0xd5254120da5c1aa6a92a,0x9057264c725c5504836,0x9706a92e2a8241a69865,0x4a5154120d34c32a518a,0xa09061b597825d353082,0x95f24ba2c9a98414cf92,0x5d163d4c2087bc8b09bb,0x2a61052de45875915308,0x3172c8c06e6aa4214b79,0x161d6454e10a5cc86e8b,0x22a70862e59180dc5528,0x421bf26c36e8a8c2149f,0x9361d6454610a57c930e,0xb22a30868d6158159151,0x843172c8c06e4a8c214b,0xb905d56450610b1bcb2a,0x8a8a830858d659545454,0x1842c772ac0ac8a84216,0xab925d16454210f0cc9a,0xc8a9aa1086a6593835c5]))
def g126H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x385
def g126D6 (j : Nat) : Nat := if 11 ≤ j then 0 else (if j<5 then (if j<2 then (if j<1 then (word80 [0x17554630,0x4437c5d1518c110f7354,0x54630443dc551518c110,0xfd38354630442fce0951,0x8c110bf38548630442fc,0x615218c110df17548630,0x443bc595218c110fe152,0x486304427ee11754c110,0xddb835d5304437ce0575,0x4c110edb8359530443bc,0xe05654c1109fb855d130,0x4433e595744c110df381,0x5d1304427e61f544c110,0xaf986d5130442f660f54,0x4c110bf181d51304427e,0x61d544c110db97455130,0x442fce05544c110ed965,0x54d30443765d1534c110,0xbdb8254d30443f460553,0x4c1109f987d4930442be,0x61b524c110bd983d4930,0x442fc607524c1109fb87,0x54930443765d5324c110,0xed9654c930443765d132,0x4c110df175545304437c,0x5d1514c110f735454530,0x443dc551514c110fd153,0x54530442fce09514c110,0xfd13254530442fce1521,0x4c110bf185485304437c,0x5d5214c110ef16548530,0x4437c5d1214c110fd153,0x48530443f8549214c110,0xfe142485304427ee0d75,0xc8110df1815d7204427e,0x61e65c8110be98299720,0x4427ee1d65c8110bdb83,0x59720442fae0965c8110,0x9f987d4f20442fa60b53,0xc8110bf181d4f204427e,0x61d53c8110afb8654f20,0x443765cd53c8110deb87,0x54b20442fae0d52c8110,0xde97354b20443f860552,0xc8110be9854cb204437a,0x5d532c8110fc9534cb20,0x4437c5d551c8110bf383,0x547204437c5cd51c8110,0xf735354720443dc54d51,0xc8110fe15254720443f8,0x4c951c8110bf1854c720,0x4437c5d531c8110fd153,0x4c720443f854931c8110,0x8ff8759720442b7e0d65,0xc8110aef82597204433d,0x59571c8110de5525c720,0x4427de1d51c81109f587,0x547204435e5d750c8110,0xbe982d4320443da54b50,0xc8110bf181d43204435e,0x5d550c8110f695254320,0x442fce0550c8110df171,0x543204423fe157648110,0x9f7815d5204427ee0175,0x481108fd8759520442b7,0xe0d6548110aef8259520,0x4433d5d95148110cf976,0x54120443da5495048110,0xdf1815d4204437c5d551,0x81108df835c7625423b,0xe1d6218950ccd7358862,0x542ce6107054950b5983,0x1c152542dc6047054950,0x8f787584615432b59372,0x552209e980dc95488237,0xe0d7654620e596354d50,0x882da60b5354120bc983,0x1c950482da6165254120,0xb6b83549504839ad8d52,0x54120e6952d85504831e,0x5977054c20cb964dc153,0x833658f7054c20cb964,0x5c3548432e59170d4e10,0xcb9645c3528432e59170,0xd4610e3964d4d508438e,0x5915354210e596354d50,0x8438e5935254210e3964,0x549508439a5895254210,0xe596554d308429761763,0xd4d10cdb635c35344237,0xe0d76d49108df835d952,0x443acd076454110e5b63,0xd4d504439658d5354110,0xe69625495044237e0d76,0x541109f38754640443cc,0x5515150110bd38354630,0x44396595534c110f5153,0x54530443f04c9214c110,0xd71815d4204427ce1d51,0x8110d7175544204436c,0x5d15108110dd17354420,0x443785d52108110d6175,0x48420443705cd2108110]) else (word80 [0x29095044,0x2fc6064254110af98650,0x950443da54942541109f,0xa87109504427e61c4254,0x110af98610950442de61,0x44254110bd9831095044,0x2fc6044254110af9868c,0x950442de6163254110f6,0x9528c950442fc6063254,0x110af9864c950442de61,0x53254110edb634c95044,0x3d654d3254110f69524c,0x9504437c5d37154110bf,0x183dc5504437c5cf7154,0x110f7153dc550442fc60,0xb7154110df272dc55044,0x3dc54b7154110bdb835c,0x550442fc6087154110f7,0x1521c5504437cdd25154,0x110ef16494550442fc60,0xa5154110ef1629455044,0x3dc54a5154110df37354,0x550443bcd8d5154110ef,0x16354550443dc54d5154,0x110bf38254550443bcd8,0x95154110ef1625455044,0x3dc5495154110cdf835d,0x9504423fe097654110ad,0xf83595504429fe156454,0x110a7f85589504433bdc,0x96254110e6d625495044,0x27d60b71541108ff8759,0x7404431f5d565d0110ab,0xf8459740442b7e0d65d0,0x110cdd655cf404436755,0x173d0110cf5655c74044,0x36d55171d01109f78754,0x7404427d61d51d0110d7,0x57554740443cd55151d0,0x110dd573547404435e5d,0x550d0110bbb845434044,0x3765cd50d0110df17154,0x3404437c6057590110cf,0xb8759640443b6e0d6590,0x110afb8259640442be61,0xb5490110d7975d524044,0x2fc6075490110d797555,0x240442fce055490110af,0xb8558a404433e5d56290,0x1109f987d4a40442be61,0xb5290110d7975d4a4044,0x2fc60752901109fb8754,0xa40442be6195290110d7,0x97554a40443ba5895290,0x110df17554640443dcd5,0x15190110f71545464044,0x2fce095190110ef16254,0x640442be60b6550110bb,0x984995404433e21d6550,0x110ebb8459540443ae21,0x16550110edb835954044,0x3b620d6550110afb8259,0x540442bee056550110ef,0x38159540442eee116550,0x110bdb8359540442be61,0x76250110cf975d894044,0x2eee1162501109f987d4,0x940442be61b5250110d7,0x975d4940442ee6135250,0x110bf181d49404427ee1,0xd5250110d79755494044,0x27e61f5150110bb984d4,0x540442fc6165150110df,0x375945404437c5d65150,0x110df375545404437c5d,0x55150110fb3845454044,0x3ec2115150110f735454,0x540443ec9515150110fb,0x15454540442fce0d5150,0x110df37354540443dcd4,0xd5150110f71535454044,0x2fce095150110ef36254,0x540442eee115150110f3,0x95454540442fc6162150,0x110df17588540443bc59,0x62150110fb1548854044,0x37c5d52150110ef36548,0x540443bc5952150110fe,0x15248540443f84c92150,0x110abf8459540442b7e0,0xd6550110f35545454044,0x2fc6075050110af98654,0x140442fce0550501109f,0xb845d6304433ee1d658c,0x110edb83596304433e59,0x5748c1109f987d523044,0x2be61b548c110bf181d5,0x2304427e61d548c110db,0x97455230442fce05548c,0x1109f987d4a30442be61,0xb528c110d7975d4a3044,0x2fc607528c1109fb8754,0xa304435e5d5528c110df])) else (if j<3 then (word80 [0xc1524437,0xc5c77054910cf9761c15,0x2442ee6107054910bd98,0x31c1524437c5c4705491,0x8ff855da424427ee017,0x5909108fd87d96424423,0xfe1d65909108fd875964,0x2442afe116590910adf8,0x3596424433b5d9529091,0xeaf65d0a42443ab5974,0x290910cf7655c6424433,0xd5957190910de5525c64,0x24423fe1975509109fb8,0x5d5424423f61f655091,0x8ff8759542442b7e0d6,0x5509108fd87d8d42443c,0xb55152509108ff855d84,0x24431fa197510910c7d8,0x65d4424435e601751091,0x8fd87d94424431f5d76,0x5109108ff87594424423,0xf61d6510910c7d755944,0x2442b7e0d6510910aef8,0x25944244337d95731091,0xcdd655cc424433ed957,0x10910cf9655c0424423,0xfe15768c9109fb805d63,0x24423fe1d658c9108fd8,0x759632442b7e0d658c91,0xced7654a32442fae015,0x28c910cf5655c6324437,0x9549718c9108ff855d93,0x24423fe11764c910cfb8,0x5d9324423fe1d654c91,0x8fd8759532442b7e0d6,0x54c9108ff87591324423,0xf61d644c910aef825913,0x24427e617704c9109f98,0x4dc1324433e593704c91,0xa7f85593504429fe156,0x2d4110ced7258b504433,0xd59171d41109f7825c75,0x4433d58971d4110cfb8,0x7592504436e5d1549411,0xbf381552504433ee1d6,0x2941109f983dd1504437,0xca077454110df181dd15,0x442fc6077454110dbb7,0x49d150442f660e745411,0xbf1819d150442fae097,0x454110be8825d150442f,0xce057454110af982d915,0x442de6166454110bd98,0x3991504439ee15645411,0xe788559150442bee096,0x454110b7b8559150442b,0xe61a5454110dbb749515,0x4436edd15454110bf38,0x1551504427e613735411,0xbf3815cd50442be6136,0x354110edb73d8d50442b,0xe60b6354110b7982d4d5,0x443d6dcd5354110b7b8,0x254d50443dc605535411,0xddb7354d50443b658d5,0x3541109fa87d0d504427,0xe61f4354110af986d0d5,0x4427ea1d4354110ddb7,0x350d50443b6d8d435411,0xbf38150d50442fc6067,0x254110bf3815c950442e,0xea107254110bb9841c95,0x442f660c7254110de97,0x21c950442fc604725411,0xaf984d89504433edd36,0x254110b798598950442f,0x660e6254110e7b855895,0x4439e2156254110afb8,0x4589504433edd1625411,0xafb83589504439ed4d6,0x254110e795358950443b,0xadc96254110ee8725895,0x442dee156254110d7b7,0x4d49504439ed93525411,0xe7964d4950442de60f5,0x254110e7b63d49504439,0xe58f5254110e7b62d495,0x4439e58b5254110af98,0x694950442de616525411,0xee96294950442fc6065,0x254110d7b74549504439,0xed915254110e79645495,0x442dee0d5254110e7b6,0x3549504439e58d525411,0xf6b7254950443da1c95,0x254110e7b6254950443d,0xa9895254110f69625495,0x443dca055254110f718,0x154950443ba589525411,0x9fa87d09504427e61f4,0x254110af986d0950442b,0xe61a4254110b79859095,0x443da54a4254110fab4]) else (if j<4 then (word80 [0x50843bc5,0x855154210eb964505508,0x433ee19754c2109fb845,0xd5308427e61f544c210a,0xf986d5130842f660f544,0xc210ed96554d308423fe,0x1172d9510cdf82dcd654,0x4337a0b7359510cdd82d,0xcd654433720b7359510c,0xdf80dcd6544337603735,0x95108fd82dcd65443b6e,0x37359510afb805cd654,0x423f61372595108fd83d,0xc96544337dcf7259510c,0xdc73dc965442b760e725,0x9510cdf739c9654433bd,0xca7259510af5819c9654,0x42be6027259510abf845,0xc965442af2117259510a,0xdf835c96544337dcd725,0x9510cdc735c965442bde,0x57259510afb805c9654,0x4337dcc7259510ced721,0xc965442be6137059510a,0xf983dc165443b6dcf705,0x9510ed873dc165443bcd,0xc77059510cdf73dc1654,0x4376e037359510ddb73d,0xc1654437cdc77059510c,0xdf835d7634423fe0975d,0x8d108ff855cb634423fe,0x1172d8d10cdf835db534,0x423fe0976d4d10e5f835,0x975344337d8d72d4d109,0xfb805cb534427ee1170d,0x4d108fd82dd95344337e,0xd7654d108ff825d9534,0x433ee017654d10e5f835,0x95534439ee016554d10a,0xdf83595534423f61b725,0x4d109f581dc9534427e6,0x37254d10df1715c1534,0x423fe1175d89108ff855,0xd3624431f5d56598910a,0xdf8359662442bbe09659,0x8910cdd655ce624423f6,0xf7558910c7f759d5624,0x42bd6067558910adf835,0xd562442bde057558910c,0x7d751d562442b760c755,0x89108fd85dcd624423f6,0x137358910c7f75995624,0x42bb60a6558910c7f755,0x9562442b7e0d6558910a,0xef8259562442bbe09645,0x89108ff845db524423fe,0xd76d4910cdf835db524,0x433720d76d49109df835,0xdb524427de0574d49108,0xfd87d93524423fe1d64d,0x49108fd87593524432f5,0xd164d4910aef82593524,0x423f61f63d49108fd875,0x8f52443375cd63d4910a,0x7d85d8b524433dd9171d,0x4910cf5645c7524427de,0xd71d4910cf7635c7524,0x433d58d71d4910cf7625,0xc7524427ee1170d4910c,0xfb645c3524433e59170d,0x49109fb835c3524433ed,0x8d70d4910cf9635c3524,0x433ed8970d4910aed82d,0x9652442b7e0d6594910a,0xef82596524433dd95719,0x4910cf5655c6524423f6,0x1376549108fd83dd9524,0x423f6037654910c7f855,0xd9524423fe0d7654910c,0xdf835d9524433720d765,0x49108ff815d9524433de,0x57654910cfb805d9524,0x426fe1176549109df835,0xd952442afe117654910a,0xdf835d952442bb60b655,0x4910adf8359552442bbe,0x965549108fd86dd1524,0x427d60774549108fd87d,0x91524432fdd36454910a,0xed82d91524423fe1d645,0x4910b7980d51524423f6,0x1b73549109f581dcd524,0x423f61f6354910cdf73d,0x8d52442bb60b6354910a,0x7d85d8952442f360e625,0x49109f980dc5524433ea,0x1b7054910cfb65dc1524,0x433e59770549109f984d,0xc1524427e60f7054910c,0xfb62dc1524437ca07705,0x4910df181dc1524427d6,0x77054910cfa76dc1524,0x433e5db7054910df271d]) else (word80 [0x483da548,0x7154120eeb72d8550483,0xba54b6154120b7985985,0x50483da54a6154120b7b,0x8558550483da54961541,0x20af98694550483da54a,0x5154120f695254550482,0xbe61a4154120af9868c5,0x50483da54a3154120f59,0x534c550483da54931541,0x20f6b8054950483da601,0x5254120a7d84dcd65082,0x9fe117359420e7b805cd,0x650823f6137359420add,0x849d563082b7e117558c,0x20edb805d563082b7e15,0x7458c20cdd755d163083,0x1f59574d4c209ef825d3,0x530832f61d64d4c208fd,0x87593530832f5d164d4c,0x20cdd7458f530823f613,0x7654c208ff845d953082,0x3f61b7454c20c7d65dd1,0x530832fa1d6454c20cbd,0x8759153083a760d6454c,0x20cbf745915308337dd1,0x6354c20cf986dc153083,0x3e5977054c20cf964dc1,0x530833e5db7054c20e79,0x65dc153083ae5937054c,0x20ed963dc153082bd613,0x5358420af78454d61082,0x3f60f74596108fd84dcd,0x65842b7e0d7159610abd,0x839d564842af60675592,0x10abf835d564842afe05,0x7559210abf855cd64843,0x2f5d57359210abf855c5,0x648432f5d57159210cbd,0x645cf548432f59171d52,0x108fd83dd9548423fe0d,0x76552108fd86dcd54843,0x2f59373552109f980dcd,0x548432f59371552109f9,0x80dc5548423f61f5458e,0x10add83d5163842be603,0x5458e10cbd8759353842,0x3f61d64d4e10cbd74593,0x538433e59170d4e108fd,0x84dd9538423fe117654e,0x108fd86dd1538427e603,0x7454e10cbe8759153843,0x2f61d6454e10e9d83591,0x538432fdd16454e10c7d,0x655c7528432f59171d4a,0x10c7d65dc5528432f593,0x7154a10ced62dc552842,0x7e6037154a10cf986dc1,0x528433e5977054a10cf9,0x76dc1528439e5977054a,0x10ee962dc1528423f61f,0x5258610af581d4961842,0xbe6035258610cbd87593,0x518438f61564d4610cbd,0x74593518429f61954d46,0x10e3d64553518431f595,0x72d4610cbd645cb51842,0x7ee0172d4610ced7258b,0x518433e59170d4610cf9,0x625c3518429fe1165546,0x108fd86dd1518432fa1d,0x6454610cbd8759151843,0x8fa156454610e3d85591,0x51843ad6056454610cbf,0x74591518429f61b54546,0x10e3d64d51518429fe19,0x5454610a7d8655151843,0x8f59154546108fd86dc9,0x518431f5977254610cbd,0x64dc9518427e60372546,0x109f984dc1518427ee01,0x7550610cbd7559141842,0xafe195450610abd86551,0x418439d5955150610eb5,0x6454541843cd55151506,0x10bf38054541842be613,0x7654210af983dd950842,0xbe60b76542109f983dd1,0x50842bee197454210beb,0x825d150843ae61564542,0x10eb98359150843ae605,0x6454210eb97459150843,0xae59154542109f984dcd,0x50842bee197354210eb9,0x645cd508439e59353542,0x10e7b7654d508439e591,0x5354210eb96454d50843,0xb658d5354210afb865c9,0x50843ae5917254210e79,0x61d49508439edd952542,0x10eb96454950843ba589,0x5254210eb9645c550842,0xf6e0d7154210eb964545])))) else (if j<8 then (if j<6 then (word80 [0x35e54b70,0x545508fd83dd1658823f,0x6077459620aef825d165,0x8823f61373596208fd84,0xdc565882b7e0d7159620,0x8fd83dd9548823f60776,0x552208ff835d9548833b,0xe0976552208ff815d954,0x8823f61b7355220cbd64,0xdcd548827e6037355220,0xced86dc9548833b59772,0x552209ed81dc9548837a,0x6037255220ced76dc954,0x883ab5937255220be980,0xdc9548823f61b7155220,0x9f980dc5548837adc970,0x552208fd87d5163882b7,0x60f5458e20af980d5163,0x882bbe095458e209ef82,0x5d3538823f61d64d4e20,0xcbd74593538833e59170,0xd4e208fd84dd9538823f,0xe117654e208fd86dd153,0x8823f61b7154a208fd87,0xd5161882bd6075458620,0xaf980d5161882bde0554,0x58620af581d4961882be,0x6035258620afb8054961,0x8827be0974d46208fd87,0x593518832f5d164d4620,0xe3d64553518823f61d62,0xd4620cf9645c3518833e,0x58970d46208fd84dd951,0x8823fe117654620cdf83,0x5d951882b7e0d7654620,0x8fd86dd1518832fdd164,0x54620e3d64551518827e,0x6037254620e775458551,0x8839d5516154620cf772,0x58551882be6137654220,0xaf983dd950882be60776,0x54220afb865d150882fa,0xe097454220eb96455150,0x882fae095454220afb86,0x5cd508839e5935354220,0xe7b7654d508839e59153,0x54220ed96354d50883ba,0x5895254220afb865c550,0x8833edd97154220bdb83,0x5c5508833edd16154220,0xe7b52585508839e54961,0x54220ef161545508823f,0x61373595208fd81dcd65,0x482bbe097359520afb80,0x5cd654823f60f7159520,0xcf7719c565482be60271,0x59520adf835c565482be,0xe017159520cf5711c565,0x482be6137059520eeb72,0xdc1654833edc77059520,0xdeb72dc1654823fe0575,0xd8d208ff855c7634823f,0xe1176d4d208ff815db53,0x4827ee1170d4d208fd84,0xdd9534823f6077654d20,0xadf83595534823f61b74,0x54d209ed82dd1534823f,0x61b7154d209ed82dc553,0x4831f5d56598520af781,0x596614831fdd66558520,0xc7f75595614823fe0d76,0xd45208fd87d8f514829f,0x61761d45209fb845c351,0x4833ed9170d4520cfb63,0x5c3514835e54d70d4520,0xcfb615c351482bd60765,0x94520af781596514823f,0x60f76545209df835d951,0x482b7e0d7654520af581,0xd9551482bde056554520,0x8fd86dcd514823f61f63,0x54520cdf73d8d51482bd,0x6076354520a7d85d8551,0x4827b60b70545208ff85,0x5da314823fe1d658c520,0x8fd8759631482b7e0d65,0x8c520cf576546314823f,0xe1d654c520beb825d150,0x482be6076454120dbb74,0x55150482fae097354120,0xaf981d8d50483d6dcd53,0x54120f698254d504837a,0x5d37254120be983dc950,0x483da54f7254120f6887,0x54950483dae0d5254120,0xf698354950483dadcd52,0x54120f697354950482fa,0xe0d5254120eeb6354950,0x483da54d5254120f6952,0xdc550482fa60a7154120,0xf69529c550482f6e0d71,0x54120beb825c5504837a,0x1c97154120f69525c550]) else (if j<7 then (word80 [0x26589872,0x5e097225b0954253893f,0x24c092a249090c23f48e,0xe23a08e2234c8bb22b08,0x8b21f087621c0861216c,0x84c20f483720a0810200,0x47e91f8c7cb1ea87a41e,0x3077d1ddc7681d647531,0xd347471ce07321cb071d,0x1c387081be46e11b486c,0x31ad06ae1aa06a21a4c6,0x8419f867819a46631974,0x657194464b191462d187,0x861818005f117ac5e517,0x585d017045bb16b05a61,0x65c58815c056a156c54c,0x14f4525145850714044f,0x213444b0123c46e117c4,0x50110443b10684020fa8,0x3c90ee83900dbc3570cf,0xc3300c843120c0c2eb0b,0x4c2b20a4427909602370,0x87c21008041f207b01d4,0x6f01a405e8174057013,0x2048c10b03a80c002a00,0x9001e006001200300060,0x8fd83dd162d423f60,0x77458b508fd84dcd62d4,0x23f6077358b50afb805c,0xd62d423f6137158b508f,0xd83dc562d42bb60a7158,0xb50af9809c562d42afe1,0x17158b508fd83dd161d4,0x23f60b7458750af5819d,0x161d423f61373587508f,0xd82dcd61d423f6137258,0x7508fd83dc961d42b760,0xe7258750af5819c961d4,0x2afe117258750abc845c,0x961d42b7e0d70587508f,0xf835d3625423fe0574d8,0x9508ff845cf625423fe0,0x573d89508ff845c76254,0x23fe0d71d8950cdf835c,0x7625433720d71d8950ad,0xf835c76254277e0d71d8,0x950cef625c6625433be1,0xd6218950aef815886254,0x37c60171189509f9805c,0x462542bb6076294950ce,0xf625c652542dbe096354,0x950b7984dc152542de60,0xf7054950f6b62dc15254,0x2de6077054950b7a861c,0x152542de60470549509f,0x984dc1525427e60f7054,0x9509f981dc1525429f61,0x674d8550add839d36154,0x2be60274d85508ff835d,0x3615423fe0974d85508f,0xf845cf615423fe0973d8,0x5508ff845cb615423fe0,0xd72d8550cfb805cb6154,0x33e20172d8550afb805c,0xb615423f61e52d8550af,0xb8058b615433b6197298,0x550d6d855ca615433bd9,0x17298550de9805ca6154,0x2bde05629855097d87d4,0xa615435b5cb5298550d7,0x970d4a615435b5c95298,0x550af582d86615439d54,0xb6198550cbf749916154,0x2b760e6458550cdf64dc,0xd61543379937358550cd,0xd64dcd6154376e037358,0x550cdf641cd615433759,0x7358550d5f73d4d6154,0x357dcd5358550e5f6354,0xd6154337dcf6258550cd,0xf73989615433bdca6258,0x550cdf73589615423fa1,0xc6258550abe841896154,0x2af6106258550add8318,0x96154337dcc625855097,0xe87d496154357dcf5258,0x550d5f73549615435bdc,0x95258550ddb73dc16154,0x3761cf70585509f9805d,0x615423fe1d6418550ae,0xf82590615427e6017218,0x5508ff87588615435b5c,0x95218550cf7875846154,0x3b5e0d6118550cf57258,0x4615423f61f64945508f,0xd87d8a515433b5cb6294,0x550af584d8651542bd60,0xb6194550e7552d865154,0x33ed917094550d79525c,0x25154337dcf6354550e5,0xf6354d515427e6137054,0x5509f983dc1515435e54,0xf70545509f982dc15154]) else (word80 [0x2619984e,0x60497fa5f897a65e3975,0x25c596da5a7968659b96,0x32586960257a95d256e9,0x57e559952a54494b2526,0x943a50893e64e1934a4c,0xc931a4c092c64a292724,0x96921e48191ee475919a,0x457912244290ce424907,0xa418904a40c901a3f78f,0xc63e28f723c48eb239d8,0xe3a3888de63738d92355,0x8d1a3378cc63228c7230,0xd8bfa2e68b3a2c88ae62,0xaa8a6e28c8a1a28089ea,0x27489ba268898a25c895,0xa247890623b88b221d88,0x3a20887e61f387921d58,0x73e1c986ea1ab869618d,0x85fa16f8582151850a13,0xc84b61278486112840e0,0xf483ba0df83420c182ca,0xac829a0a0826a094821,0x607f819e058814a04380,0xf602e8035ffe7fbdfe07,0xf45fc27ea9fa47e79f8f,0x7e25f837dd1f6e7da1f5,0x97d4df447cf9f387cc9f,0x237c75f0e7bfdef97ba9,0xedb7b55ecf7b01eba7ad,0x1ea57a7de997a29e7b79,0xd5e6f79a5e5a792de457,0x8d9e3078a9e1b7831dfd,0x77b9ddf7765dd37711db,0xe76bdda07645d8b75cdd,0x6d759dd587525d4374d1,0xd25747dd107405cfb73d,0x5cef73a5cda7351cc572,0xd9ca77285c9b7231c867,0x201c7a71adc5c7159c47,0x70e1c32708dc1d705dbf,0xf6fc1bea6f91bde6f3db,0xc06ee9ba26e71b846dd5,0xb666d5db3f6ce5b2a6c9,0x1b1e6c3db096c0dafd6b,0xddae86b89aca6b11abe6,0xabdaa96a8da9d6a5da7f,0x69e5a736949a3a68ada1,0xc68119e367099a1666d9,0x95661998065a1962654d,0x93b64b191d645d91163e,0x58f363b58e763618d263,0xd8b46295896621d8816,0x1c9863615184560d9827,0x60618095fe97eb5f957d,0xf5f417ca5eed7ac5e997,0x975e457825dcd76d5d9d,0x7615d497435cf572e5ca,0x17195c4d70d5c1d6f85b,0xc96e35b516ce5b216b95,0xacd6a45a5567d5995656,0x591d63858c962c585160,0x557fd5f057855c9570d5,0xb4569559f566558a55ed,0x56c55995605569554553,0x953f54c152a549151554,0x1950053c54eb53954d65,0x31d4b852a549a5251485,0x51d947051a9464515544,0xf510143150654014f813,0xd14f093b34e913954e19,0x3804dc536b4d7134d4cf,0x93264c5d2ff4bc12d84b,0x252ba4ad12a54a592874,0x9bd269498d25d4939248,0x48e522a4891215481920,0x47e91eb47711cd46f91,0xaf46a519a462d16a456d,0x14c44f51254459110442,0x90fb43b10dd43150b642,0x9d098422507a41ad0654,0x159047410503240b101d,0x40390083fc0fe13f48fc,0x33ed0fa53e7cf903e28f,0x7b3d8cf5d3d5cf513d08,0xf333cb4f1e3c3cef73ba,0xee23b4cec43ad4eaf3a,0xa4ea33a50e8539fce703,0x984e523930e3d38b8e1f,0x3840e0a37ecdec3774dc,0x536d8da7363cd7735a0d,0x503504d3234b0d143414,0xce43330cbd32b8c9f324,0xc8131ecc7531bcc5731,0x44c4230ccc243054c062,0xfb8bdf2f64bca2eecb88,0x2de4b732d90b552cf4b2,0x52c58b072be0ae92b8ca,0xd42b38abf2ac0aaa2a90,0xa952a3ca892a0ca7429b,0x8a5f2964a4a2910a3528,0xbca202844a0227cc9e42,0x7549cf27009b126ac99c]))) else (if j<9 then (word80 [0x2010411,0x20204218406120401040,0xc080c14182000c100440,0xd0410000182000000010,0xc808041040000201901,0x11028305000804108020,0x4010302003c10002080,0xc10001100420102080c1,0x5200200820304000,0x2088902102c18308902,0x18041000208200241400,0x20190111004241826404,0x4022602122602410c01,0x70202008200041c08200,0x204100083022204004,0x22e04040604100b0410,0x2020c041000000200,0xc301048004012,0x20302000810400002,0x8810000080410200c2,0x814102820703040,0x6068208007042f640386,0x120a8443090542218482,0xa110c200b00160020054,0x20110c0a11082a11080a,0x12088611042e15088484,0xb048221841841041841,0x401090325064a08424a,0x14942210402a110c2015,0x887250884120a84430a,0x84822184420104019283,0x2504009040204c942028,0x402038200c051000b040,0x20c8581806120c085820,0x10602c100c1164088404,0x9840209840209840209,0x84020984020984020984,0x2098402daeb6b4da976,0x9fda67693da3767ed9e3,0x672d9b3666d95f651d90,0xb63cd8b7627d863612d8,0x33606d8035fad7af5e5d,0x77f5d9d72b5c4d6fb5b8,0xd6cb5a3d67758ed5ff57,0xd5ab55bd533534d4975,0x16d41f4f8d3cb4ecd39b,0x4e0d36b4d4d33b4c8d30,0xb4bcd2db4a7d263492d2,0x3347dd1df45fd14344ad,0xef435d0bf429d08f414,0xd03b408d00b3f3cfb73d,0xecf633c0cec7399ce4f3,0x7bcd8f35dcd5f351cd2f,0x333cc93315cc1b2eecba,0x32e2cb4f2c4cad72a6ca,0x5f291ca0b273c9b725ec,0x93f249c90f234c87320d,0xc7fb1efc7831dac72f1b,0xcc69319ec663189c5eb1,0x6bc59715fc567153c537,0x147c507132c4b3126c48,0x311ac42f105c3ff0f9c3,0xcf0edc37b0d8c34b0ccc,0x2f70aec2a3099c24f08d,0xc21f081c1cb06cc17705,0x7c123042c0cf024c07b0,0xfc002ffabfd2feebfa2,0xfd9bf4efcdbf1efb8bea,0x6fa3be52f8ebdfef70bd,0x86f5bbd56f46bcdef31b,0xc8af1cbc36f07bbe2ef2,0xbbb2ee6bb5eed1bb0aeb,0x3bab6e95ba3ee89ba0ee,0x74b996e56b942e41b8ca,0xe2cb89ae17b846e02b7f,0x2df6b79ede1b74adccb7,0x1adc0b6eadb4b6bada8b,0x666d8ab5eed75b59ad57,0xb546d4bb4f2d36b4c2d2,0x1b46ed15b43ed09b40ec,0xf4b396cdfb366cd3b312,0xcb5b29aca0b26ac8bb1f,0x2c6db19ec61b14ac4cb0,0xf6c37b07ec19b04ec04a,0xffabefaf82bd1af0abb3,0xae4ab83adaeb53accab2,0x3ac52afcab92ad5ab1aa,0xb7aaa2a99a9e2a69a96a,0xa4ba916a36a89e9fda7b,0xa9dfa7429c1a6ca9a3a6,0x7698ea5b694ca4f6937a,0x4a2919a42a904a3d68ef,0xa35e8c8a30a8b3a29289,0x5a21a86ea1a2859a14e8,0x4da0b2814a0167ff9fe6,0x7f39fb67de9f3e7c09ee,0xa7b49eba7a89e8a79c9e,0x5a7909e0677b9dd67669,0xd3a73f9ce67339c6e715,0x9c3e7009bea6f49b966d,0xf9b426ca9b126be9abe6,0xa99a6a69499f2676999e,0x658992663a98d262e98a]) else (if j<10 then (word80 [0x60221416,0x106012420c22081410,0xc0442402142c28242070,0xa0818140021608818303,0x8280040a08025040c082,0xc25038802040e08581,0x28205040e08007040a0,0x24006050100030102000,0x1010202040000201910,0x1008100040808100020,0x20402000800002000025,0x800352c002000200000,0x4000800100000000,0x200065041a000,0x88208000040010000001,0x11020000100000000,0x800104001800200000a0,0x41528200040000000200,0x4100000020088101820,0x402080000010000000,0x8022040018002014,0x6a208040820d52840004,0x83010400000080,0x64a08041001a08,0x341000000002a080a504,0x6a9420601c20282220,0x40048200541048325040,0xa080070400a832504440,0x5081206080a08205041a,0x8241000000000000018,0x20800010108020004000,0x820504108020000b0400,0x800f0704100416083c1,0x20004007020010606,0xc0818101820c1810302,0x650400000000802060c0,0x210041002008010042c1,0x58306160400080810002,0x1048240080000008000,0x2c100002820000100000,0x4080000400080000400,0x80000c1000000200003,0x40a0800000504040800,0x5040000a090410082120,0x40a0800014100040c941,0x102030c001000004100,0x2000c10782000010002,0x40000203040,0x800014100000000810,0x1000a080010002080030,0xc0210041000002408901,0x1860108009018261820,0x6040c083244100010400,0x6080000030c1018602,0x800002080000004c241,0x1186020c44c10804,0x80810180820200c0418,0x1286020e4b81c0060000,0xb0406181020002080c04,0x100c1c08200083010400,0x44100080808106820,0x5040608001041a080010,0x201040808001028206,0x6820800018100020e14,0x1030a08185070a080001,0x6040a08005040008200,0x881000a0a9410000a,0x82004018302100285850,0x8401040a08041000408,0x21102061410a82220a,0x8406141028200181040c,0x818100000001000a001,0x9020504092820000,0x50402080010282220400,0x902170400000a8204001,0x80020703052240041791,0x4830282010402081410,0x28200040c08200141090,0x385044401080a088b021,0x60411120420282000404,0x8205040008ae4a10000,0x150400a82150400a834,0x10400100081415102050,0x50008125040a081a0300,0xc0e0814102830003040,0x30400000080010082058,0x400040608041000380,0x41e0800404820800004,0x208300040a29042a282,0x40c081812182010c1,0x2c081a481000000104,0x8608016040c081086100,0x1000208581208200001,0x410782003c121820f04,0x2020604820c1810044,0x9041008204218422048,0x20892441048021088111,0x422082240405100429,0x20324510043121042030,0x22404820904112020000,0x28818100060482083011,0x102c30418410810080c3,0x51808ac10069230c500]) else (word80 [0x1020000000004000,0x80040400082000,0x1000000000408000003,0x40000000e080c5040a0,0x80810030086410c05c20,0xa8216042a081c1000000,0x20800100,0x8200341413001018a,0x8000005001000002008,0xa104043314260020b50,0x84005a80105446100000,0xc02102c105820b068,0xa10080028008581a0034,0x40a08185040a081400,0x42008000041018042a00,0x20104020b00100800d00,0x10ac8420000b0385042c,0x8000000000000040000,0x800000000704000,0x102070400002000000,0x400082000c1000608,0x100000800100000000,0x2000000810002000c10,0x608001908200021040,0x80150400a820014100,0x2a08005040a080090,0x30400000001028202040,0x21104000000800004,0xe080070400000000,0x203040008000040,0x20800000100000820000,0x410082000000010,0x204040000a08001000,0x200004040028200330a1,0x241002a086012102,0x9042a080801050e0a08])))))
def g126H6 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (word80 [0xd30aa121,0x4b6095211e40d5028000,0x83270000a072109,0x10000820000003263105,0xaa0bc631d5054d0a3a12,0x2c4bb1311d09a1046b11,0x735aca03d00000000205,0x2d021103700bae07e601,0xbf002f44cf155209f000,0x389ba0206059000090b,0x521aa077d0a71099c02,0xe9038d510f023a0a6251,0x4c31f6226e21f0000028,0xa0000b06d208b6051a01,0xf6050000040a8f09d000,0x840f0055803e9237d4a,0xd12b840e50b4d07,0x50000000006010000706,0x8f22910b700000000f01,0x1108a002a55120000c00,0x9502c2071f43c0000f32,0x3d065b0841408f015000,0x30803064a21e342c301,0x48049c033102ff013011,0xac0a90000a2090000000,0x12a00008405f032132,0x20000104700001057887,0x50030000044090000415,0x40000644de07cc090a0b,0x800000000e08800ac000,0xc0c1d05b505c0000625,0x90000c00e00000000441,0x60000c034d2228468000,0xf01610a,0xd404f00000000c024502,0x58041e018e012307b209,0x6d0c0040a90400000949,0xb3045d08d00000000d08,0xc000010bf4044a407000,0x444100000000b010644,0x6d058070400005533313,0x90000000020220000d32,0x4500341b4a069b070308,0x60000a4691066d079000,0x30aed0b200000000000,0xa02784bc100,0x80000807890428227000,0xd47581180000427da09,0x20000000000000000000,0x38a50970000469,0xff07aa4bd80350000000,0xd109b32e373e0000000,0x10818442700da46e800,0x750310000503a0000109,0xcc0bdf04c00980000908,0x700000000b465c01c000,0x738c100,0x4381e784e7001906c000,0x709b0000873d50b9306,0x10000e22500000000e09,0x50000d074b2a80000d25,0xa806a4232000080b5000,0xd0600000000,0xc4301026000,0xd08535096223b234000,0x812c0000a445000,0xe00c395a164a70ab084,0xdd47100000000d73a903,0xce048c40ca0af8062000,0x5000600f00000000805,0x300000000d04d0000e01,0x90000000081110000000,0xd740140200000000903,0x6000010560000846f801,0xea4370000c43bc093520,0x4d406000000000000f81,0x6000001530000b03b000,0xc05f60057039773f906,0xb5063a32074be0000b4a,0x4f113000000000000000,0xf2129958612d146,0x75703b089201d200ba05,0xe53260000914a000090a,0x641e9709e3770000d0a,0x4d03fa0b3e432809ed46,0x6d0b11006b415c60b000,0xe017000070bb5353b07,0xdd221a0a5d8012401860,0x30000907f0000f80f000,0xa119e73bd0be128c000,0xd5132029402b000,0x5175308f0000a25,0xcd2280000304b4210a0b,0x630a1000000004076606,0x7b09400000000704a000,0x249f411d200c600,0x610880063c70bbe1018,0x4c4843e0001000001,0x40c508b60e600820200,0x831610d830000081043,0x84171000083081418200,0xb0c0008006107820,0x6101800a100801e1c002]) else (word80 [0xf07300000000000,0xd082380be01,0xa0000b083200ae06e644,0x4106f00004121c123e05,0xdd0a27043808eb04ed02]))
def g126D7 (j : Nat) : Nat := if 9 ≤ j then 0 else (if j<4 then (if j<2 then (if j<1 then (word80 [0x35eb22a6,0x106dd6354c20bf6e0a98,0x41bdd4e610837aa9cc21,0x6f67558420deaeab084,0x1bdd4d610837aa9ac210,0x4fd76d4420cfacba8841,0xb798f510836eb1ea2106,0xf561d44209feeca88413,0xf5d9510833eb2aa2106d,0xe6354420dbac6a8841bd,0x585510827fba2cb084ff,0x73596109fee4b2c21af9,0xd5648435ebaac9086bd7,0x359210d7ae2b24213f5d,0xb548435eb26a9085f970,0xd52109feecaa4213f5d9,0x548435eb22a9084fd76d,0x4e10cfacba9c21af9935,0x38435eb26a7085f970d4,0xe109feeca9c213f5d953,0x8433eb2aa7086be6454e,0x10d7ac8a9c21b758d538,0x427ebb6a50867d65d4a1,0xd7cc9a9421af5935284,0x2fcb86a5084ff7654a10,0x9faeca94219f59552843,0x5f322a5086bd6454a10d,0xdac4a94217edc1528433,0xeb2ea3086be64d4610d7,0xac9a8c217e5c3518433e,0xb2aa3086be6454610d7a,0xc8a8c217edc1518435eb,0x2283086fb7654210bf6e,0x8a8421be59150842fdb9,0xaa1086f96354210ef6a6,0xa8421de54d508437cb12,0xa10877b5254210ef2a4a,0x84217e5d5308437cb2a6,0x1087d9534c210bf2eb90,0x421fa54b208427eb96ca,0x884ff7359510dbee6b2a,0x21b71cd654427fb92ca8,0x84ff7059510df6e0b2a2,0x177dcd654427ebaec688,0x4fd72d8d109faeda9a21,0x9f597534436fb1ea6885,0xf970d4d109feeca9a213,0xf5d9534433eb2aa6886d,0xd6354d109faebb12213f,0x5d362442eeb9cc4884ff,0x75589109fee6b12213f5,0xdb52442fab8ea4885f97,0xd49109faed29221dbd4,0xa52442fab8ca4884ff76,0x549109faeca92217edc1,0x524427ebb0a4885be741,0x4910b7ae829221775cc5,0x2442fab88a4885f97014,0x9109faed21221ebd0a42,0x442fab8c84884fd76109,0x10afcea212215f5d4424,0x42eeb9884885f9701091,0x9faed192217d5c63244,0x27ebb264885fb704c910,0xbeae3a82217e5d650442,0xfcba4a0886f96494110d,0xf2c5282217edd1504437,0xdb22a0886f96454110bf,0x6e6a8221bed8d504437c,0xb1aa08877b5354110ef2,0xa6a8221bed89504437cb,0x12a08877b5254110ef2a,0x4a8221fcdc550443f838,0xaa0887f25154110fe2a2,0xa82213f5d950442fbb8a,0xa0885dd73d0110beae3a,0x2217e5d6404437cb2c8,0x885f97490110df2c520,0x221fc546404437db2a80,0x886f96550110df6c4a02,0x21fc94540443f8a8a808,0x87f22150110fe242a022,0x17e5d6304437cb2c6088,0x5f9748c110fe2a318221,0xfc48630442fcbaa60886,0xf9654c110bf2e898221f,0x654d30443ec99260887f,0x1514c110fe242982217e,0x5d720442fcb9e40887e9,0x52c8110fd26590221fc5,0x4720443f898e40885f57,0x1c81109faec902217e5d,0x420443f8a8840884ff73,0x594109fee4b28213f5db,0x530433eb2ea6084ff765,0x4c109faeca98219f5955,0x30436eb1aa6084fd76d4,0x810cfacba90213fdd952,0x427ebb2a40867d65548,0x10ddac4a9021da549504,0x835cb22a1084df735951,0xaf2ea102216e5d02044,0x2ecb9840887e12108110]) else (word80 [0xff2e6a8,0x221fe54d50443fda1aa0,0x887f94354110ff6e4a82,0x21fe9c950443fcb92a08,0x87f87254110ff4c4a822,0x1fe58950443fd292a088,0x7f95254110ff684a8221,0xfe90950443fca12a0887,0xf84254110ff464a8221f,0xe4c950443fdb8aa0887f,0x97154110dfacaa82217f,0xdd1504437eb22a0885ff,0x7254110dfac4a8221dfd,0x4950443bea92a0887f55,0x154110bfaeba0221bf59,0x740443deaa680887f551,0xd0110ff2a1a0221fed52,0x40443fcaa480887fb529,0x110ff2a520221fe9954,0x443fcb2a80887f96250,0x110ff6a4a0221fe54940,0x443fc99280887f971501,0x10ff6a2a0221fe545404,0x437eb2a80887f5515011,0xff6a0a0221fe5414044,0x3fdaa460887f9548c110,0xff6a518221fe54a30443,0xfdaa260887f9544c110f,0xf6a498221fe54930443f,0xca1260887fa65c8110ff,0x2cb90221fed4f20443fc,0xa9e40885fd75c8110dfa,0xcb90221fb54b20443faa,0x8e40887fb50c8110ff2a,0x1902217f5d5204437eb2,0xa40887ed5248110feaa2,0x90221fe541204437eb9a,0xca086fd7259410dfaeca,0x9821bf595530437ebb2a,0x4086fd65548109fee8b1,0x6a13fdcd62d427fb8ac5,0xa84ff74587509fee6b0e,0xa13fdc961d427eba6c4a,0x84fd73d89509fae3b12a,0x1bbd8a62542df3a0c4a8,0x5bd7418950bbce6312a1,0x775cc6254376b10c4a85,0xf67118950beae2312a15,0xf5cf52542bebaca4a86e,0xf6294950bf2e1292a1de,0xdc152543bc382a4a85fb,0x70549509fae9b0aa13f5,0xcf615433fa9ec2a867d5,0x3d85509fae5b0aa17b9c,0xa61542f6b94c2a86f761,0x98550bbee6b0aa1771cd,0x615437ab08c2a86f7619,0x4550bf2e128aa17edc15,0x154376b8ac4286f57458,0x450deae4b08a13fdd165,0x8827fb9acb104ff71596,0x209faedaa4417e5c3548,0x827fbb2a9104fd765522,0xd7ac8aa4417bdc95488,0x27ebb6a71067d65d4e20,0xbf2e1a9c413fdd953882,0x7ebb2a71067d6554e20d,0xbac6a9c419f59752882f,0xcb86a51067d6554a20bf,0x6e0a94413f5db51882fc,0xb86a3104ff76546209fa,0xeca8c41bd585518837db,0xb2a1105fb7454220df2c,0x8a8441be58d50883bda9,0xaa1107795354220ef6a4,0xa8441de549508837cb0a,0xa1104fd71d95209fee6b,0x2a413fdc5654827fb82c,0xa906fb70595209faebb1,0xa413f5c7634827ebb6a6,0x905ed72d4d20bf2e1a9a,0x413fdd9534827ebaec29,0x4fd76d4520bf2e1a8a4,0x13f5da51483bba8ca290,0x4ff76545209faec28a41,0x775cc51482fcb80a2904,0xfd768c520bdae5a82417,0xe5d650482fdba2a0906f,0xb6454120df6c6a8241de,0xd4d50483bca9aa0907eb,0x7254120fd0e4a8241ded,0x4950483f5292a0907e95,0x254120df6c2a82413f5d,0x950482f7b92a09076d52,0x54120cfee6b28419f5cd,0x650833fb8aca1067d715,0x94209fee6b28413fdc56,0x50836f3aac6106dd7558,0xc20dbae8b18413f5db53,0x833eb2ea6106be64d4c,0x20d7ac9a9841b758f530,0x827fbb2a6104fd7654c2,0xcfacaa9841af9915308])) else (if j<3 then (word80 [0x837ebb2a,0x2906ff6554520dfacaa8,0xa417fdcd514837fb1aa2,0x9077f5354520efaa6a8a,0x41bfd8551483fb30aa29,0x7f56154520bfee0a8a4,0x17f5d851482febac6290,0x6fd658c520feaa318a41,0xbf59531482feb8ea0907,0xf95194120ff6e8a8241f,0xe5d150483fcaa2a0907f,0xb7354120ff2e6a8241fe,0x54d50483fdb92a0907f9,0x7254120ff6e2a8241fe9,0xc550483fcb8aa0907f87,0x154120ff4c2a8241fe58,0x550483fd28aa0907f951,0x54120ff482a8241fe505,0x50483fd18aa0907f9315,0x4120dfacaa8241fb5495,0x482ffb8aa0906fd7359,0x420dfae2b28417f5d353,0x837eb26a6106fd7654c,0x20dfacaa98417fdd1530,0x837eb22a6107fb7054c2,0xdfaeca8841bf5955108,0x37eba2cb086fd7359610,0xdfae4b2c21bf5c565842,0xfeb9ea9085fd71d5210d,0xfaecaa421bf59554842f,0xfb9aa9085ff7155210ff,0x2e0aa421bfd51638437e,0xaa2c7085fd74d4e10dfa,0xc9a9c21bf5d9538437eb,0x2aa7085ff7454e10dfac,0x8a9c21fe5c153842feb8,0xea5086fd7654a10dfaca,0xa94217fdc552843fdb82,0xa5086ff5258610bfae9a,0x8c21bf59351843beaa6a,0x3085fd72d4610dfac5a8,0xc21bf59551842ffba2a3,0x86fd6454610efea8a8c,0x21df55151842ffb92a30,0x86fd6254610bfaeaa0c2,0x1bf59541843deaa28308,0x7f55150610ff2e8a8421,0xfe55150843fcb9aa1087,0xf95354210ff2e4a8421f,0xe54950843fcb8aa1087f,0x95154210ff282a8421fe,0xd5130843fcaa261085fd,0x7299510dfee6b2a21bf5,0xcd654437fb92ca886fe7,0x259510dfae4b2a21bf1c,0x9654437fb82ca887df73,0x59510bfee4b2a21fedc1,0x65442feb96a6886fd765,0x4d10dfacaa9a217fdc95,0x3443fcb82a6885fd7598,0x910dfacb31221bfdd562,0x4437f3aac4886fd75589,0x10df8eab1221bfdcd624,0x437eb9ac4885ff755891,0xdfccab1221bf5956244,0x2ffba2c4886fd6458910,0xbfaeda92217f5d352443,0x7fb26a4886fd64d4910b,0xfae7a9221bfd8f524437,0xeb1ea4886ff62d4910bf,0xae3a92217f5c352442fe,0xbb4a4885fd7594910dfe,0xcb29221bf59652443f6b,0x14a4885ff7654910dfce,0xca92217f5d9524437ebb,0x2a4886ff6554910dfaca,0xa92217fdd1524437fb22,0xa4886fd6454910efea8a,0x9221df55152442ffb9aa,0x4886ff6354910dfac6a9,0x221bfd8952443f7312a4,0x887ed6254910bfee2a92,0x21fd9c552443fab8aa48,0x85ff7054910ff6e0a922,0x1fe1c152442febb0a488,0x5fd7690910bfaeb21221,0xbfd96424437eb2c84887,0xed5290910bfaeca12217,0xf5d5424437fb2a84886f,0xd6550910dfec6a1221bf,0x58d42443f6a9284885fd,0x7610910bfaea21221bfd,0x94424437eb2884885fd7,0x58c910dfacb19221fb54,0xa324437eb2a64886fd64,0x4c910bfae9a8221bf593,0x50442feb96a0886fd62d,0x4110efaa5a8221fe5525,0x443fca94a0887fb7454,0x110ff4e8a8221fe5d150,0x443fc3a2a0887fa64541,0x10ff2c8a8221fe951504,0x43fcaa2a0887fb735411]) else (word80 [0x20ade157,0x2a485360a46144027e8,0x4ea09be134026084ae09,0x36122023c846a08be114,0x2208432083e10301f88,0x3e207a60ef01d0838a06,0xf60da01ac834a06760cc,0x190830e06060bc01728,0x2d605860ae0152829205,0xe09f0134825a0496090,0x1168222041e07f00f48,0x1da038e06e00d2819203,0xe05e00b2815a029604f,0x94811a021604000788,0xe201a60300056809e01,0x1601e0032804a006e00b,0x10801600160001bf5d,0x162d437eb9ac5a86fe71,0x58b50dfae2b16a1bf5c1,0x62d437f3a2c3a86fd745,0x8750dfae6b0ea1bf9c96,0x1d437eb92c3a86fd7058,0x750dfae9b12a1bf5cf62,0x5437f38ec4a86fd71d89,0x50bfae9b12a17f5cf625,0x42feb8ec4a85fd719895,0xbfee8b12a17fdcd6254,0x37fb1ac4a86fd6358950,0xbfee2b12a1fedc162542,0xfeb88c4a877d63d4950e,0xfac5a92a17f5c652543b,0xe3b2a4a877f6354950ef,0xac6a92a1dfdc152543be,0xb82a4a86ff6354950bfe,0xe0a92a1bf9d3615437eb,0xa6c2a86fd73d8550dfaa,0x7b0aa1bf9cb615437eb9,0x6c2a86fe52d8550dfaa5,0xb0aa17f5d361542feb9e,0xc2a86fd63d8550efaa7b,0xaa17f5cb615437f316c,0x2a86fd62d8550efaa5b0,0xaa17f5d2615437fb24c2,0xa85fd7298550dfec530a,0xa1bf58a61543bfa94c2a,0x877d5298550bfee8b0aa,0x1bfd91615437f322c2a8,0x6fd6458550bfee6b0aa1,0xf7dcd61543ee39ac2a86,0xff6358550dfac6b0aa1d,0xfd4d61543bea9ac2a85f,0xf7258550dfec4b0aa1bf,0x989615437eb12c2a86fc,0x6258550efea4b0aa1df5,0x4961543fdb82c2a85fd7,0x418550dfac830aa17f5c,0x8615437eb10c2a877d52,0x18550bfae928aa1bfd92,0x51542feb94a2a86ff629,0x4550efaa528aa1bfd8d5,0x1543bea9aa2a85ff7254,0x550dfec4a8aa1df54951,0x542ffb82a2a86fd74596,0x20dfae6b2c41bf5c9658,0x837eb8acb105fd73d522,0xbfae3aa441bf5d95488,0x37eb2aa9105ff7355220,0xfdee4aa4417fdc554883,0xfcb82a9106ff5458e20d,0xfaa8b1c417f5d3538837,0xeb26a7106fd7654e20df,0xacaa9c417fdd1538837e,0xb22a7105fd71d4a20dfa,0xcaa94417fdc5528837fa,0xa2c3106fd5458620dfea,0x4b0c41bf54961882feba,0x6a3106fd64d4620efaa9,0xa8c417f5cb518837eb16,0xa3106fd7654620dfacaa,0x8c417fdd1518837eb22a,0x31077f5454620efaa8a8,0xc417fdc951883fcba2a1,0x107f95454220ff2e6a84,0x41fe54d50883fcb92a11,0x7f95254220ff2e2a844,0x1fe54550882feb8cca90,0x6ff7359520dfae6b2a41,0xbfdc5654837f38aca906,0xfd7159520df8e2b2a41b,0xfdc165482ffb8aca907f,0xb7059520bfae9a9a417f,0x5c7534837ebb2a6906fd,0x6554d20bfee8a9a41fb5,0xc953482ffb8aa6905fd7,0x598520dfacb30a417fdd,0x5614837f32ac2906fd65,0x58520bfaeda8a417f5cf,0x514837fb1ea29077d53d,0x4520dfec3a8a417f5c35,0x1482febb4a2905fd7594,0x520dfecb28a41bf59651,0x483fab0ca2905ff76545,0x20dfceca8a417f5d9514]))) else (if j<6 then (if j<5 then (word80 [0x912b0a55,0x24a8694d1294a51a4a16,0x941127aa4e649be93312,0x60a4b64956928124ca49,0x2490e920123aa46a48be,0x914121ea42e483e90512,0x6a40247de8f911eca3c,0x647768ed11d6a3a2472e,0x8e311bea37246c68d611,0xa6a33e465e8c9118aa30,0x645ee8bc1172a2d64596,0x8b0115aa2a245268a111,0x3ca26a44be8951122a23,0x644568881108a20643ee,0x87a10eca1ca437686c10,0xd0a192430e85e10b6a15,0xe42ae852109ca12a4236,0x843107ea0f241c683610,0x64a0be416e82b104ea08,0xe410681d1036a05e409e,0x811101ca02e404e80710,0x6a0063fee7fb0ff09fd,0x63f967ef0fd89faa3f36,0x7e50fc49f7e3ee67da0f,0xac9f463e7e7cc0f8e9f1,0x63e167bf0f789ee23dae,0x7b40f609eb23d467a50f,0x449e7a3cd67970f289e4,0x63c7678b0f0e9e0a3bf6,0x77e0ef69dde3b9e7710e,0xda9da63b2e7630ec29d7,0xa3ad67570ea89d423a76,0x74b0e909d0e39fe73c0e,0x709cd2398e72f0e589ca,0x639267230e409c7a38de,0x7190e2a9c4a387e70d0e,0x109c1237f66fb0dee9bd,0x2378e6ef0dd69b9e3726,0x6e10dbc9b6a36b66d40d,0xa29b32363e6c50d809af,0x235ce6b70d689ac2356e,0x6ab0d4e9a8e34f669b0d,0x2e9a4a347668a0d0a9a0,0x233e66780ce699ba335e,0x6690cc8998232e66590c,0xaa994a327664c0c92991,0x6321663f0c7898e2319e,0x6300c5898a6312e6210c,0x3a9866309e6110c1c982,0xa302e6030c0097f62fd6,0x5f80bea97c62f6e5ea0b,0xce978a2efe5dd0bb4975,0xa2e965cf0b96971e2e2e,0x5c30b7e96f22dbe5b40b,0x6096b62d565a80b4a968,0x62cf659b0b2c96462c66,0x5880b0695fa2bce5750a,0xdc95aa2b2e5610aba956,0x22aa65510a98951e2a0e,0x53e0a7494da298652c0a,0x4c948628f651c0a2a944,0x6286650a0a0e940a27fe,0x4fd09f293d6278e4ee09,0xd4939627064dc09ae935,0x2267e4cb098e93162606,0x4bd097292d2257e4ac09,0x509292250649c0930924,0xe247e48b090c920623ee,0x47b08ee91ce237e46b08,0xce918a22ee45a08ac913,0xe22564480888910221ce,0x436086490b6214e42308,0x3e906e20be4140820903,0x2204640508008ff21fd6,0x3f707e68fbe1f5e3e907,0xca8f821ede3d607a48f3,0x21e463c507808eee1dbe,0x3b4075e8eae1d363a207,0x3a8e621c9e38f07148e1,0x61c0637c06ee8dca1b6e,0x36906cc8d861ae635906,0xaa8d421a5e34806888cf,0xe19de33806688cc21966,0x32806488c8218de31706,0x248c36184630405fe8be,0xa17ae2f205da8ba2171e,0x2df05b68b5a168e2ce05,0x928b1216062bc056e8ac,0xe157e2ac05508a8e14f6,0x29a052a8a46146e28905,0xa8a0613f627b04ec89c,0xa137626b04cc898a12ee,0x25a04ac8946126e24a04,0x8c890611ee23a046a88c,0x6117622b044e888a10f6,0x21a04308852106e20904,0xc880e0ff61fa03e687b,0xa0f5e1e703c4877a0ede,0x1d903aa87460e661c703,0x8486ee0dae1b10358869,0xe0d1e1a0033a86620c9e,0x18f031486160c0617c02,0xee85ca0b7616a02ca858]) else (word80 [0x40405111,0xc94484432512110e94,0x444c38111a5121004484,0x45440112171110540448,0x4441512110e94444c3a5,0x81111210144448312011,0x10c54402a510130c3288,0x429442210150c5854403,0xa510130c329688404221,0x6100e943448404001615,0xc045448309c11512108,0x8544031015110c405444,0x31815101110544844312,0x15110c5c544844415111,0xc444021811100c4420,0x48315081211101008403,0xa5040210104010f0b100,0xc585418100c086040210,0x161018582a5860994100,0x84041105041010585494,0x100840616152510111a9,0x42152225101010084060,0x40402100c94402051008,0x10084030512100c5c4a1,0x84440804030706144414,0x10404161504020325189,0x28800589451501122510,0x201448444c1122511102,0x484430403170c100c22,0x2c3011210204894444c1,0x25241113044894444c11,0x22511102048944440112,0x251110201448444c5082,0x41110204844305082411,0x13049490444170824111,0x3142090444c508241110,0x201440484c5081012104,0x4141040412c52b101058,0x90944040c22151010404,0x820512100c1440483642,0x28006119000544040d0c,0x60510548840315a5100,0xc144021525100c609440,0x31522100c2018141c406,0x151225109414885c1848,0x66406150d90544036400,0xa2251014040192881894,0x61615040210149054403,0x86c51412103448403a42,0x2100c54104031210084c,0x4048316a224101030402,0x1643040610484020c131,0xc5a88301841210081b,0xc4c484150c221010544,0x21210085a8990404081,0x2100c608840316100830,0x88504041810085048444,0x416a264101021904440,0x48006130e0218ac4c480,0x6130e02184cac416010,0x613104c4020812100c20,0x1440484131008584c403,0x1114150c460448544251,0x4110c945044314110854,0x504431514110c1450443,0x25114112104495044841,0x141120c5504444841511,0x41121014450448402002,0x505121118445448404a5,0x86084c4021013084c402,0x13100adda5b96b7016d8,0xada25b36b6416c0ad765,0xad6b5716a8ad465a76b4,0xb168ead0e59f6b3c1672,0xacda599eb32165cacaa5,0x936b241640ac7658ceb1,0x61626ac3e585eb09160a,0xac0a57feafd15f4abe25,0x7aeaf315deabae573eae,0x515c2ab7656deada15ac,0xab4e568eace1596ab225,0x62eac3157eaaf255ceab,0x71568aac6557eaaa1550,0xaa925516a9f1536aa625,0x4aea92151eaa325446a8,0x61504a9fa53e6a7814ea,0xa9ca5376a6b14cea98a5,0x306a5d14b0a9525286a4,0xd1494a91a5216a40147a,0xa8ea51aea331460a8ae5,0x13ea241440a87250c6a1,0x61424a83e5066a09140a,0xa8064fee9fa13eca7ca4,0xf769eb13d2a79a4f169d,0xf13b6a75e4e9e9d2139c,0xa72e4e3e9c31382a6fa4,0xdd69b8136aa6ce4d869a,0xe1358a6aa4d469a51346,0xa6824cee99c1332a65a4,0xca69931320a6364c5698,0x8130aa6064bf697c12f2,0xa5da4b9697112daa5aa4,0xb3e96512c2a5764ace95])) else (if j<7 then (word80 [0x15086040,0x21825100d90402810608,0x88005438522410c5e141,0xd0442215100c88944030,0x72508061018948831706,0x222510188a0590425810,0x622101a0448325228110,0x109604188842581062b1,0x1504215100858550c18,0x40580060c36001434215,0x60c2016003068009081,0xa0030580086418225041,0xc101822524100c9440,0x22481060c66049018407,0x81060c8a041832406085,0x89040307240806108818,0x4832206120c5040ad2c4,0xc50c060830182160c060,0xc590e001040c06083018,0x20c060830182410c081c,0x1822241000c241850309,0x81410c18442228141091,0x20448206220818ac2814,0x12b0e04188831780060d,0xe040830280060c18122,0x6089488183170108590,0xe000840722060e881c18,0x30607085424215070854,0x2420340150c541c20240,0x150c0c04485c40401111,0x710100c005c403020016,0x10100858404040300161,0x540c044841504011110,0x585418100c0861512110,0xc2090544440812151113,0x144840308121511105d9,0x443c512100c20485444,0x418150511105c5414484,0x451512110c5448443054,0x170c5c14544844515c3,0x401710640c0830545150,0x4021010544021510085c,0x541c100c046c510120c3,0x4231440415100b144020,0xfc51011105840215100b,0x8544031540160e14484,0x31285100e1448403030,0x11215101044544040402,0x1015100c045448415120,0x80c04644841503011210,0x16844838c04104454404,0x1125100c405444304101,0x81110541044404151110,0xc14444031115120c445,0x448317151112130c5c48,0x30402151010085440304,0x2161010541008404c20,0x5a41010245c543151208,0x18544831015110c40544,0x43181510111044544831,0x71512111032085440401,0x12110c10044431715070,0x403011804485c4441711,0x804484430510120c5c5,0x49410044461725110c54,0x94443040111181004484,0x43171504030125180854,0x9430513100c4c9440304,0x3160c944c4031325100,0xc4c944030513100c5c48,0x944441512110c4811215,0x110c54484431525110c6,0x9444307150800544431,0x51225111000144844412,0x2001125145448443171,0x50112111448544432512,0x110d9208544041564821,0x10544c4031513100c12,0x8544041513100d92099,0x44046564821011943208,0x40404421510129108544,0x44442a51010310a9440,0x4a442a51010110860404,0x1504421010569108404a,0x54442101032950840405,0xa4421010430828280651,0x411960a005046513100d,0x944c4036482651011959,0x2084041513100c544c40,0x34043a51312944c403a5,0x13100e944c4031513100,0xc544c403a54043131294,0x4c4030513100c0c04485,0x44041115101004444854,0x46341126511958d04484,0x650c1110103594484040,0x3011512128e069448401,0x15120c0c046448415030,0x11210168e04484041115,0x1010449440311a544101,0x3046944041110150c10,0x60444041504111010544,0x4403a511441010329444]) else (if j<8 then (word80 [0x21085840,0x22386084010a45234015,0x144011615100c4011606,0x220c2054443210b08844,0x42450b100c5844211060,0x85854183241508221600,0x30122150e14105228040,0x103430240150818201c3,0x2240150d008a00315234,0xa104011621070c2089,0x5444022800c5605003,0x15420c0c542421715070,0xc5424183001808005821,0x51208120900544190008,0xb002190241001064544,0x830c05090c2508643021,0x9000c24143031509080d,0x543180008603022100,0x160c5d009438521000c3,0x14183190c060c150818,0x31742060c08640030605,0xc0d10100170818141c3,0x1543060c050054316440,0xc58183038105120484,0x31600085508303191542,0x8010241182508545c1c3,0x2250824182160484582,0x15110844101040411211,0x10c0411507081484207,0x4641c20716084411104,0x601c2181108601c21625,0x8940420806250c14842,0x2521085c542180708401,0x41c3430484141c302150,0x8201820716081c940430,0x725010c1c20183000162,0x4230c1d110c30725010c,0x1c0421643070c1c8c583,0x81050e048430721050c1,0xc1250807061058082080,0x608581c20301080410a0,0x41c58216044854219120,0x8644822500150c602615,0x841825110c005508315,0x708541854208581a144,0x440785081c9420806250,0x7101c942160448107820,0x81e0820782085c541c32,0x580081e0214315090854,0x1821402190c243294315,0x909028c5430014180c6,0x2430340045418240a11,0x50c54302150908541c21,0x60915061210600038400,0x160c305420440150c640,0x219000864544830c050,0x90c24642190008269430,0x31509080d00543184400,0xc60243031815090c4c0,0x5831507080900543130,0x170c890020705060c64,0x2810ca50c641130017,0xc16041c31640250d100,0x58381160c0c15120434,0x481084e1400307160a12,0x4003150d08341450d08,0x54301c31915800c54242,0x8018150c1c11722250c2,0x458183054108003420c0,0x90824117220858544031,0x45409043100b084008,0x2410b0854402a523860c,0x5488210060c5c1831004,0x94402180608604021725,0x840942c308050706101,0x411210050c2014484041,0x4444020807250c1488,0x21025220c20482120458,0x8c5431912060c1448183,0x8105120c601821106a50,0xc44144030522060c0058,0x2011508201c21722060c,0x941808325430602101c1,0x820300190421724230c1,0x9110c30602090c180831,0x712060c5c18483811708,0x4c11312090c5c1830623,0x170c405c20622050c181,0x807060c5c0021708400,0x61048205c31740010d04,0x8834106220c201c208,0x7085c182020608110e0,0x408422044c4820604381,0x82430e08388c183100e0,0x84c482080708201c5c18,0x42502100c94110c40085,0x1722060c0e0408317220,0xa042c2800b0864301838,0x50d0c5c1828005080d,0x81820c19060c5c18883,0x41150a14402190c85411,0x1a14959042510083430,0x941840625640c6418210]) else (word80 [0x1917120,0xc605c443401708485c58,0x31517070c58119160860,0x584031016085c5821516,0x100c5448215110888542,0x115110c645448318151,0x10c588c185442108085c,0x4821711082c54211045c,0x888431715070c2084543,0x1811085c541c30608090,0x5c5431505110c882420,0x517400c545d003151108,0x56090031015081054215,0x10085440215040854280,0x150822005431924150c6,0x544030a800814544031,0x722150e0010804160054,0x30d24084810608220c88,0x54222010854882402208,0x58849030d4008403c224])))))
def g126H7 (j : Nat) : Nat := if 6 ≤ j then 0 else (if j<3 then (if j<1 then (word80 [0xaa82ac20,0x92c0d4000004903dc08,0x3ca234501fe990ce6256,0x7e0c1ac13d781c384480,0x4633e0805c9147540ada,0x73a8447e12805209dc0,0x973802b78321f2012480,0x23c06328347025624e81,0x61405788e4a1108e08a2,0x5ca1102b7904f00018c0,0x3833fe1209044a781,0x5328289f2224a10e4000,0x239b0e00f004322414a,0x4024b60b9000001,0x220d000016112ac16074,0x2b490546e0dd648c0981,0xcb002a58202e81df9801,0x705c400003944bb0171,0xc065c2415280776040d4,0x196a022ec89680000e0,0x43126453c1d3001e2d43,0xe520fff04cf904193512,0x68636365e0a00147003e,0xa01b5014ce110e00000c,0xb40000000000401a002,0x2509c2e80000602f0e81,0x9d019f50004747baa0df,0xa4128800006023c00003,0x4455b826c72330000011,0xc13888fc311458060cc4,0x5808282901d9903b4000,0x50121d72930052e00dc,0xa0359207a544950c0b0e,0x2595406320deb41ed58,0x54707b602652c0f60a0,0x75d04d66aa238026490e,0x7000e0402ed014044214,0x72c0001923b09c030000,0x10ce6040003c0045043,0x601401a038508aa04c0a,0x4c41a903a0200c082047,0x1b80e03b000000098110,0xe0000300f1920142d03,0xf052434030941d202c3d,0xe020008000000001cc,0x4d054020130048240120,0x5c06812052028070431e,0x2070008340420e41c1de,0x20a8a5908000238020,0x6f03814c0108c0000340,0x4902002c0a88215400,0x80901400802826807002,0x81c00e0000397f2,0xe400c0000001014c2b00,0x30d60b03e9bf0901b41f,0x10280900102201a080,0x105910644d5500c03e0,0x100384d0da0009600000,0xa0901e81600606001861,0x1021600f80e104048018,0x100e0a80003d0940083,0xb804048034278f500006,0x4000310260083d043084,0xe8200000740941e8010,0x2000040040180082e81,0x91180c40300407a02828,0x6c0201140701d04200c,0x68a7020104000660b00,0x8028040920080b0bd03,0x824c0e84000000000031,0x24829873012000020,0x202e0c0000c900c01c2,0x8801000074150030b212,0x42280d0700100009c024,0x401017064004030340,0x40dc148060060500c00,0x60021580100000c1bc0c,0x80800a00001804022008,0x8300040080181001a0,0x841d8120020180504b00,0x40480300400603403011,0xa0400d009014018298,0x56024000000050280340,0x60720160a00100000009,0x1000302a03400809000,0x1501b0440020a8000000,0x3402c1b0330bc1a40000,0x21460380082e00e06400,0x80d0080c453800004014,0x6008004004010080061,0x24070010180000c80003,0x60680083702401003022,0x1a00019800000028010,0x70120d01600f0b803c2,0x88210040982381005a00,0x500005c0f80d000020,0x1f00384b018018038010,0x360700302406e0000282,0x60040240104806001804,0x81202004c0e85e00a004,0x400801a040270050140,0x1c0780002e4801980000,0x3c0301d0e60340902c]) else (if j<2 then (word80 [0xa5007440,0xe7241021290c12072200,0x384ab19063e21df20e,0x7fc1e9918b5208814067,0xe01c7c03034085188122,0x490a38b4bb31900001d0,0x21a101e4a21aa0adc941,0xd2b041c00199a0465411,0xaa88a1f369340641c1e1,0x38047e727122687a577d,0x81ef1436a62a94008bc2,0x211205e980eb0421b383,0x5ba4842a496b00185038,0x957376609d88097888a0,0xf406ea8d0255b6cb2502,0x7273a8deb844c60414b2,0x1ae40d05813fca150000,0x8c39582cc111a,0x7c103a5196d008370572,0x8c6dddca5283e0111060,0x42c54890a3259302b040,0x81200e49815f301d5828,0xbc817acb9bc942aaa111,0x9c1aa7107ac42de66abd,0x8868108c1d80ea80e228,0x1420091bd60baac14800,0x313aaf04fae4353495,0xcd036fd060fe48e991d2,0x20370f0015e04c750f87,0x24240000064e9861abaa,0x6ea054564657c099081,0xa48232d6100640986029,0x8508114084d01c730143,0xc02c042fb2410a33137e,0x223a0c0bd5fed833433,0x1ac48ca18219a9010706,0x64c044d045a280a0d823,0x9c0f53c02bd8343b0299,0xa0fda80ac883aaa809ec,0x636a4036098d9c06e400,0xb819cd7f01f41110a04a,0x15487e983b9202ac00c3,0x44175682dd10574400db,0x916e8128d00000040311,0x1a429e069c0037800,0xec2233f5087c06420000,0x2811680762a04b100d6,0x80000580e400388c8df6,0x371000010a603803320,0x14a7026780a565113320,0x4a50587e061f80ea7836,0x100000802b5999d583ef,0xc03b400000c09d00000b,0x7af2096fc053c83bde2,0xad6000e8066f816ed07,0xc628d7c81eb12a8b5111,0x24017280d13125580050,0xe0d2b01ccc807b773fc4,0x5134120f814d9151786,0xefa804d1385c00502810,0x80000184484823fa09c,0x28c86981ee872906cd15,0xc93ca01e3702eb409140,0x202f8607f020803c0,0x3be8346100fda013f413,0x57805ff3725c02d5c21e,0xc8042121f800002d021a,0x1015501e124981d02784,0x3900000a0d698932f03,0xfc2033640c6c00000000,0xe20a7e231d00cc80000,0x23219a0cec21ce000002,0x326e4a0501c300000d2,0x19920d0b001211257303,0x1a000008138903ec3004,0xae048c4c68ca42600001,0x8105c4c661324f90216c,0x787000d20006f223e48,0x4e7c06d4822f54692c26,0x37c06bd9039f4082e0c1,0x50af2232411324e86ac,0x5c9f00000a00e220d960,0x451db9c571120a87b000,0x582ca00648e0624854,0x5000002021880b200000,0x245c11,0x39767464c031108c338,0xe36041ed085d40e2e23,0x39202e58a5f780940000,0x6041c44a55022380297,0x9185500f74000010450c,0x4922422a08c9e844b90,0x5cce0e2f502f7a23cb55,0x1400003012848313773b,0x200c89c02440253f07d1,0x40c5440cc102ec004e40,0x1589c782b2604bde0,0xbcd88eb80000f02c8089,0xd804a10155c07ee0000,0x3904ef010da03ba00003,0x81776805500001e0f144,0x1d900000b0185c4ab741,0x1e6a97e472b144124102]) else (word80 [0x11141054,0xd4c2490cfa085d403828,0xded82e5306f720caa40,0xb6801c8b059f84ca2419,0xb2803ce04c5a0aa741a2,0xd021e81690680db589cc,0x232b62195401a7c14db9,0x1190234801ff4033d02,0x92d8132c224d009af840,0x3602cbe05f7483be88b6,0x52189210b308c122887f,0x3d3c058a907d8822e90,0x1ec4027b84c4b2049606,0x986080bc0a2d11a55443,0xe20657cde38a33720303,0x80c2f90f7988d8646a56,0x9cc44cf112384000a20,0x843c84a311cef23ffe0f,0x1c11be500b672354840f,0xbc210801e5703e5c006c,0x88d00000101f600001c,0xeb205f8031f2035900,0x797235aa73af8048880f,0x6e02c5d059a00002c00a,0xb1a2da07c9101c5487f0,0xd015200000000028,0xaf024db88013c0157a8,0x8a801cf22371847be033,0xdc0371c492751b118021,0x311eae202bd11cf01148,0x24900bc080f5f0378c0,0x8920300f0143e02beb32,0x2b2103ddca200000106d,0x266efc64a68482d205df,0x80cc78064db32420862a,0x63418168a9192c00fb40,0x601919da027e90830e81,0x1a00ebb809570739c014,0x4000040222b73bdc8c9b,0xfd4044e9026ec635f4,0x11d9336c325a2305ae04,0x5e4824f607e0846b6486,0x91209c743efe238f502b,0x9810220746702ecc5a25,0x8384c0089e258a811650,0x2eb027aea00d2c464700,0x4000001e009aa08d8003,0x3221c4e21fb002ca8013,0x50132c041780ee6204b5,0x2241ce72940a70a03960,0x771d0a01d026782aaa42,0xd6c47f09cec390edc013,0xe805d99c9fb233c20465,0x28ccd00d39041d504ba8,0x827c030a81c71036740,0x2ce4828982052006440c,0x628043b016bf087f4101,0x148469111c6229760c7e,0xc06dd01eab0122206c30,0x1381d9e066a8102dc0,0xf520604027de0129500,0x30a896f41f4609d44228,0xd003b6113c90b2180b78,0x27b311ba40e055ce700,0x411f1209ba410ed98,0xc4a058300f18c4d04237,0x8324e1c00a784d122145,0x903a4c06c60957209003,0x317c00b54411028000b1,0x15aa0e40008eb82e7b05,0x22a0a838900e024a8031,0x60634f813b90441a1166,0x410af8147d1207c0102a,0xf7081e6b82cb3223780,0x3f5d4bf80929806c4c89,0x198d10501b6305708068,0x19019301afe02ff20021,0x4d8b8231a217d007594,0x17b582d9020d400001c1,0x3298157a24fc00000c0f,0x9bc12760824e0f7b44c2,0x22423000006a222c9002,0x11b3d318d609a3004e80,0x502568465fc82b8a3,0xd002b7a088c0000600c,0xfe31808113e48cc80000,0xd086120ed6d02c9a0647,0x43ed40e534d002187c00,0x774410ef814f5837f845,0xa4a0047cc5cc90922224,0xfa0df7e11228092c43dc,0xc637249345009bc017e2,0xbcb4226483256015cc0,0x32403af39d2a255950d,0x3510a7a00b8808650018,0x9c018c833cd048084224,0xc10bc03cf511e7401800,0x522122408e662ff01,0xac3001c7242f20d4c000,0x3839b2005820e1d4028,0x9090d06c80046d41f53,0xa1e850466e847ba5e3a1,0x14281338a229b0060b80]))) else (if j<4 then (word80 [0xce5810c,0xe813cf21400000282057,0x31747375c005d40bc88,0xc8e00724a617416b380,0x798030cc847041230834,0xd911530413e4cb2aa87b,0x825a16c950093528383e,0x25646e5051ca1993da17,0x2768642b60b6603e5007,0x4b01b2c074b9bcc0000,0xcc6bb95b700000b0577,0x60553404e400dd4028de,0xc1dd084fe8185b42e0c0,0xe840000490e300000880,0xc3c0a0d8991960a6e01b,0xb81ab2005b303f2068bf,0xc47cbb9da507dc803fdc,0x7e127a150f46a1e588,0x366a062b02410301a810,0xb200f3823c1e84668048,0x282afd345c40ce2ccca4,0x1a27127b2010450116b8,0x26f000002423ac5ca4a4,0x281568c6003a1013f02d,0xa918006023bd19900000,0x822992079d01f16810e3,0x727bce8114081900dc04,0x5b020210000038208292,0x97c0d23405678150c03f,0xb20222c4c70a36600000,0x10c69500b2604174,0xf440000700018033a00,0x280ddf0058012b2c8d,0xf581c0290ebe0620ec14,0x400006813f50812e0834,0xc47f980853101d60de60,0xc87d127d703fd081634c,0x87483aef01f200001821,0x5381260056ae0886c0d2,0xd0064f06c1a0a4f41852,0x285d078200003c47ee8,0x33a67383609a54069201,0x5d5119944d4b18c2582f,0x96153e0000250368988b,0xf4137006d68894481f19,0x8414c55b98b14aae2d0,0x1f16065ec05a603d5607,0x2c00003c158612030011,0x84081c5da0539cfd026c,0xc064680e130312107942,0x109ec4ad80000254b064,0x39881aae0167c3125209,0x1fc95b7816300001a042,0x9c9b1b422bb004e8a936,0x415ec036741149a101cc,0x176e88af6133aa0d7811,0xade00c07238860db0803,0x5a8377b075b8a239814b,0x680204078080ed001b9d,0x8258321b720dbb404040,0x24db00254632701a8f02,0x54c00df26640817db032,0xd34444a0eef01b6c2026,0x8075e003ac80bf52074c,0x566805ea10aea89a300,0xc0e6201ec28279804,0x3e00e369030a822a731b,0x60c8ad0d596117d1060b,0x70c9a81a03100a106d66,0x4455044170288f1020a0,0xc30c1e77c06a6128b065,0x67c0efa828a1064c82d0,0x800003925c5143a00001,0x942521e6411e5c01790,0x45d510f06319d441ef01,0xf680000e05a76e502d43,0xc610730145400a0f004b,0xa88d2f207802a9f81434,0x832cb07f2442aa41b448,0x4ba051b60ed80063e01,0x8862434e87ce01d4d83d,0x95334b00c72015fe02ce,0xd086f200e08029e90ee1,0x400f202ac00da1839252,0x1c940363a04eb21a8c24,0xff626680000188df0005,0xce08198020ca16aa02d3,0x8065940a48393a3319ae,0x2e50843582d7b11e840,0x1c981d9801c024618ea2,0x32503850416905e2a0ca,0x3c193e83f5d0104e05b2,0x41a58015ad21c2a0c458,0x85d92886a054250268e4,0x45d808a7029e66426119,0x780000520cb223406193,0xe90782017b203c7418cb,0x1275645420fc5c45570,0xbebe07e7c036400002cb,0xc5201a7e069b510a1814,0x8e05f4c02fac15880000,0x83187e669a013a101a89,0x80d4a6180023380fc91]) else (if j<5 then (word80 [0x80110000,0x780e1101d8000048225,0x6028ea0e31818780000d,0x21d2aa2472039e0192d0,0x59260bf548db780aae21,0x3c80b7da4391003dc05c,0x2e0ff94839081b7b05bd,0x228ae81a4b39ffe00e92,0xc23045f80000206bec0,0x77a98d8702fc80338e43,0x16c17be821c1562f4050,0x800000000000075a043e,0x40e7b002db231940b496,0x4e180000801ca0000344,0x6a003302053a68f7f413,0xf301070756207dc010a,0xf12644023f023c5485d4,0x8337f930488f5ad05dd0,0x967105460737c00c900,0x2b1014ceee04003d73b3,0xaf01876470cc466e835d,0x90821407efc477208fe8,0x25bc03298171910df90,0x47344b4b445a902c6000,0x1a00fe1093402641043,0x4003df4937d027c10517,0xec46e98c3c288d407bf8,0xc75809a002573020210,0xb4ac032b98c2921d0610,0xebc0f838438e9790e0da,0xac0be0030e511aec086c,0x914160403643a90,0x1b350260d27b7a0ec2c0,0x58d08aed03ede057a006,0xa283e6402e6241f140dd,0x88c3b767e4846380f35,0x8a8102f6665179cf0a1,0xcd90635841e55444d03,0xc950849c0a9dc0518804,0xe6025460218815599ab1,0xd24c60443c0221904222,0x649c000000c88201a120,0x888a22b008d3510ae305,0x4a20b0bc1fd680f51053,0x4a01abc17f78263e2205,0xa02844190001c6521708,0x411d19ef99056215a80,0x8c28892d9911203c0c4a,0xf007780000107cea0cb,0xec20fd026d31449a0fc8,0x818f00000324cf80b625,0x828480b0b02b800ba541,0xceb025f00001242dd413,0x3c012e601790430c0000,0x140218,0x4061200003415b60,0x2ada038800471c1c98b2,0x1d60486e04f44860383f,0x4112474630481f5f08f6,0x6002c0089d41959024e5,0xe6885bb91c0491b590,0x4996203484cdec274a48,0x444227fc4d51216c8221,0x80050384786841bc43e9,0x891046480184206aee,0xe6f68477f01bc9236860,0xa42816261069112cbb09,0xf6411fa08fa1408ace4d,0x51cfee83952077c2e153,0x11be82ffe407e80a3b4,0x88f20881680e828d335c,0x9e520f29089b0a23d006,0xfd818ef40c66637480df,0xc915e74695e44fe811c4,0xc983003a7a0f40811349,0x13e00000e09100000000,0x1c0ef000002abd,0xb9076ee072800d70190b,0x55020ac16c0000433604,0x20a1e023700d5600ceb0,0x69ec041b884a80093c40,0xed4a2611039d82db602a,0x6509b5482ce016600001,0x8259f01b18038af02712,0x62980c108023f018be6,0x35540bb80000403d1e09,0x5ac07f58035842e200d4,0xac222a819410603c096b,0x48c8191c7120ab008d09,0xd9e720132007c60f3380,0x74000005114f442e440d,0x5aa005e40cdc42d78934,0x8034400568e431802136,0x186009a00454d44822,0x37ea058e810b40000000,0x10273208da81526a35,0xce3195e49b3412a92323,0x8117caa1f4c07d001296,0x24a5c87a60129103c4d0,0x414807fc00006a154f12,0x686016900516385bc001,0x6c0aa1c101b029f927b1,0xe0ba359ed80405e08474]) else (word80 [0x7a044,0x82200a02a19ce1b80450,0x869e26bb7c86b501d000,0xc20d782bcf05,0xb9e074541e588442f00f,0x84442a40d930425d006e,0xa87af50b4a99b1000000,0x92040cf11906340cbc0,0xdd3085f821ea10740000,0x341f4a837c631c8807e,0x5839e611b600000,0x9ca300000420e800002c,0x86102bb900001a4269c1,0x1ec01708207520999011,0xf48400e737e000020445,0xd0212f24e94858201e43,0x81ac00000a0d73a4c0d2,0x9940474a0630a04e0b3,0x6ba9788a05d0c209b21e,0x720224810f3004480000,0x7037c00003c106088c0c,0x7860000041f09c94c33,0x31fa08af1108388a5b21,0x43a224980ea800004066,0x66a62000005088cb062c,0x40a73d08bb83a4e41e92,0x3574865981cc0000000,0x88c23831400000c04,0x20c889f8429803f84631,0xe0847b81db0000000000,0x4217b807600000800bed,0x19f000d160131e80ee98,0x3fe8110b0276005a8089,0x3780bae0423c88e088a0,0x19a8de467580387c4768,0x3034740fedc194f0,0x2d4c02306477c8073301,0xc15413500c8d5404b824,0xb502d02023d407a498d4,0xd06ec00002d0d6483850,0x8816949417030090,0x55cc0174c076f039a020,0xfa0000241d3e8242e218,0xf80035421ad805250518,0x60391c51040151900124,0xe7920084c019af0453a0,0x401c957f8068c0352c10,0x3240faf83a8201490463,0xec93b800002020fc02dc]))))
def g126D8 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (word80 [0x122a5244,0x48a94910122a5444880,0xa94a110cc050694a1118,0x8c14a4842e1412523049,0xe04b920a4450808b052,0x2912a00292203068a48,0x889149100c0010a48a91,0x18a920a4440400292222,0x80080829520306241488,0x8482900c8802a4880a14,0x8120c28c224040a18911,0x102c2244040a488002a4,0x460294911100a5244440,0xa44812102a1244440c94,0x91110280249488a54980,0x44050a3011010293201,0x91005491014290241851,0x84480814041244451014,0x910102922000a9118611,0x20192104430809290101,0x84049480a14a11202052,0x84480815101244052414,0x893202a24a4880815100,0x4a405440491010094264,0x880a889100d101284480,0xa0401026201264032800,0x915024460a5088614901,0x222110014910141000a4,0xc80a440120a405240400,0x5284462248290101000a,0x4c80a4c0022020206009,0x884c002202010400a080,0x80132021300442101488,0x24404b54d9e6ca1619a,0xf15676adb536a86d33e9,0x23430a004f0a73335b99,0x94bd2597294935c92643,0x31db8dcc64229712986b,0x42b611705b8193fedf96,0xf8d7b5bcede16ed4755b,0x9b5c96e146f5b6b5b08d,0x5469933ed96cc9463930,0xed824bcd5d22dd167ab0,0xd5722ad1516a54519284,0x13dc9c54d525e92b0921,0x47c233d13e87d43120c9,0x207e73db9e54ef47513,0x9b1c50de46d035019f8c,0xb863a30c17d8b9a5a42c,0x1159ca7c523280936096,0xc486235914085c4051f1,0x8f0473036f1a68c90604,0x2d915f0a544e62581140,0x8343d61c20cc85c02801,0x1e07a834c16208f03681,0x2c044000ffd8950ff989,0x50ff58950ff18950ff94,0x950ff54950ffd8550ff9,0x8550ff58550ff18550ff,0x94550ff54550ffd5220f,0xf55220ffd4e20ff54e20,0xffd4a20ff54a20ffd462,0xff54620ff99520ff595,0x20ffd4d20ff54d20ff98,0x520ff58520ffd4520ff9,0x4520ff54520ff14520ff,0x8c520ff4c520ffd4120f,0xf54120ffd4c20ff54c20,0xffd4420ff54420ffd521,0xff55210ffd4e10ff54e,0x10ffd4a10ff54a10ffd4,0x610ff54610ff50610ff9,0x9510ff59510ffd4d10ff,0x54d10ff98910ff58910f,0xfd4910ff94910ff54910,0xff14910ff90910ff5091,0xff10910ff8c910ff4c9,0x10ffd4110ff54110ffd0,0x110ff50110ffc8110ff4,0x8110ffd4c10ff54c10ff,0xd4810ff54810bf58b50b,0xf58750bf59650bf58a50,0xbf58650bfd8950dfd495,0xdf54950bfd8550bf588,0x50bf58450bf59620bf59,0x220bf58e20bf58a20bf5,0x8620fe54220bfd9520bf,0x59520bfd8d20bfd8520f,0xe94120fe54120bf59420,0xbf58c20bf58420bf5961,0xbf59210bf58e10bf58a,0x10bf58610fe54210fe4c,0x210fec8210bfd9510bf5,0x9510bfd8d10bf58d10bf,0xd8910bf58910fe94110f,0xe54110fe90110fe50110,0xfe8c110fe4c110fec811,0xfe08110bf59410bf58c,0x10bf58810ded4250bb98,0x850bb58850bd98450bd5,0x84509f994209f59420b7,0x98c20b758c20bd98420b,0xd58420af99210af59210]) else (word80 [0x840120a4,0x4a8c550888a4888c84a9,0x28a4451084280245488e,0x550c100149111c115828,0x4b802444292152220040,0xa8c552221a222901d222,0x2b1480a3440548880102,0xa415488a242001481004,0xac4490d1c2445a021001,0x4d868e0a14a48632121c,0x1468529222224229480a,0x602c4069129120441424,0x529214b8282950852248,0x88892125202968805225,0x844072c84925222a14a4,0x888911241429488c6220,0x382910a5224164a40908,0x9440624445488e243430,0xa0074a4874a4c80804b4,0x4490d1c280950872c911,0x4a4c80b15293222454b1,0x121120341424929114ac,0x14201292223c4480e125,0x203180b101a44b088100,0x5293202160a052932030,0x4868e0a524319090d1a5,0x8248788908a5202980b1,0x1a44a44811048a52421,0x70a092c1224878890425,0x2029688052a410148111,0x52901a485325d2224a40,0x64889290122240709125,0x203980b101c248892902,0x4ba5244044a20910111c,0x3441a0924a3864a48411,0x14117868d1414a189122,0x825244454b143121044,0x64a8c345864c90e96288,0x209088d152a220485291,0x52922240684886252029,0x5848800c4a4078a94910]))
def g126H8 (j : Nat) : Nat := if 9 ≤ j then 0 else (if j<4 then (if j<2 then (if j<1 then (word80 [0x82bc0000,0x18054b833a000000,0x7934508630000,0,0,0x483c4c0f78,0xc006100,0x4e000000000000000000,0x5812800000000000,0x82220000,0x501920000402b6000000,0x160b69c44800000000,0x1608f000000,0x1bbc84b2f00000886,0xa0000000000000000000,0,0xa33080000000000000,0x862e000060b04e8,0x41800016070800012d33,0x10edca81fbe00800,0x4820,0xc0000000000000685160,0,0x2c4cf605a00001e0008,0,0x875f31596000000000,0,0,0x1201880,0x49a4,0xde369000000000000000,0x806a20c9584e4000,0x144ada,0x24400000000000004cc,0x73c084000000000680ee,0,0x382d20000,0xeee200000000000,0x60540000000003885,0xc000000000c061000000,0x229c98392286,0,0x1c0d2000000000683,0x1a000008858000000001,0xc0cd8648000068af9e2,0xb6b02e9a0de800000000,0x6034000007021a000000,0x209c0000,0x6054c2,0x36680001888280001410,0xb00000800b1090dc29c7,0x4f508b2d033c0000000,0x4a4400003811f,0x40cd8000000000000081,0x7c80000000000001e193,0x28b02602200,0x80b88000040338000,0x213fd85a80000600fa0,0,0x5b513002a0000000003,0x84820000000000000593,0x4f403300000000000000,0x70d4000000000000,0x601aa00006049de82e,0xf1b4a0c80000006d2800,0,0x21499027a00004204c1,0x10e80001c043385dce05,0x60000100748000000000,0x83c60000782,0x7fe4eb800000000481a4,0,0x1418b,0x1217152,0x1d400000000000000000,0,0x3034f2833e84c2000,0,0,0x501e2000000000,0x7a4d0120801000c7,0x3008000000108c45,0x20104c00002000000,0x9c00030000000c30823,0x8802004220018160c40,0x40112c401002000040,0x280202804118c0200406,0xc4200c600082000000,0x29c02204012840000482,0x12002100410002010460,0x20d2109cc10800011c42,0x32062004e00140001c02,0x54021000061102210000,0x20801198000044110843,0x250080108440,0x8000210030080000041,0x1042408020080a178001,0x8400002010000001003,0x18802384050042000402,0x422008003044208420,0x1004000025184c100c20,0xc04088803800002001,0x2200c210000008c80]) else (word80 [0x6937b38a,0x6817180001a2bd000000,0x5822b247c00000000,0xa010d009863466,0xfee504800000000000,0x1430b281c4a083f0df0,0x1c3750000000,0x15894ebe4b6093084a3a,0x184f480000000000,0x1c1748000000000000,0x1e159000000427b84eb4,0x21500000ce2cc12cf600,0x10000000000000000000,0x3a9,0x14000000000000000000,0,0x6046da065b05b00000,0,0,8,0xe780000a18800000000,0,0x182be800,0x1004800001,0x88f38000000000000128,0x688000000004a1d20000,0x215780000000072,0x2b80000000000000504e,0xc2c7084c8000020b580,0,0x21b0ee04d8000000000,0,0x886c7843840a300001,0x4096c037c00633809c00,0,0,0,0x5813360e5000018,0x8668000000007055c000,0x184ef00000643a0,0x2051426d7000,0x6a4218402,0x5826e00,0,0x5b32400006a,0x19400000000000000000,0x120624808c0000000000,0x40dd00000000,0x1e14c8000000007,0x84940000404ec0000000,0x2ecb00000912880001,0xc4b0e831e00000000000,0x6b7248e0000,0,0x600b,0x4000000001213c403876,0x8700001070d80000000,0,0x5239c0000000,0x33b2520be00001,0x80cb105ac00004a1be00,0x12e0d,0x80000809ddb3d3c4cab0,0xcc000000000000000000,0x1201034b2e0000000006,0x6709870000000001116,0x8c011a000039c1ec0030,0x80600000000000000000,0,0xe15f8000000,0x48180000000001c127,0x80000000000000041650,0x60c00000000060450000,0x2012aa14c101300,0x1411,0x40853600005028000000,0x1812b800000000000,0x538000000000,0x128e78000000,0,0,0x40af8000000000000,0x481b44,0x5f00001931e80000000,0x5a0d7e3673032000000,0x8f3383,0xc88141800004212a8330,0x603d400000000000,0x302a1e0d7,0x380aaa05500000c50db0,0x28400000000000000000,0x10819c019e0000000000,0,0x4000000000000,0x303e8414e800,0,0x18030ee,0x2c23a840000504600000,0x6062720ea00000000030,0x1daa507d83f000000000,0x8ce980000aa56000010,0x80e80000000000001018,0xa094f800000000000004])) else (if j<3 then (word80 [0x1c28680001e0508,0x1a182321e5807f501,0x6b812a201d184daa856d,0x603580001c13e521b200,0x1217080521a0ee,0x32531cedf2821e000000,0xc04b8000000001030,0x624b4505bcc063d83bf0,0xb66b01e1693300001a06,0xe884280000503f600000,0x1eb70904440140b02,0x6c000000001610058a19,0x44ff180eca9290000080,0xa60000000006044c0000,0,0,0x14529000000000613d9e,0x188fa2bb43710000090e,0xd9a0cd04d90000000000,0x185600000286,0x416081000000000500c0,0,0x6bb840000228860000,0x4104ea222c03d9602119,0x2cc000050e0e00000000,0xc,0x4d300000000000000e2b,0x88000048798000000003,0x17c0b000000e370800,0x488c0a03c00000042e,0,0xc093,0xc4f930b7c000000,0x2bb8239,0x80000000000000283b00,0x6aa3e0000204bc000,0x602ee00000000000005,0x8605d03e182340000000,0x60042a0d2,0xe112d04620000601afc7,0x5e800000000584cb42d2,0x800016c8080001802e00,0,0x78126000000001c,0xb45f8182000000000000,0x122788000028786,0x1244124f03ea0000000,0x1213880000,0x106a00000000005,0x4d00000c02ca84400000,0x2300a1100000000000,0x70064a2734a08,0x2a976000000000000000,0x5a99ed00f80001a00,0x200000a02fc10fa00000,0x931a0000000000000000,0xe56480000688c984c4,0x79041e0,0xf5a854164fd800006179,0x58490000000000811cd1,0x8a00000000000001022,0x81860,0,0xae000000,0x3903564b8f03,0xd0000000001494000000,0x613c80000382b341,0x79d034a0000000000000,0xa08d80000000000,0xe0250000,0,0x1211,0x380000c92e0000000002,0x82ece053800000000381,0xa600000000160e90ac00,0x408f8043cad45412e000,0x48b660000000000000,0,0x383cc00000000,0x1c4ea0058e0000000000,0x6845e80dba00a4282,0xe0000000000000000000,0x83698007800000000000,0x1008e80000,0x126ec380e9c0,0x128000140dc800000000,0x1e17f80,0x7021,0x3a1750000000004a5f60,0x576215500000a8d,0x790a21837f8000000000,0x12164800,0x120d9612ec000000000,0x4ad02b70000000,0x10126c24520000,0xa173b04b6000000,0,0xc111800000000000000,0x44b,0x688000aa11e250421540,0x123120000003,0x4202b80000000059b0a]) else (word80 [0x20000501,0xf5012d00000000000001,0xa87180000a0360041a00,0,0x48e5c0486000039,0x32800000058d69228000,0x1a22e000000001e,0x40980000000000000000,0x523bac8b13,0x5f9c4b1800000000000,0x401cc000000000,0x3227840,0x9f00000a12380001a04d,0x12980dd3610100,0xc0e8f05960180f81e,0xe000000000a035701b80,0x180e,0x28000000000000000000,0xa87df850564ba000,0x1a2d3000000000384cc,0,0x1e116c10100000,0x211ee000000,0x181488000,0x1a1440000000005102a0,0xa60de412c9c2c000,0x20e38,0x793e60000000,1,0x8820000000000000000,0xc729,0x120ca0000105e04a7f62,0x4c80000000008091b025,0x30019e2dee0000000000,0xa3ec00007091ff36,0x20830a00000000000000,0xc2d5800000000000,0x713480000000048190,0xc8838000040b18000000,0x8728000080d4,0x80000000000000000000,0x104bba83bc00000000,0xa,0xed80000000000000000,0x20228c38208bd800001,0x8498887a8000048b3000,0,0,0x4801a000000001e008,0x80000000000000000000,0xaee38000000007ba0,0xa0000100c3a12e80001e,0xa8600000000000000000,0x4905c000000000ab0a0,0,0x421c4,0,0x142a088179c0a3,0xd06060000013b2000028,0x9dd60a6b942000006024,0x2a38800000000000000,0x385ba000010201011,0x70000000000000000004,0xa394000000000c927800,0x52840000058452,0x28dc800000000000,0,0x8572000000000000000,0,0x6885e0000109db4,0x4243ac5c000028552000,0x4904540c40000160b38,0x4556800000497000,0x20d32a214000000000,0,0xc0eb800000000,0,0x5834200000841,0x582940,0,0x724a76d462,0x38d407000595c086000,0x1210800000000000000,0xe40b8000000,0x4008f6eca,0x36c22f4f828a4850a8,0x9000000000000000000,0x16103000016,0x2d200001936000001c01,0x68000144ae8000000002,0x8399618c000000000180,0x8600000000020dae807a,0,0xad1e296d,0x61b0c00006959c000000,0xe10c0000,0x1c09d000000000000000,0x2404c000,0,0,0x8254000000000,0,0x2010bc172000000000]))) else (if j<6 then (if j<5 then (word80 [0x3a2c600,0,0x114a6000000000000000,0,0xeb0680000000008cc40,0x85f000002bb80000,0,0x32f000000000000,0x703120000505de,0x683c200000000186,0xbaf134004979a539408c,0x8000000000000008d680,0x7803a000058de,0x20000000000000280140,0,0x16a3900001e4120,0x38b1e0000000,0x40496,0x6053c00,0x1a1afe034000000000,0x1a8efe06280000000011,0x54d00e20000000000000,0x394300,0x1221b00000a14,0x480000432f9810600000,0xe48ad13,0xb6000008500000000000,0,0x1c0b5883440000,0x20ad24090800014cda80,0x61400000000,0xc86700000e4d4281ce6,0x3e000000000238aac41,0xa0000020970000000002,0x105b00f681088e41e000,0x484d00000205d80001,0x40ad7810000006045800,0x3839c000000001092b,0x80000000000000000058,0x2d44058000016150f848,0xc0000000000000000000,0,0x6862b405c702c400000,0,0x283b2000000001,0x69467019800000000080,0xc800000000000000000,0x1424590557405069,0x99671e10aea0000590c,0x60000003540000182614,0x350a029fa50100000000,0x5064200000000148e68,0x1234f000000000203,0x16c0fe285aa000000000,0x442a0000000000000000,0x100e42ad1a0000,0,0x1005f8000,0x389146167800000,0,0x781ea00000000000000,0,0x504de,0xa56512b4440940000000,0x785dba61b,0x80001841ca02d0e82880,0x20170000000000930,0xd809a000000000000000,0x2c1e9021180000000,0x80e7634ff858000000,0x2566000000001c225000,0x100b900000000000000,0,0xe0b780001406f,0x80000000000000000000,0xe6bb800018176604e,0x9218c800000000395480,0,0,0x80882,0xa8000022bfa000000000,0x4944fca,0x9c302cc000000000a4be,0xa055a410280000a04200,0x5b3e1190014a80b70000,0x1a121000016151904896,0x14ba1aeda0cd784aa855,0x1f0417aeb4801a048f25,0x192260c8800000134000,0x113b8000000000,0,0x7056600000a0c80000,0x1621980,0x38075880f8000,0x180d8800000,0x1aad000000018,0x4aa60e00000000000006,0x4800000385fa0000000,0x20340000784ce,0xf0f10000000005140e60,0x6680001c08b000000000,0xa83500000884380,0x582c800000934]) else (word80 [0xd810,0x3ba000000001d1410000,0x65a000000000226100,0,0x1605b5,0xa2b600006846e64da000,0x14e306940c,0x4057000012eea8a90dc2,0x26da18a00004846980bc,0xc824f44b48009ae17ac2,0x104c17b98dee00005804,0x7c81ff937a0000000008,0x427581e6e30ad824a401,0xd80385c11e8000020258,0x2cd7fa158800,0xef722ad8000000000,0x60c00885600,0x9ce9033a1863bd1822e9,0x800000000202e6000020,0x5298b7f885c1244a8000,0x788640000481100,0xb600001008b80000000,0,0x1605b800,0xa6183108c,0x1e0f48000000,0,0xa22380,0x2fe00005060e00000843,0xbc0cb9842b415a601032,0x510893c4000000001a03,0x100001480a8000000002,0x2c68000000000c043a12,0xb0000000000000000000,0x1c44b5936f81,0x47e83e00000000014b25,0x1242400000000180e980,0x1002b625a800007a8e,0x124cbf83ce0000000000,0x4829d006,0xc0000000000000000000,0x784c60000000,0,0x280a7418fe031800,0x140cf,0xd050e000000000000022,0x17e00000000000000000,0x14180682622,0x27980e3807500001e89,0xfc9012c0990000000002,0x1b60000101498101903,0xca0000395a6e0ea80000,0x82f000,0x1c4be13df81652136,0xd80f0000060b00000000,0x1892b109e,0x40000304be20fb285908,0x93580000000000000000,4,0xa1c8861700001e0b0800,0x64b280000823b00000,0xc4aa00000c09668248c5,0x14000000000000000000,0x64c800000000078,0x13da70f39b0800000000,0x44d2800000000110a20,0x482e0acbc80000c04,0x10000000001030c611c0,0x8149000000000000,0x1061c000000000,0x6930b810d80001cb,0x75043e000058059421a,0x888e2000000000616080,0,0x104f5000000,0x1b1fc000000001806,0x8800000000083788032f,0x12fc0059ea0060000000,0x60e6800000000302ae,0xa3b641,0x5c00001a0ff78ad60000,0x403fa4edbe14a9a47a80,0x5088960e59048,0xacd4690027413f1017a0,0x41053415e00000000,0xac60000000000c87b7,0x13fc50f800000000500,0xde00000000000006a030,0x32a00005912400,0x48146eb23000000000,0,0x1270ca0535ab4f0000,0,0x85a000002891bee2,0xf01af724f1b888600003,0x2498817f000000000280,0x93883400001650f00001,0xf1336a4e1e0f00831400,0x38ae80000000000000,0x2037e000068848000000,0x1eaffa85cac04e8000,0x124c4000000000700720,0x20ce6007c000])) else (if j<7 then (word80 [0x24800000,0x1a11580000000,0x104248,0x1a13e800,0x4050da41b805ec,0xc0531051800000000100,0xe08000071381061a0174,0,0x3680000000078bf,0xea0c0800000000638b60,0x401,0xa0b8be00000000000000,0x14d47300bb7151000,0x1c071c84b8,0x4e2b80001680b500bcc0,0xb2a8007a1060859da8fa,0x91016000000000000000,0x1137904d400000000,0x24e9c841e00002bbae0,0x493fb814,0xaf284a00758000000004,0xad6c0000000000000000,0x6059a,0x222c9a051500f600,0x1217d000000000,0x38634000000001203c88,0x46a2371a061000000000,0x681c90,0xba80000000000000000,0x30b5569486,0x2a6000010037847d28b,0x444eeb00000000000000,0x5bb6c000079858c1,0x62985a6c506000000000,0x50139e8d800,0x1013b8055,0x8000000001c089e051c0,0x402a2000,0x29408,0,0,0xb4024045fa56528,0x69000000000514fc600f,0x2935da0f900442000000,0x604a,0x42009000006502800000,0x623160000620c4000,0x311020000105f600004,0x174000000000e2d1f83,0x6600004a848000010434,0x12c22a00c600,0,0x60bdc0332000051,0x3da0000000000000043d,0x20000400d20130121938,0x418d83f40000000018ef,0x58000000000000000000,0x140d7800,0x20be89d40a07c73b7b,0x43c794c800000000000,0x10191800000000,0x403f2000000000000000,0x5006e00007050,0x88edc002f5e94bc0e220,0x2a7f80000817,0xa000000000281dc00001,0x30a00000000000000000,0x58224000000000,0,0x728e66939,0x424a96003d0,0x11200003802800000000,0x4854b6057d86440,0x684d8000000000000,0,0x14938800000000000,0xe07b00000000000000,0xccda000000000583e320,0xfb800000000592ea0000,0xe11e0000022ec2a,0xc36ab68000000000000,0x1ae284819506c180000c,0x6f0000000002ad19e04,0x8b05a200000000000007,0x801c0000000000000000,0x7061e,0x180228000000,0x7e,0x40,0x70e18f0000000000000,0x4c3a60000000004,0x11d80000000000000000,0x107308,0,0x1804600000c30b80001,0xccff60238e5358000000,0x2e29005840000,0xb8ac000000000000062,0x2bca30a0000000005aa0,0x2000059c700000000008,0x36ba020a0000024c2000,0x1027800000000000000,0x15986103a8044215a800]) else (if j<8 then (word80 [0x1904cc017800,0x1416f80000415380000,0x140,0xd400001298180001c032,0x425e6000018454000000,0x70cc,0x74e2a202060000000000,0x1808,0x20000000000000000005,0x41320d6c24fca146800,0,0x70c1c00,0x78ad5015ea9c6e0b22,0x50c9e000000,0xc1665815600007816,0x2000480001e86980001a,0x175fb5004099a0574291,0x6e8282000000000e0958,0x18825800000000120,0x3800004850a0000682ad,0x6949084a360a18000000,0x82d4c8589e0ed,0xe4000000000000029,0x1f8407d8000000000000,6,0xc981af4e44880001250,0x800000000093b000001,0xea0000634de0000000,0x1421380000f16600000,0x120ca0000080,0x8580000601300001c0c7,0x5056e000000,0x180d60000000000000,0x304d7eedd800000,0x5103e0000091f2000,0x78afc00006a27c00001,0x1304c0f980001c14f800,0x181517885a,0x1e0,0x3f000012020000000000,0x7006c000061856000008,0x21400000000000000038,0x1c09ab015a000028aecc,0x6cc043320790b036000,0x2bb2600000000000000,0x580,0x49e4c080001692a80001,0x20e81834600000000181,0x19800010501e80f4e306,0xb138d88cc004f26e3300,0x3007e00000000,0x744e40,0x140a900000000,0x1c0280000106f65,0x54647d8000140bf683,0x570128094e60000785b6,0x103dd24,0xc780000221d00001843d,0xd4b43d15500000e51100,0x216e5025e00000000,0x160dc00000000000000a,0x8b000001a13480000000,0x581cae2b78000000000,0x12076000000000000,0xe02d80000000000001,0x221403bb400000000000,0x85cc0000,0x68e100000702ab816d50,0x624400a801a80421e2d7,0x5c18da84220000000000,0x72454000043b2a000,0x3005048afe0af681090,0x784,0x14000000000000000000,0,0x504e600007057c0000,0x61720a400000c0dd80,0,0x3c4d020371a9da0,0x28548000000000676,0x1b889c00000000000003,0x64aa214e8288e6ba185,0xa4000000000c00e00000,0xe0a5d000a00,0x1141184bc000000000,0x61046000000000000068,0x60a00000000000000000,0x20fff01e8c109800014,0x218783088077a0052c80,0x100001aee28000000002,0x81f2495a000000047402,0x92000000000000000000,0x2807884180000000,0x30638889e,0xf002e0000502bb802080,0x210f80000404b,0x20000000000000788e4e,0x92700001f07b5830e000,0x300e14107605e24eda8,0x604080000000,0x1c11f00000,0x2063a000000000a9]) else (word80 [0x10,0x47560eb41d5600000000,0xa11238ad80000000000,0x4985000b0416,0x180000c12c7138b400f8,0x182bf800,0x1a2c2,0,0,0x22608000000000000028,0x47fa9338000000000000,0xa1cf014b00000a,0x75180000605c80000000,0x48e1806168000121377,0x8863207ff90640000000,0x7812c,0xc0ae0000000000000000,0x160ac,0x705aee028b8034000000])))))
def g126D9 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x10308100519110308115,0x24002440c20450064440,0xc2052405009445103081,0x4900091440c108049120,0x51030500930084451030,0x814900091440c2040407,0x485103091054009f96db,0x19508a379506c1e003fe,0xa1fe50fea87f143fc41f,0xd20fe107f843fa21fc10])
def g126H9 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0xf,0x62874f000000008001f,0x410f0101059818700000,0x200702540051d008c,0x7401670747700000113e,0x4110000711ab08424660,0x4b0000f24f313a81677,0x253113ec444b050325aa,0x3cc07a42176570b74b0,0xe0746783d263565f5,0x2464181b556001300000,0,0x81090000707d00006,0x4e00007471d02652100,0xf1370000f11724764,0x17f6219103b845d20520,0x25200002068b87dd01e9,0x467000000000000b2758,0x262f11c402a655500000,0x65e4259000031660000d,0x170000d74c113c0000d,0x27d000000000000e01f0,0x806c8120000000000,0x4d0000d20d345c2,0x8690000f182c04525650,6,0x2740000000000000000a,0x2800000000705b00000,0x665008000000,0x8034126cd029b75d0,0x718116a42c5405c74e9,0x56b07f30403216004a5,0x36044f00000000b0814,0xdd564417c0000911f0,0x601c00000000a035b,0x664607cc01b201500006,0x1600700000000000000,0xa37b0000d247e1080,0x905c6037824174699,0x55817e0000000033476,0x41e00009063a00ef26db,0x751000b242a0000c439b,0x404a0410000000054700,0x251f41350000675c0,0x9112f6792,0x21350570000007ee061e,0x250704c9752706bb00f0,0x20141427185bd4290,0x6961a26b000000002,0x2c0000005d8075c0855,0x37a02480000000000000,0,0xa6780000f03e0,0xe087f1842875e12a7,0x381043000000000000e,0xc702d0000000000004,0x750000000001960d13b0,0x4445c058a2116,0x2ec85a1042c03200009,0x3a710a0000046500006,0x47000000000000e0393,0x300000b468a07660694,0x200000705fd874f07b0,0x10030000000042440,0xc543651a000000000,0x2005403da777d0720,0x1018397bf067b025a,0x149e04fb0237136574df,0x2271298049705e00002,0x51284413361000000006,0x240b24bb01de24a00005,0x1391077000000007542a,0x7393451000a57760000a,0x1994834000b215c55f9,0x65a06650310183706ee,0x97ac0605148000030480,0x5380090000145272450,0x115c1850000d17de360a,0x2400110000c0540000e,0x5a0000d06a00005086e,0x2190644186b01a70837,0x55e712d5138000000002,0x57900000000344000000,0x92141012700400060,0x33807900000,0x502f40448073c4500,0xf26a2082106d824ef,0x6f302b76710000712f3,0x180a249f359274192180,0x925b1002f0460000e,0x4640000c571807862510,0xd578c03f213fc10b6,0x27f2122660101120410,0xb16041851e1c5801e145,0x17061c00738240010e00,0x10a0c2c0808004784164,0xc6010010316023028000,0xc810604e80041c0030,0x228181041c4890214001])
def g126D10 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g126H10 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x434ca,0x8b08d98800794e444804,0xc48346390240004980aa,0xd8268a4092b300068980,0x2f42a848000000000313,0x229436809837010a3429,0x699e83f9274380000000,0x7940004a3800012d110,0x9a0002880004a1000232,0x80063881ad24fc149368,0x180040ab11b8474a8000,0xa8793800000000000419,0x433b492a98001aa5baeb,0x80120e884c3966c18041])
def g126L : Nat → Packing
  | 4 => (2,6,5,0,0,3,0,g126D4)
  | 5 => (194,5,5,0,0,11,0,g126D5)
  | 6 => (1106,4,5,0,0,14,0,g126D6)
  | 7 => (807,3,5,0,0,15,0,g126D7)
  | 8 => (136,2,5,0,0,13,0,g126D8)
  | 9 => (10,1,5,0,0,9,0,g126D9)
  | 10 => (1,0,5,0,0,0,0,g126D10)
  | _ => emptyPacking
def g126I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 5 1 0 g126H5
  | 6 => lookupWord 84 499 7 16 8 4 g126H6
  | 7 => lookupWord 480 2081 11 19 11 4 g126H7
  | 8 => lookupWord 361 3623 5 18 10 4 g126H8
  | 9 => lookupWord 76 457 7 16 8 4 g126H9
  | 10 => lookupWord 15 83 5 12 4 4 g126H10
  | _ => fun _ => none
def g126 : Forest := ⟨126,10,fun i => g126Y[i]?.getD (0,0),g126C,g126A,g126L,g126I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P4_0 : block g126 4 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g126B4 : block g126 4 0 2=true := g126P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P5_0 : block g126 5 0 96=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P5_96 : block g126 5 96 96=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P5_192 : block g126 5 192 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g126B5 : block g126 5 0 194=true := (@block_merge g126 5 0 96 98 g126P5_0 (@block_merge g126 5 96 96 2 g126P5_96 g126P5_192))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6_0 : block g126 6 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6_2 : block g126 6 2 52=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6_54 : block g126 6 54 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6_150 : block g126 6 150 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6_246 : block g126 6 246 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6_342 : block g126 6 342 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6_438 : block g126 6 438 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6_534 : block g126 6 534 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6_630 : block g126 6 630 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6_726 : block g126 6 726 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6_822 : block g126 6 822 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6_918 : block g126 6 918 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6_1014 : block g126 6 1014 92=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g126B6 : block g126 6 0 1106=true := (@block_merge g126 6 0 438 668 (@block_merge g126 6 0 150 288 (@block_merge g126 6 0 2 148 g126P6_0 (@block_merge g126 6 2 52 96 g126P6_2 g126P6_54)) (@block_merge g126 6 150 96 192 g126P6_150 (@block_merge g126 6 246 96 96 g126P6_246 g126P6_342))) (@block_merge g126 6 438 288 380 (@block_merge g126 6 438 96 192 g126P6_438 (@block_merge g126 6 534 96 96 g126P6_534 g126P6_630)) (@block_merge g126 6 726 192 188 (@block_merge g126 6 726 96 96 g126P6_726 g126P6_822) (@block_merge g126 6 918 96 92 g126P6_918 g126P6_1014))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7_0 : block g126 7 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7_7 : block g126 7 7 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7_103 : block g126 7 103 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7_199 : block g126 7 199 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7_295 : block g126 7 295 45=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7_340 : block g126 7 340 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7_436 : block g126 7 436 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7_532 : block g126 7 532 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7_628 : block g126 7 628 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7_724 : block g126 7 724 83=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g126B7 : block g126 7 0 807=true := (@block_merge g126 7 0 340 467 (@block_merge g126 7 0 103 237 (@block_merge g126 7 0 7 96 g126P7_0 g126P7_7) (@block_merge g126 7 103 96 141 g126P7_103 (@block_merge g126 7 199 96 45 g126P7_199 g126P7_295))) (@block_merge g126 7 340 192 275 (@block_merge g126 7 340 96 96 g126P7_340 g126P7_436) (@block_merge g126 7 532 96 179 g126P7_532 (@block_merge g126 7 628 96 83 g126P7_628 g126P7_724))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P8_0 : block g126 8 0 13=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P8_13 : block g126 8 13 51=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P8_64 : block g126 8 64 72=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g126B8 : block g126 8 0 136=true := (@block_merge g126 8 0 13 123 g126P8_0 (@block_merge g126 8 13 51 72 g126P8_13 g126P8_64))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P9_0 : block g126 9 0 10=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g126B9 : block g126 9 0 10=true := g126P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P10_0 : block g126 10 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g126B10 : block g126 10 0 1=true := g126P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126T : checkedTables g126 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g126 0 0 0 = true)
  · exact (rfl : block g126 1 0 0 = true)
  · exact (rfl : block g126 2 0 0 = true)
  · exact (rfl : block g126 3 0 0 = true)
  · exact g126B4
  · exact g126B5
  · exact g126B6
  · exact g126B7
  · exact g126B8
  · exact g126B9
  · exact g126B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126G : graphValid g126 (boundsBefore K93) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low126 : Lower true (varsX 126) (graphGoal 126) 11 := lower_forest (g:=g126) (i:=0) (hints:=18945072) (before_sound K93 V93) g126G g126T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K126 := extendKnown K93 11 [(126,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V126 : Known true K126 := extend_ok (m:=126) V93 low126 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255R : Impossible true graph 12 sevenInputs.toFinset := by
  rw [show graph = graphGoal 255 by decide +kernel]
  exact cut_root (m:=255) (before_sound K126 V126) (129,0,126,0,11) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_meta_116533

open PEqualNP.Outside.L_meta_116533 in
theorem PEqualNP.Outside.L_meta_116533 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fit _ correct
  exact replaceShort g255R gates o fit correct

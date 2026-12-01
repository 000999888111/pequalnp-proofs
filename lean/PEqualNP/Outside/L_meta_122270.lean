import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The graph, restrictions and all search certificates below are for L_meta_122270.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below. The two root certificates here cover the unpinned graph.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_122270
open PEqualNP.CircuitLowerBounds
def natLimbs (xs : List Nat) : Nat := xs.foldl (fun a n => (a <<< 80) + n) 0
def bitLimbs {n : Nat} (xs : List Nat) : BitVec n := BitVec.ofNat n (natLimbs xs)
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

def inputs : List Sig := [(bitLimbs [0xaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa]),(bitLimbs [0xcccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc]),(bitLimbs [0xf0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0]),(bitLimbs [0xff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00]),(bitLimbs [0xffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000]),(bitLimbs [0xffffffff,0xffffffff0000,0xffffffff00000000,0xffffffff00000000ffff,0xffff00000000ffffffff,0xffffffff0000,0xffffffff00000000]),(bitLimbs [0xffffffff,0xffffffff000000000000,0xffffffffffffffff,65535,0xffffffffffff00000000,0xffffffffffff,0xffff0000000000000000]),(bitLimbs [0xffffffff,0xffffffffffffffffffff,0xffff0000000000000000,65535,0xffffffffffffffffffff,0xffffffff000000000000,0]),(bitLimbs [0xffffffff,0xffffffffffffffffffff,0xffffffffffffffffffff,0xffffffffffffffff0000,0,0,0])]
def graph : Sig := (bitLimbs [0xffffffff,0xffffffffffffffffffff,0xfffefffffffffffefffc,0xfffefefeffaaaa00ffff,0xffffffffffffffffffff,0xfffffffefffffffffffe,0xfffcfffefefeffaaaa00])
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 3) || (x 0 && x 4) || (x 3 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 5 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)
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
  (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 5 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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
  | 0 => (natLimbs [0x1000000000000,0x10000000000000001,65536,4294967296,0x1000000000000,0x10000000000000001])
  | 1 => (natLimbs [0x10000000000000000,65536,0,0x1000000000000,1])
  | 2 => (natLimbs [1,65536,0,0,0x10000000000000001])
  | 3 => (natLimbs [65536,0,0,1])
  | 4 => (natLimbs [4294967296,0x1000000000000,0x10000000000000001])
  | 5 => (natLimbs [0x1000000000000,1])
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
  (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 5 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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



def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[⟨.or,[7,5]⟩,⟨.or,[7,0]⟩,⟨.or,[6,0]⟩,⟨.or,[4,3]⟩,⟨.or,[2,1]⟩,⟨.or,[10,4]⟩,⟨.or,[5,11]⟩,⟨.or,[10,12]⟩,⟨.and,[9,14]⟩,⟨.and,[13,3]⟩,⟨.and,[8,15]⟩,⟨.and,[6,12]⟩,⟨.or,[16,17]⟩,⟨.or,[20,18]⟩,⟨.or,[21,19]⟩], 22⟩

theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 8 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 15 := rfl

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

def lowRow (i : Fin 8) : Row := Fin.ofNat 512 (1 <<< ([3, 5, 5, 0, 0, 0, 1, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 8) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< ([3, 5, 5, 0, 0, 0, 1, 0] : List Nat).getD i.val 0))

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
    (lower : Impossible true graph 13 sevenInputs.toFinset) (gates : List Gate) (o : Nat)
    (fit : ∀ g ∈ gates, (g.op=GateOp.and ∨ g.op=GateOp.or ∨ g.op=GateOp.not) ∧ g.inputs.length≤2)
    (correct : ∀ x : Fin 8 → Bool, (Circuit.mk gates o).eval (List.ofFn x)=target x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) ∧
       gs.length≤gates.length ∧ ∀ x : Fin 8 → Bool, (Circuit.mk gs out).eval (List.ofFn x)=target x := by
  classical
  by_cases big : 15 ≤ gates.length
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
def g25Y : Array (Bits × Bits) := #[((bitLimbs [0x3ff63ff63ff63ff63f,0xf63ff63ff63ff63ff63f]),(bitLimbs [0x492049204920492049,0x20492049204920492049])),(0x0,0x0),(0x0,0x0),((bitLimbs [0xc7fbc7fbc7fbc7fbc7,0xfbc7fbc7fbc7fbc7fbc7]),(bitLimbs [0x924092409240924092,0x40924092409240924092])),((bitLimbs [0xf8fdf8fdf8fdf8fdf8,0xfdf8fdf8fdf8fdf8fdf8]),(bitLimbs [0x248124812481248124,0x81248124812481248124])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g25C : List ColumnInfo := []
def g25A : List (List Nat) := [[],[67],[48],[48,64],[64,48],[64]]
def g25D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7
def g25L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g25D3)
  | _ => emptyPacking
def g25I (_ _ : Nat) : Option (Nat × Nat) := none
def g25 : Forest := ⟨25,3,fun i => g25Y[i]?.getD (0,0),g25C,g25A,g25L,g25I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g25P3_0 : block g25 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g25B3 : block g25 3 0 1=true := g25P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g25T : checkedTables g25 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g25 0 0 0 = true)
  · exact (rfl : block g25 1 0 0 = true)
  · exact (rfl : block g25 2 0 0 = true)
  · exact g25B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g25G : graphValid g25 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low25 : Lower true (varsX 25) (graphGoal 25) 4 := lower_forest (g:=g25) (i:=0) (hints:=3) (before_sound [] baseKnown) g25G g25T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K25 := extendKnown [] 4 [(25,[]),(98,[16,83,100]),(100,[32,16,83,100]),(137,[116,84,101]),(145,[67,115,83,101]),(152,[48,16,33,66,114,82,101]),(161,[83,116,100]),(162,[16,83,116,100]),(194,[16,99,116,83,84]),(200,[48,16,33,98,116,82,84]),(224,[80,16,33,99,116])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V25 : Known true K25 := extend_ok (m:=25) baseKnown low25 (by decide +kernel)
def g43Y : Array (Bits × Bits) := #[((bitLimbs [0xe6de3fff03fff1ffe6,0xde3fff03fff1ffe6de3f]),(bitLimbs [0x648490a2850240206,0x48490a28502402064849])),((bitLimbs [0x19e9c0fffc07fe3f19,0xe9c0fffc07fe3f19e9c0]),(bitLimbs [0x50e8db2c3161408450,0xe8db2c3161408450e8db])),(0x0,0x0),((bitLimbs [0xece607fffff8003fec,0xe607fffff8003fece607]),(bitLimbs [0x8a7b6b04185892808,0xa7b6b04185892808a7b6])),(0x0,0x0),((bitLimbs [0x1b3df8ffffffffc01b,0x3df8ffffffffc01b3df8]),(bitLimbs [0x891524c08206003089,0x1524c082060030891524])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g43C : List ColumnInfo := []
def g43A : List (List Nat) := [[],[80,49]]
def g43D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xf
def g43L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g43D3)
  | _ => emptyPacking
def g43I (_ _ : Nat) : Option (Nat × Nat) := none
def g43 : Forest := ⟨43,3,fun i => g43Y[i]?.getD (0,0),g43C,g43A,g43L,g43I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43P3_0 : block g43 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g43B3 : block g43 3 0 1=true := g43P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43T : checkedTables g43 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g43 0 0 0 = true)
  · exact (rfl : block g43 1 0 0 = true)
  · exact (rfl : block g43 2 0 0 = true)
  · exact g43B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43G : graphValid g43 (boundsBefore K25) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low43 : Lower true (varsX 43) (graphGoal 43) 4 := lower_forest (g:=g43) (i:=0) (hints:=83) (before_sound K25 V25) g43G g43T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K43 := extendKnown K25 4 [(43,[]),(51,[67]),(75,[96,16,49,83]),(90,[48,32,66,101]),(113,[80,65,33,99]),(120,[96,65,32,83])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V43 : Known true K43 := extend_ok (m:=43) V25 low43 (by decide +kernel)
def g57Y : Array (Bits × Bits) := #[((bitLimbs [0xfd5b8fff83fffff3fa,0xb71fff07ffffe7f56e3f]),(bitLimbs [0x92410820802000,0x1248210410040000249])),(0x0,0x0),(0x0,0x0),((bitLimbs [0x3bac71fffc0fc7fc77,0x58e3fff81f8ff8eeb1c7]),(bitLimbs [0x818d24921241124103,0x1a492424822482063492])),((bitLimbs [0xc6b47e3ffff007ff8d,0x68fc7fffe00fff1ad1f8]),(bitLimbs [0x16324924208a24802c,0x6492484114490058c924])),((bitLimbs [0x64f803ffffff8000c,0x9f007ffffff000193e00]),(bitLimbs [0x264f6db8430c070a4c,0x9edb7086180e14993db6])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g57C : List ColumnInfo := [(32,0,25,0,4)]
def g57A : List (List Nat) := [[],[67]]
def g57D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g57L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g57D4)
  | _ => emptyPacking
def g57I (_ _ : Nat) : Option (Nat × Nat) := none
def g57 : Forest := ⟨57,4,fun i => g57Y[i]?.getD (0,0),g57C,g57A,g57L,g57I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g57P4_0 : block g57 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g57B4 : block g57 4 0 1=true := g57P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g57T : checkedTables g57 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g57 0 0 0 = true)
  · exact (rfl : block g57 1 0 0 = true)
  · exact (rfl : block g57 2 0 0 = true)
  · exact (rfl : block g57 3 0 0 = true)
  · exact g57B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g57G : graphValid g57 (boundsBefore K43) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low57 : Lower true (varsX 57) (graphGoal 57) 5 := lower_forest (g:=g57) (i:=0) (hints:=3) (before_sound K43 V43) g57G g57T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K57 := extendKnown K43 5 [(57,[]),(89,[48,101]),(99,[80,33,49,100]),(106,[96,16,49,84,67]),(139,[112,33,65,48,49,81,101]),(147,[112,33,49,16,81,101]),(154,[112,16,81,101]),(170,[112,16,49,84,67,100]),(178,[112,16,49,84,99]),(184,[112,16,33,98]),(195,[112,33,49,100,80]),(209,[112,48,101,83]),(210,[112,16,49,100,84,83]),(240,[112,16,33,83,100,67,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V57 : Known true K57 := extend_ok (m:=57) V43 low57 (by decide +kernel)
def g102Y : Array (Bits × Bits) := #[(0x0,0x0),((bitLimbs [0xfe7d01c7fc0fc7cfe7,0xd01c7fc0fc7cfe7d01c7]),(bitLimbs [0x51d124928a290a051,0xd124928a290a051d1249])),((bitLimbs [0x3f8b8e38fff007f3f8,0xb8e38fff007f3f8b8e38]),(bitLimbs [0x884b924930c3210884,0xb924930c3210884b9249])),(0x0,0x0),(0x0,0x0),((bitLimbs [0x3fe7703ffffff803fe,0x7703ffffff803fe7703f]),(bitLimbs [0x100024924104020100,0x2492410402010002492])),((bitLimbs [0xc018ffc0fffffffc01,0x8ffc0fffffffc018ffc0]),(bitLimbs [0x200049248208040200,0x4924820804020004924])),(0x0,0x0),(0x0,0x0)]
def g102C : List ColumnInfo := [(2,0,100,0,4)]
def g102A : List (List Nat) := [[],[101],[33],[33,101]]
def g102D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g102L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g102D4)
  | _ => emptyPacking
def g102I (_ _ : Nat) : Option (Nat × Nat) := none
def g102 : Forest := ⟨102,4,fun i => g102Y[i]?.getD (0,0),g102C,g102A,g102L,g102I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g102P4_0 : block g102 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g102B4 : block g102 4 0 1=true := g102P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g102T : checkedTables g102 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g102 0 0 0 = true)
  · exact (rfl : block g102 1 0 0 = true)
  · exact (rfl : block g102 2 0 0 = true)
  · exact (rfl : block g102 3 0 0 = true)
  · exact g102B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g102G : graphValid g102 (boundsBefore K57) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low102 : Lower true (varsX 102) (graphGoal 102) 5 := lower_forest (g:=g102) (i:=0) (hints:=17827152) (before_sound K57 V57) g102G g102T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K102 := extendKnown K57 5 [(163,[32,16,118]),(169,[16,48,82,32,118]),(177,[16,64,82,50,48,118]),(201,[16,98,50,83,117]),(202,[50,101,117]),(216,[65,98,49,50,83,117]),(225,[16,98,50,67,116]),(232,[49,82,66,100,116])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V102 : Known true K102 := extend_ok (m:=102) V57 low102 (by decide +kernel)
def g153Y : Array (Bits × Bits) := #[((bitLimbs [0xdf7ec03c3ffe0fbefd,0x80787ffc1f7dfb00f0ff]),(bitLimbs [0x820404444444210408,0x8888888420810111111])),(0x0,0x0),(0x0,0x0),((bitLimbs [0x1fbf43c3c3fff03f7e,0x878787ffe07efd0f0f0f]),(bitLimbs [0x40808888888420810,0x11111110841020222222])),((bitLimbs [0xe03fbc03fc3fffc07f,0x7807f87fff80fef00ff0]),(bitLimbs [0x81011111110841020,0x22222221082040444444])),(0x0,0x0),(0x0,0x0),((bitLimbs [0xffc03ffc003fffff80,0x7ff8007fffff00fff000]),(bitLimbs [0x102022222221082040,0x44444442104080888888])),(0x0,0x0)]
def g153C : List ColumnInfo := [(1,0,152,0,4),(8,0,145,0,4),(16,0,137,0,4),(128,0,25,0,4)]
def g153A : List (List Nat) := [[],[116],[67],[67,115],[115,67],[115],[48],[48,116],[48,64],[48,64,112],[48,112,64],[48,112],[64,48],[64,48,115],[64],[64,112],[64,115],[64,115,48],[112,48,67],[112,48],[112,64],[112],[112,67,48],[112,67]]
def g153D3 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [32808,0x23ea6a1221e12148110])
def g153D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x609085870,0x2fd0910bd42443e48110])
def g153H4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x13
def g153D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xd1027d10
def g153H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x2c00052fe1c40,0x2b9010071801448])
def g153D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3904f
def g153H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x12000000058801,0x2082000010a000000050])
def g153L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g153D3)
  | 4 => (3,2,2,0,0,5,0,g153D4)
  | 5 => (1,1,2,0,0,0,0,g153D5)
  | 6 => (1,0,2,0,0,0,0,g153D6)
  | _ => emptyPacking
def g153I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 2 0 5 1 0 g153H4
  | 5 => lookupWord 2 23 2 9 2 3 g153H5
  | 6 => lookupWord 1 23 0 9 0 5 g153H6
  | _ => fun _ => none
def g153 : Forest := ⟨153,6,fun i => g153Y[i]?.getD (0,0),g153C,g153A,g153L,g153I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g153P3_0 : block g153 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g153B3 : block g153 3 0 2=true := g153P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g153P4_0 : block g153 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g153B4 : block g153 4 0 3=true := g153P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g153P5_0 : block g153 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g153B5 : block g153 5 0 1=true := g153P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g153P6_0 : block g153 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g153B6 : block g153 6 0 1=true := g153P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g153T : checkedTables g153 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g153 0 0 0 = true)
  · exact (rfl : block g153 1 0 0 = true)
  · exact (rfl : block g153 2 0 0 = true)
  · exact g153B3
  · exact g153B4
  · exact g153B5
  · exact g153B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g153G : graphValid g153 (boundsBefore K102) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low153 : Lower true (varsX 153) (graphGoal 153) 7 := lower_forest (g:=g153) (i:=0) (hints:=3) (before_sound K102 V102) g153G g153T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K153 := extendKnown K102 7 [(153,[]),(226,[16,83,100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V153 : Known true K153 := extend_ok (m:=153) V102 low153 (by decide +kernel)
def g59Y : Array (Bits × Bits) := #[((bitLimbs [0xf007ffff87fff007ff,0xfffffffa0dce40f83ff]),(bitLimbs [0xa05014011000a0500a,0x20100082201824108421])),((bitLimbs [0xfff801fff87ffff800,0xff87fc03373b3f00000]),(bitLimbs [0xc261582a010ac060ac,0x40a109082171b2739ce7])),(0x0,0x0),((bitLimbs [0xfffffe00007fffffff,0xf0007ffccfd11c007c1f]),(bitLimbs [0x80608c2223048230,0x4c22200c2c118a5294a])),((bitLimbs [0x7fffffff,0xffff80004d2fe8007fe0]),(bitLimbs [0xb058130444c0904c0,0x9004c100d26c14a5294])),((bitLimbs [0xffffffffff80000000,0x33aa61bff8000]),(bitLimbs [0xc0601c000700e0700,0x8e0470211a86098c6318])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g59C : List ColumnInfo := [(0,2,25,32,5),(2,0,57,0,5),(32,2,25,0,4),(8,0,51,0,4),(16,0,43,0,4)]
def g59A : List (List Nat) := [[],[67]]
def g59D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x57d4d20
def g59D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [24712,0x480e140fd32fe20fd20])
def g59H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xe
def g59D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x18d09f
def g59H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [12,0x200500da000000160200])
def g59L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g59D4)
  | 5 => (3,1,3,0,0,5,0,g59D5)
  | 6 => (1,0,3,0,0,0,0,g59D6)
  | _ => emptyPacking
def g59I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g59H5
  | 6 => lookupWord 1 13 0 7 2 1 g59H6
  | _ => fun _ => none
def g59 : Forest := ⟨59,6,fun i => g59Y[i]?.getD (0,0),g59C,g59A,g59L,g59I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P4_0 : block g59 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B4 : block g59 4 0 1=true := g59P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P5_0 : block g59 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B5 : block g59 5 0 3=true := g59P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P6_0 : block g59 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B6 : block g59 6 0 1=true := g59P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59T : checkedTables g59 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g59 0 0 0 = true)
  · exact (rfl : block g59 1 0 0 = true)
  · exact (rfl : block g59 2 0 0 = true)
  · exact (rfl : block g59 3 0 0 = true)
  · exact g59B4
  · exact g59B5
  · exact g59B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59G : graphValid g59 (boundsBefore K153) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low59 : Lower true (varsX 59) (graphGoal 59) 7 := lower_forest (g:=g59) (i:=0) (hints:=83) (before_sound K153 V153) g59G g59T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K59 := extendKnown K153 7 [(59,[]),(91,[48,101]),(115,[80,65,49,99]),(122,[96,65,32,49,83])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V59 : Known true K59 := extend_ok (m:=59) V153 low59 (by decide +kernel)
def g107Y : Array (Bits × Bits) := #[((bitLimbs [0xffc01ff0ff0ffc03f,0xfff0ffff35d6430000ff]),(bitLimbs [0x282a140a202282a2a1,0x50220820148643999999])),((bitLimbs [0xffffe000fffffffc0,0x1fff0ff0d4353900ff00]),(bitLimbs [0x40b0182c41400b0305,0x81402042903511333333])),(0x0,0x0),((bitLimbs [0xffffffff000ffffff,0xe0000fff2bb5260f000f]),(bitLimbs [0x82c0a0b005842c0406,0x58442802b3120666666])),(0x0,0x0),((bitLimbs [0xf00000000000ffffff,0xfffff000134bf8f00ff0]),(bitLimbs [0x300c0c08608300808,0x6000304034828444444])),((bitLimbs [0xffffffffffff000000,0xcea8c5fff000]),(bitLimbs [0xc0301000800c03030,0x18088c084480c4888888])),(0x0,0x0),(0x0,0x0)]
def g107C : List ColumnInfo := [(1,0,106,0,5)]
def g107A : List (List Nat) := [[],[48,101]]
def g107D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g107L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g107D5)
  | _ => emptyPacking
def g107I (_ _ : Nat) : Option (Nat × Nat) := none
def g107 : Forest := ⟨107,5,fun i => g107Y[i]?.getD (0,0),g107C,g107A,g107L,g107I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107P5_0 : block g107 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g107B5 : block g107 5 0 1=true := g107P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107T : checkedTables g107 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g107 0 0 0 = true)
  · exact (rfl : block g107 1 0 0 = true)
  · exact (rfl : block g107 2 0 0 = true)
  · exact (rfl : block g107 3 0 0 = true)
  · exact (rfl : block g107 4 0 0 = true)
  · exact g107B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107G : graphValid g107 (boundsBefore K59) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low107 : Lower true (varsX 107) (graphGoal 107) 6 := lower_forest (g:=g107) (i:=0) (hints:=16777299) (before_sound K59 V59) g107G g107T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K107 := extendKnown K59 6 [(107,[]),(121,[80,65,33,99])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V107 : Known true K107 := extend_ok (m:=107) V59 low107 (by decide +kernel)
def g155Y : Array (Bits × Bits) := #[((bitLimbs [0xfe1ff00ff87f87ffc0,0x7fc7ffffd3b94000f0ff]),(bitLimbs [0x1440a0a05101100285,0x2902008418941111111])),((bitLimbs [0x1ffff0007ff87fff,0x8007f1fc231ee00f0000]),(bitLimbs [0x588ac4c5622a012b06,0x2b214491231ee7777777])),(0x0,0x0),((bitLimbs [0x1fffffff80007fff,0xfff801ff9c1f30f00f0f]),(bitLimbs [0x61030101800c220c08,0xc0188201c1602222222])),((bitLimbs [0xffe000000000007fff,0xfffffe000be4bf000ff0]),(bitLimbs [0x800c06060430443010,0x300200c20260b4444444])),(0x0,0x0),(0x0,0x0),((bitLimbs [0xffffffffffffff8000,0x6442cffff000]),(bitLimbs [0x1008080040004020,0x40040100000008888888])),(0x0,0x0)]
def g155C : List ColumnInfo := [(2,0,153,0,7)]
def g155A : List (List Nat) := [[],[67],[48],[48,64],[64,48],[64]]
def g155D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g155L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g155D7)
  | _ => emptyPacking
def g155I (_ _ : Nat) : Option (Nat × Nat) := none
def g155 : Forest := ⟨155,7,fun i => g155Y[i]?.getD (0,0),g155C,g155A,g155L,g155I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g155P7_0 : block g155 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g155B7 : block g155 7 0 1=true := g155P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g155T : checkedTables g155 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g155 0 0 0 = true)
  · exact (rfl : block g155 1 0 0 = true)
  · exact (rfl : block g155 2 0 0 = true)
  · exact (rfl : block g155 3 0 0 = true)
  · exact (rfl : block g155 4 0 0 = true)
  · exact (rfl : block g155 5 0 0 = true)
  · exact (rfl : block g155 6 0 0 = true)
  · exact g155B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g155G : graphValid g155 (boundsBefore K107) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low155 : Lower true (varsX 155) (graphGoal 155) 8 := lower_forest (g:=g155) (i:=0) (hints:=115) (before_sound K107 V107) g155G g155T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K155 := extendKnown K107 8 [(155,[]),(242,[16,64,32,83,98,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V155 : Known true K155 := extend_ok (m:=155) V107 low155 (by decide +kernel)
def g171Y : Array (Bits × Bits) := #[((bitLimbs [0xfe1ff00ff87f87ffc0,0x7fff8fffd8b95000f0ff]),(bitLimbs [0x1440a0a05101100285,0x5012008488941111111])),((bitLimbs [0x1ffff0007ff87fff,0x807ff1fc2b1e600f0f00]),(bitLimbs [0x5882c0c1620a010b06,0x160a0411291e43333333])),(0x0,0x0),((bitLimbs [0x1fffffff80007fff,0xff8001ff941fb0f0000f]),(bitLimbs [0x610b0505802c222c08,0x182c48a01416b6666666])),(0x0,0x0),((bitLimbs [0xffe000000000007fff,0xfffffe000be4bf000ff0]),(bitLimbs [0x800c06060430443010,0x203000c20260b4444444])),(0x0,0x0),((bitLimbs [0xffffffffffffff8000,0x6442cffff000]),(bitLimbs [0x1008080040004020,0x40400100000008888888])),(0x0,0x0)]
def g171C : List ColumnInfo := [(1,0,170,0,5),(2,0,169,0,5),(8,0,163,0,5),(32,0,139,0,5)]
def g171A : List (List Nat) := [[],[80,49]]
def g171D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x4e09f
def g171L : Nat → Packing
  | 6 => (1,0,2,0,0,0,0,g171D6)
  | _ => emptyPacking
def g171I (_ _ : Nat) : Option (Nat × Nat) := none
def g171 : Forest := ⟨171,6,fun i => g171Y[i]?.getD (0,0),g171C,g171A,g171L,g171I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g171P6_0 : block g171 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g171B6 : block g171 6 0 1=true := g171P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g171T : checkedTables g171 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g171 0 0 0 = true)
  · exact (rfl : block g171 1 0 0 = true)
  · exact (rfl : block g171 2 0 0 = true)
  · exact (rfl : block g171 3 0 0 = true)
  · exact (rfl : block g171 4 0 0 = true)
  · exact (rfl : block g171 5 0 0 = true)
  · exact g171B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g171G : graphValid g171 (boundsBefore K155) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low171 : Lower true (varsX 171) (graphGoal 171) 7 := lower_forest (g:=g171) (i:=0) (hints:=83) (before_sound K155 V155) g171G g171T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K171 := extendKnown K155 7 [(171,[]),(179,[67]),(203,[96,16,49,83]),(218,[48,32,66,101]),(241,[80,65,33,99]),(248,[96,65,32,83])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V171 : Known true K171 := extend_ok (m:=171) V155 low171 (by decide +kernel)
def g185Y : Array (Bits × Bits) := #[((bitLimbs [0x3fc7f807f8ff1ffe0,0x7fffffcfd609000ff0ff]),(bitLimbs [0x80801010100200041,0x2040080000011111111])),(0x0,0x0),(0x0,0x0),((bitLimbs [0xfc007fff800ffe1fff,0x80fe3ff1cdec00f00f0f]),(bitLimbs [0x109112121222404482,0x240889040cac22222222])),((bitLimbs [0x7ffffff0001fff,0xff003ffe31e30f000ff0]),(bitLimbs [0xa12224242404848904,0x8511200b14344444444])),((bitLimbs [0xffff80000000001fff,0xffffc0003b98f000f000]),(bitLimbs [0xc1c038383847090e08,0x30601c293b9866666666])),(0x0,0x0),((bitLimbs [0xffffffffffffffe000,0x2816ffff0000]),(bitLimbs [0x20040404008001010,0x40802000000088888888])),(0x0,0x0)]
def g185C : List ColumnInfo := [(32,0,153,0,7)]
def g185A : List (List Nat) := [[],[67],[112],[112,67]]
def g185D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g185L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g185D7)
  | _ => emptyPacking
def g185I (_ _ : Nat) : Option (Nat × Nat) := none
def g185 : Forest := ⟨185,7,fun i => g185Y[i]?.getD (0,0),g185C,g185A,g185L,g185I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g185P7_0 : block g185 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g185B7 : block g185 7 0 1=true := g185P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g185T : checkedTables g185 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g185 0 0 0 = true)
  · exact (rfl : block g185 1 0 0 = true)
  · exact (rfl : block g185 2 0 0 = true)
  · exact (rfl : block g185 3 0 0 = true)
  · exact (rfl : block g185 4 0 0 = true)
  · exact (rfl : block g185 5 0 0 = true)
  · exact (rfl : block g185 6 0 0 = true)
  · exact g185B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g185G : graphValid g185 (boundsBefore K171) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low185 : Lower true (varsX 185) (graphGoal 185) 8 := lower_forest (g:=g185) (i:=0) (hints:=3) (before_sound K171 V171) g185G g185T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K185 := extendKnown K171 8 [(185,[]),(217,[48,101]),(227,[80,33,49,100]),(234,[96,16,49,84,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V185 : Known true K185 := extend_ok (m:=185) V171 low185 (by decide +kernel)
def g186Y : Array (Bits × Bits) := #[(0x0,0x0),((bitLimbs [0xffc00ff87fc3fff00,0xffffffe257e300007fe0]),(bitLimbs [0x20a82a051048802a2a,0xa12004a546306318c63])),(0x0,0x0),((bitLimbs [0xfffff0007ffc3ffff,0xff1ffd9276c00f801f]),(bitLimbs [0x42308c262110088c0c,0x4c0444811226ca5294a5])),((bitLimbs [0xffffffff80003ffff,0xff001ffce8f541f0001f]),(bitLimbs [0x84c130480261113030,0x10588900e8d114a5294a])),((bitLimbs [0xf0000000000003ffff,0xffffe0005f98fe0003e0]),(bitLimbs [0x701c070438221c040,0x60600e100b98d8c6318c])),(0x0,0x0),((bitLimbs [0xfffffffffffffc0000,0x3280bbffffc00]),(bitLimbs [0x80200800400020080,0x80801000000021084210])),(0x0,0x0)]
def g186C : List ColumnInfo := [(2,0,184,0,5),(8,0,178,0,5),(16,0,170,0,5),(32,0,154,0,5),(24,0,162,0,4),(34,0,152,0,4)]
def g186A : List (List Nat) := [[],[67],[49,84],[49,81,65],[65,49,83],[65,83],[81],[81,67]]
def g186D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x31826f625474,0x9bd89544426d6215110])
def g186D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x8118204c10001,0x882188201161080d176b,0xcc8d018160c02faa3a07,0x7d4d40bfa8a81fb40502,0xfea8885f95110beaa221,0x7c54443f2808857d4d40])
def g186H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [51456,0xc0000000f10000286200])
def g186D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [8943076675,0x540a0380ff40fd40fd10])
def g186H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [16,0xc19490000026400b0c2,0x114d97002d4705c77091,0x1d21c581000000009055])
def g186D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1605f
def g186H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x2c200002b25,0x40044801240000764000,0x20000000ba0078000000,0x58a5001c4004])
def g186L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g186D4)
  | 5 => (10,2,3,0,0,7,0,g186D5)
  | 6 => (3,1,3,0,0,6,0,g186D6)
  | 7 => (1,0,3,0,0,0,0,g186D7)
  | _ => emptyPacking
def g186I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 13 0 8 2 2 g186H5
  | 6 => lookupWord 4 23 4 10 4 2 g186H6
  | 7 => lookupWord 3 31 1 9 2 3 g186H7
  | _ => fun _ => none
def g186 : Forest := ⟨186,7,fun i => g186Y[i]?.getD (0,0),g186C,g186A,g186L,g186I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g186P4_0 : block g186 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g186B4 : block g186 4 0 3=true := g186P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g186P5_0 : block g186 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g186P5_1 : block g186 5 1 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g186B5 : block g186 5 0 10=true := (@block_merge g186 5 0 1 9 g186P5_0 g186P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g186P6_0 : block g186 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g186B6 : block g186 6 0 3=true := g186P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g186P7_0 : block g186 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g186B7 : block g186 7 0 1=true := g186P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g186T : checkedTables g186 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g186 0 0 0 = true)
  · exact (rfl : block g186 1 0 0 = true)
  · exact (rfl : block g186 2 0 0 = true)
  · exact (rfl : block g186 3 0 0 = true)
  · exact g186B4
  · exact g186B5
  · exact g186B6
  · exact g186B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g186G : graphValid g186 (boundsBefore K185) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low186 : Lower true (varsX 186) (graphGoal 186) 8 := lower_forest (g:=g186) (i:=0) (hints:=269697104) (before_sound K185 V185) g186G g186T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K186 := extendKnown K185 8 [(186,[]),(211,[32,16,49,100,84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V186 : Known true K186 := extend_ok (m:=186) V185 low186 (by decide +kernel)
def g233Y : Array (Bits × Bits) := #[((bitLimbs [0xfe1fe03fc3fc3ffc,0x7f1fc7ffed2d400703f]),(bitLimbs [0x420448489089088109,0x10240922021254492492])),(0x0,0x0),(0x0,0x0),((bitLimbs [0xff001fffc003ffc3ff,0xf801ffff1dd9250381c7]),(bitLimbs [0x142882810510500850,0x2148500441c121249249])),(0x0,0x0),((bitLimbs [0x1ffffffc0003ff,0xfffe007fe064f31c0e38]),(bitLimbs [0x183103020600611060,0x418062080864a1249249])),((bitLimbs [0xffffe00000000003ff,0xffffff80003b4be00fc0]),(bitLimbs [0x60400c0c1821822181,0x82008030901a4a492492])),((bitLimbs [0xfffffffffffffffc00,0x30628fff000]),(bitLimbs [0x808010102002000202,0x4010040000000924924])),(0x0,0x0)]
def g233C : List ColumnInfo := [(1,0,232,0,5)]
def g233A : List (List Nat) := [[],[83],[48,101],[48,96,80],[80,48,99],[80,99],[96],[96,83]]
def g233D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g233L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g233D5)
  | _ => emptyPacking
def g233I (_ _ : Nat) : Option (Nat × Nat) := none
def g233 : Forest := ⟨233,5,fun i => g233Y[i]?.getD (0,0),g233C,g233A,g233L,g233I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g233P5_0 : block g233 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g233B5 : block g233 5 0 1=true := g233P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g233T : checkedTables g233 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g233 0 0 0 = true)
  · exact (rfl : block g233 1 0 0 = true)
  · exact (rfl : block g233 2 0 0 = true)
  · exact (rfl : block g233 3 0 0 = true)
  · exact (rfl : block g233 4 0 0 = true)
  · exact g233B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g233G : graphValid g233 (boundsBefore K186) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low233 : Lower true (varsX 233) (graphGoal 233) 6 := lower_forest (g:=g233) (i:=0) (hints:=50331651) (before_sound K186 V186) g233G g233T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K233 := extendKnown K186 6 [(233,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V233 : Known true K233 := extend_ok (m:=233) V186 low233 (by decide +kernel)
def g123Y : Array (Bits × Bits) := #[((bitLimbs [0xfff83ffffffff34228,0xc47cad0000000fe03fff]),(bitLimbs [0x805090080804034020,0x44c0d42850a142850a1])),((bitLimbs [0x3ffc1ffe07b40c,0xdcbc20003fff0000000]),(bitLimbs [0x5610050404823a008,0xd0bc20e1c3870e1c387])),(0x0,0x0),((bitLimbs [0xffffc0001ffffad8ca,0x93211a01fc00001fc07f]),(bitLimbs [0x118002608110009088,0x932110142850a142850a])),((bitLimbs [0xffffffffe0000804f6,0x691ab3000000001fff80]),(bitLimbs [0x260024801260480456,0x6812a2a952a54a952a54])),((bitLimbs [595729,0xa28774fe0007ffe00000]),(bitLimbs [0x380207010380881601,0xa280303060c183060c18])),((bitLimbs [321815,0x7e4005fffff800000000]),(bitLimbs [0xc00438021c01044916,0x404005c183060c183060])),(0x0,0x0),(0x0,0x0)]
def g123C : List ColumnInfo := [(1,0,122,0,7),(8,0,115,0,7),(32,0,91,0,7),(64,0,59,0,7),(0,2,25,96,6),(2,0,121,0,6)]
def g123A : List (List Nat) := [[],[48,101],[80,65,99],[96,65,83]]
def g123D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x2c6881bf
def g123L : Nat → Packing
  | 8 => (1,0,3,0,0,0,0,g123D8)
  | _ => emptyPacking
def g123I (_ _ : Nat) : Option (Nat × Nat) := none
def g123 : Forest := ⟨123,8,fun i => g123Y[i]?.getD (0,0),g123C,g123A,g123L,g123I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P8_0 : block g123 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g123B8 : block g123 8 0 1=true := g123P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123T : checkedTables g123 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g123 0 0 0 = true)
  · exact (rfl : block g123 1 0 0 = true)
  · exact (rfl : block g123 2 0 0 = true)
  · exact (rfl : block g123 3 0 0 = true)
  · exact (rfl : block g123 4 0 0 = true)
  · exact (rfl : block g123 5 0 0 = true)
  · exact (rfl : block g123 6 0 0 = true)
  · exact (rfl : block g123 7 0 0 = true)
  · exact g123B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123G : graphValid g123 (boundsBefore K233) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low123 : Lower true (varsX 123) (graphGoal 123) 9 := lower_forest (g:=g123) (i:=0) (hints:=16777299) (before_sound K233 V233) g123G g123T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K123 := extendKnown K233 9 [(123,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V123 : Known true K123 := extend_ok (m:=123) V233 low123 (by decide +kernel)
def g187Y : Array (Bits × Bits) := #[((bitLimbs [0xe007ff87ffffff98c2,0x903af000000fc0fc0fff]),(bitLimbs [0x4050051004001018c2,0x80006041041041041041])),((bitLimbs [0xfff80007fe1ff83b0f,0x3485500003f03f000000]),(bitLimbs [0x806056202841213a0f,0x140551c71c71c71c71c7])),(0x0,0x0),((bitLimbs [0xfffffff8001fffd03d,0x79312000fc000003f03f]),(bitLimbs [0x48118013084400015,0x7931028a28a28a28a28a])),((bitLimbs [0xffffffffffe000462a,0x8b87903f00000003ffc0]),(bitLimbs [0x90260024009824628,0x2869514514514514514])),((bitLimbs [18820,0x67ec8fc000003ffc0000]),(bitLimbs [0xe038043810e044100,0x63e88618618618618618])),(0x0,0x0),((bitLimbs [9809,0x42404fffffffc0000000]),(bitLimbs [0x100400040010000000,0x820820820820820])),(0x0,0x0)]
def g187C : List ColumnInfo := [(1,0,186,0,8),(2,0,185,0,8),(32,0,155,0,8),(8,0,179,0,7),(16,0,171,0,7),(128,0,59,0,7),(24,0,163,0,5),(136,0,51,0,4),(144,0,43,0,4)]
def g187A : List (List Nat) := [[],[67]]
def g187D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [5,0xe5c5243e0374d5354932])
def g187D7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x81c60d4c72c071,0x481c5cb15308c82071b2,0xc70187cb1570186ae8a5,0x42a00ff58d52bfd8d52d,0xf54d52bf59532fb54932])
def g187H7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x90
def g187D8 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x1e851ca301c,0xa3946061a403faa5fd32])
def g187H8 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xa00000,0x830000c4,0x4200000000,0x9800000000,0x410000000000000000,0])
def g187D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5432101bf
def g187H9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1c8f5
def g187L : Nat → Packing
  | 6 => (1,3,4,0,0,0,0,g187D6)
  | 7 => (5,2,4,0,0,8,0,g187D7)
  | 8 => (2,1,4,0,0,6,0,g187D8)
  | 9 => (1,0,4,0,0,0,0,g187D9)
  | _ => emptyPacking
def g187I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 2 0 4 0 0 g187H7
  | 8 => lookupWord 1 53 0 8 3 1 g187H8
  | 9 => lookupWord 1 3 0 6 1 1 g187H9
  | _ => fun _ => none
def g187 : Forest := ⟨187,9,fun i => g187Y[i]?.getD (0,0),g187C,g187A,g187L,g187I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P6_0 : block g187 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B6 : block g187 6 0 1=true := g187P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P7_0 : block g187 7 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P7_4 : block g187 7 4 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B7 : block g187 7 0 5=true := (@block_merge g187 7 0 4 1 g187P7_0 g187P7_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P8_0 : block g187 8 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B8 : block g187 8 0 2=true := g187P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P9_0 : block g187 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B9 : block g187 9 0 1=true := g187P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187T : checkedTables g187 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g187 0 0 0 = true)
  · exact (rfl : block g187 1 0 0 = true)
  · exact (rfl : block g187 2 0 0 = true)
  · exact (rfl : block g187 3 0 0 = true)
  · exact (rfl : block g187 4 0 0 = true)
  · exact (rfl : block g187 5 0 0 = true)
  · exact g187B6
  · exact g187B7
  · exact g187B8
  · exact g187B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187G : graphValid g187 (boundsBefore K123) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low187 : Lower true (varsX 187) (graphGoal 187) 10 := lower_forest (g:=g187) (i:=0) (hints:=83) (before_sound K123 V123) g187G g187T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K187 := extendKnown K123 10 [(187,[]),(219,[48,101]),(243,[80,65,49,99]),(250,[96,65,32,49,83])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V187 : Known true K187 := extend_ok (m:=187) V123 low187 (by decide +kernel)
def g235Y : Array (Bits × Bits) := #[((bitLimbs [0x1ffc01ffffe1fffff4,0x934332000007c00003ff]),(bitLimbs [0x4829148520440820d4,0x13031225294a5294a529])),((bitLimbs [0xfffffe007ffe1ff057,0x2c4b888000f8000ffc00]),(bitLimbs [0xb018160280404253,0xc4b080c6318c6318c63])),(0x0,0x0),((bitLimbs [0x1fffffff80001fff28,0xf4695c001f0001f0001f]),(bitLimbs [0x82c020180b08828028,0xe4484c18c6318c6318c6])),(0x0,0x0),((bitLimbs [0x1fffffffffffe00010,0xaa846f83e0003e007fe0]),(bitLimbs [0x30040200c00030400,0xa0046590842108421084])),((bitLimbs [0xe0000000000000000e,0x11ba877c00003fff8000]),(bitLimbs [0xc0180c030110c0804,0x11b08221084210842108])),((bitLimbs [193,0x4514407fffffc0000000]),(bitLimbs [0x100201004000100000,0x42108421084210])),(0x0,0x0)]
def g235C : List ColumnInfo := [(1,0,234,0,8),(8,0,227,0,8),(9,0,226,0,7),(32,0,203,0,7),(64,0,171,0,7),(2,0,233,0,6),(128,0,107,0,6),(3,0,232,0,5),(33,0,202,0,5),(34,0,201,0,5),(40,0,195,0,5),(65,0,170,0,5),(66,0,169,0,5),(72,0,163,0,5),(96,0,139,0,5),(129,0,106,0,5),(41,0,194,0,4),(73,0,162,0,4),(98,0,137,0,4),(160,0,75,0,4),(192,0,43,0,4)]
def g235A : List (List Nat) := [[],[48,101]]
def g235D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x328200000ca08ca,0x81c6564cb0c04e26538,0x654d3250271728c32a69,0x928170994995534c940b,0x85caae8a9a64a06e0e45,0x8550d325027133132a86,0x9928158b97595434c940])
def g235D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x941000000004c0,0x89411282000000230400,0x402000651084013c5,0x4103852103454148c125,0x88c21502000000400001,0x3210200000000240f3b9,0x1c2de6b74fa1cde571f8,0xb8d8ab956a852a77359,0x7ca63514873d9e0d8602,0xa13281391b0cc572892c,0x8a2d138843615078027a,0x60f7259540bb3815cd54,0x5034edd55458d409eb82,0x5db535026e6137654d40,0x9bb845d9535027ae0976,0x54d409f3815d953502ce,0x6126554d40e596558d53,0x503c65516354d40db381,0x5d5435026e61e6550d40,0xb998399543502e6e0d65,0x50d40bab8259543503c6,0x9955350d40f196554d43,0x502ea612654c940bc983,0x995325027ae1d654c940,0xbcb8558d32503b259563,0x4c940bcb8654d32502f2,0x619534c940f4a6554d32,0x503d2595534c940f8984,0x54d32503e25d1534c940,0xf895454d32503e299543,0x4c940f896550d325034e,0xdd554585409eb825db51,0x5026e61376545409bb84,0x5d95150276e0d7654540,0x9eb825d951503cc55161,0x545409b98799641502ec,0x6066590540bab8259641,0x502ece056590540f0954,0x54d32502e2615434c940])
def g235H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x51000000006000000000,0x560000000000a500,0x300f22b0000d400])
def g235D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [5136,0x60418100042410504181,0x23041010f23210e3c842,0xf040850383030c04201,0x223042c209830f21083,0xc10094842003c8c21429,0xe0e8c5020826082c8c2,0xf0b61231046084034b2,0x3093ca8207040b118498,0x30b26070c3c842008c84,0x2254408989420726840c,0x2c9420b25610f13130c2,0x6e1e01213841b804842,0x50be114123f0310308e1,0x1412109b84004840be12,0x61210502f844841400e1,0x12102f844834b2a08821,0x21700a848326e1001210,0x2f849848400e1120c502,0xf844840be1290c502f84,0xa44824b2a12131a626c3,0x182afe5eebc174ae25b6,0xb3160ab654ea814aa8e4,0xfe9d136a6a4be97128a4,0x246e8b110a0e3fe7d0f4,0x9de39e700da9b234e670,0xc89822ee590ac9462664,0x80888fe1d6360628b214,0x62303e86a0ae1201a826,0x260017ddc56454f7bb8,0xacaa1f9d5454d43ebec6,0xa9aa3b7d8d535476fb9a,0xca98fd77354531faaa6a,0x8a637e5ce65502fcb8cc,0xaa05fb7359540fd6e4b2,0xa817edc565503dcb9aa8,0xa07b97155140bf6eab1a,0x81be59563503dcaa2c6a,0x5f976d4d40ef2cba9a8,0x17edd953502fcbb2a6a0,0x77a6554d40ef2caa9a81,0xee5d153503dcaa2a6a07,0xd96354d40f74caa1a81e,0xe59543503f4bb264a07e,0xa654c940fd2ca992817e,0xdd5615037cb2ac2a07b9,0x5458540bf2eda8a817ed,0xd951502fcbb2a2a07bb7,0x454540f72a8a8a81fc58,0x551503dd32c82a07b965,0x905409eee2b2a87c7551,0x5350faaa9aa298db9749,0x9540bd6e4b2a816edcd5,0x4502dcba6a6a073954d4,0xd40e72a8a9a816e5d543,0x503cca9a86a07c9634c9,0x40f92a6992816e5d3515,0x39caa6a2a05bb745454,0xe72a8a8a816e5d64150,0x3d8a8c82a0789434c940])
def g235H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [4772,0xd340000000010a4,0x58002a1000070005eb81,0xf420002a7304475673aa,0x93000194184b4000286a,0x83e48000ca000fa00000,0xba264c0000a45668,0xd52822858c7c00000001,0x80400000001d8400000f,0x1944400086000003c828,0x7b3622da6b260014564c,0xf1701d8034900013c003,0x480071483080000b200])
def g235D7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [10316,0x48e1219426193121060a,0x8c3262420c1519310361,0xc04840d8701213061264,0x84c18431210a130d8701,0x21b06126484284f0e024,0x293c3809081b0e024261,0xc0189081b0e018245c38,0x90784360242130d8701,0x2170e086304278704318,0x293c380909849e024261,0xd80908951e116985809,0x518fc22c610985e12428,0xb81853121600b4d8490a,0x1d30bc248517030a6242,0xc0169b0921700618244c,0x1860913086182448050,0x592c228bc248343025aa,0x2428bc2a43acd52e9bd1,0xca1139a624a290117a17,0x40c7c6f05cfb7d6a8ce5,0x8baee598a8d40a5f47a8,0x50f21bb3245a4a01171d,0xc330550880be1100d800,0xff59153ff55153ff5855,0x3ffd8d51ff58d51ff54d,0x51bf59353bf58753bfd9,0x153dfd5153df55153bfd,0x8553bf59543f754d43bf,0x58f51df54f51bf59651b,0xfd8d51dfd4d51df54d51,0xbf59631fd54631bf5953,0x1f754d31fd54531fe995,0x40fe59540fe58d40fed4,0xd40fe54d40fe58540fed,0x4540fe54540ddd4651b7,0x58c51be58051ee55140e,0xe50d40fa4c940ee90540])
def g235H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [358612992,0x1844b700168000000,0xc5890e57d51318006,0xb6061817d4a1290e0000,0xd9dc47ca800a8800,0x818000003ba4b1,0x4740011c1864b6972c21,0x71a995180000167c41ea,0x700000278771c2e0cc00,0xa9685760676001,0x437b2c7c62447365e980,0x180000b940000044700,0x383ccc800001c40006c5,0xa1724fca718000000608,0x4082a9515cb45ec341,0xa800934b228d80000000,0x268f7c00224a73,0xcc4002bdc3c0034103c0,0x2d58001a108f4f40,0x480c20000080c2042000])
def g235D8 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x38604861530c6,0x8604861a181212181218,0x41a180c2451a18121040,0xc63218091c60e084c146,0x86048400b1214859f451,0xecd85a258cc4212003fe,0xa7fd53fea1ffd47fca3f,0xd51fe28ff8c7fa63f940])
def g235H8 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xe24a80001d521e002c30,0x1e10001c7a680,0x24c98500194,0x4000002060000029d001,0x7100000000000000000b,0x86001c615400171c0000,0x2880000000167c00,0x200164c00000000000,0x5e4480000065992e4,0x7000000001e59ac78900,0x1f200008d00000292800,0xf4200180c27001828000,0xe8c000000008524,0x38007b44444200051c00,0xdc4000000000000000,0x440000000000000034f7,0x17b90000000000020c44,0x58ade5400400d1000000,0x1a6000000000006a4000,0x3100073c0,857474180])
def g235D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x20c2013f
def g235H9 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x7e41162,0x788008e00807c8000000,0x44000181480000260200,0x28a000000000a1d18007])
def g235L : Nat → Packing
  | 4 => (7,5,5,0,0,6,0,g235D4)
  | 5 => (45,4,5,0,0,9,0,g235D5)
  | 6 => (63,3,5,0,0,11,0,g235D6)
  | 7 => (40,2,5,0,0,11,0,g235D7)
  | 8 => (10,1,5,0,0,9,0,g235D8)
  | 9 => (1,0,5,0,0,0,0,g235D9)
  | _ => emptyPacking
def g235I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 2 31 0 8 3 1 g235H5
  | 6 => lookupWord 12 83 5 11 6 1 g235H6
  | 7 => lookupWord 20 131 6 11 6 1 g235H7
  | 8 => lookupWord 15 151 2 11 6 1 g235H8
  | 9 => lookupWord 3 29 2 9 4 1 g235H9
  | _ => fun _ => none
def g235 : Forest := ⟨235,9,fun i => g235Y[i]?.getD (0,0),g235C,g235A,g235L,g235I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P4_0 : block g235 4 0 7=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B4 : block g235 4 0 7=true := g235P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P5_0 : block g235 5 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P5_2 : block g235 5 2 43=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B5 : block g235 5 0 45=true := (@block_merge g235 5 0 2 43 g235P5_0 g235P5_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_0 : block g235 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_1 : block g235 6 1 19=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_20 : block g235 6 20 43=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B6 : block g235 6 0 63=true := (@block_merge g235 6 0 1 62 g235P6_0 (@block_merge g235 6 1 19 43 g235P6_1 g235P6_20))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_0 : block g235 7 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_7 : block g235 7 7 27=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_34 : block g235 7 34 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B7 : block g235 7 0 40=true := (@block_merge g235 7 0 7 33 g235P7_0 (@block_merge g235 7 7 27 6 g235P7_7 g235P7_34))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P8_0 : block g235 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P8_1 : block g235 8 1 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B8 : block g235 8 0 10=true := (@block_merge g235 8 0 1 9 g235P8_0 g235P8_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P9_0 : block g235 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B9 : block g235 9 0 1=true := g235P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235T : checkedTables g235 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g235 0 0 0 = true)
  · exact (rfl : block g235 1 0 0 = true)
  · exact (rfl : block g235 2 0 0 = true)
  · exact (rfl : block g235 3 0 0 = true)
  · exact g235B4
  · exact g235B5
  · exact g235B6
  · exact g235B7
  · exact g235B8
  · exact g235B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235G : graphValid g235 (boundsBefore K187) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low235 : Lower true (varsX 235) (graphGoal 235) 10 := lower_forest (g:=g235) (i:=0) (hints:=16777299) (before_sound K187 V187) g235G g235T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K235 := extendKnown K187 10 [(235,[]),(249,[80,65,33,99])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V235 : Known true K235 := extend_ok (m:=235) V187 low235 (by decide +kernel)
def g251Y : Array (Bits × Bits) := #[((bitLimbs [0x7f00000000ff0,0xffff4001310d1c2787d]),(bitLimbs [0x42850a121212121212,0x12121400101051803028])),((bitLimbs [0x3f800000ffff000,0x91c0321cd967a]),(bitLimbs [0xe1c38707070707070,0x70707009100120c49678])),(0x0,0x0),((bitLimbs [0x1fc00000ff000000f,0xf00ff041e0203e31e79f]),(bitLimbs [0x142850a0a0a0a0a0a0,0xa0a0a04140202411c316])),((bitLimbs [0xfe000000000000000f,0xfff0088e00c3c03e07e3]),(bitLimbs [0xa952a5454545454545,0x4545488800c3802e0441])),((bitLimbs [0xff0000ffff0,0xf000fc003ff800]),(bitLimbs [0x3060c1818181818181,0x818180c00060003b4000])),((bitLimbs [0xffffff00000,0xf0000ffffc00000]),(bitLimbs [0xc18306060606060606,0x6060c00009ad9000000])),((bitLimbs [0xfffffff00000000000,0xfffff0000000000]),(bitLimbs [0x80808080808,0x80802248a0000000000])),(0x0,0x0)]
def g251C : List ColumnInfo := [(1,0,250,0,10),(2,0,249,0,10),(8,0,243,0,10),(16,0,235,0,10),(32,0,219,0,10),(64,0,187,0,10),(128,0,123,0,9),(9,0,242,0,8),(17,0,234,0,8),(34,0,217,0,8),(40,0,211,0,8),(65,0,186,0,8),(66,0,185,0,8),(96,0,155,0,8),(25,0,226,0,7),(98,0,153,0,7),(3,0,248,0,7),(10,0,241,0,7),(33,0,218,0,7),(48,0,203,0,7),(72,0,179,0,7),(80,0,171,0,7),(129,0,122,0,7),(136,0,115,0,7),(160,0,91,0,7),(192,0,59,0,7),(0,2,25,224,7),(0,16,98,137,7),(1,16,98,136,6),(8,16,98,129,6),(18,0,233,0,6),(32,2,25,192,6),(64,2,25,160,6),(128,2,25,96,6),(128,16,98,9,6),(130,0,121,0,6),(144,0,107,0,6),(9,16,98,128,5),(11,0,240,0,5),(19,0,232,0,5),(26,0,225,0,5),(35,0,216,0,5),(41,0,210,0,5),(42,0,209,0,5),(49,0,202,0,5),(50,0,201,0,5),(67,0,184,0,5),(73,0,178,0,5),(74,0,177,0,5),(81,0,170,0,5),(82,0,169,0,5),(96,2,25,128,5),(97,0,154,0,5),(104,0,147,0,5),(112,0,139,0,5),(129,16,98,8,5),(136,16,98,1,5),(145,0,106,0,5),(152,0,99,0,5),(160,2,25,64,5),(162,0,89,0,5),(192,2,25,32,5),(194,0,57,0,5),(27,0,224,0,4),(51,0,200,0,4),(57,0,194,0,4),(90,0,161,0,4),(137,16,98,0,4),(224,2,25,0,4),(131,0,120,0,4),(138,0,113,0,4),(161,0,90,0,4),(176,0,75,0,4),(200,0,51,0,4),(208,0,43,0,4)]
def g251A : List (List Nat) := [[],[48,101],[80,65,99],[96,65,83]]
def g251D6 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (natLimbs [0xb040cc1020000002c100,0xd000200000,0,0x181000000000000,0x5020002c100503d020,0x400007818200b0050400,0xa06e06b8108e06080018,0x1810182008000b485058,0x8f005f03921426aba7e9,0x3a1e61956498f6318961,0x9836017d5e9775d1715b,0x96b5a1655895f55752d2,0x54650d404db33cc32dca,0xb27c9321c7b154490f43,0x10941903400fd3e8f73d,0xf13b8eb3a0e5388df37,0xd2b3eccb26c6b0ec0af,0x6baac4ae2929b2468ea2,0xe889fc6f196559304911,0x83c8e6300b41d001475e,0xc584e4d825d950c35f29,0xd1306c0aeca8619f94e8,0xd8260576542b1dda34ac,0xb284b02a16caed584609,0x4258150bc576ac22c4a1,0x2c0a851d7b1617936097,0x650394cc2ac9c9b04b02,0x8172cec5a55937258140,0xb95365baac8b12c0a052,0xb9b8e5d6454960502a5c,0xdcd2eb22a4b028172a6c,0xa975915258140a9736fc,0xb2c8a92c0a054e9b9a5d,0x6254960502e34dad2eb1,0x2a4b0281aa6593a36098,0x158140d932c9d1b05b8a,0xc0a05aabb268d8659150,0x502d4dd9b44c32c8a828,0x1a8eea1656496454140b,0x8d365bb2cab12a0a05c6,0xbb25d96558950502e34d,0xb54eb12a4a8281e8aed1,0x865895254140f4530cd2,0x2c4a92a0a07a29865916,0x254950503955dcb0cb12,0x84a8281f0add96558942,0x54140f852ecb2ac4a12a,0xa0732bb961952509505,0x3994cb30ca9284a8281,0xb4ae9b7654942541409e,0x53753b2a4a12a0a05b29,0xb89d95250950502e94db,0xceca9284a8281b4ae997,0x65494254140da534cbb2,0xa4a12a0a051e7b261f91,0x611654c2b69d8b2ac9ac,0x8b02615a6ed19858d515,0x8130a3af62caf26c3ac8,0x90615fa5e4d9161d6448,0x28ebd9b0fc8b0ab22410,0x3fee9962598755120c3a,0xf47d0b30bb2a89051d7b,0x16a3935d9544828ebd8b,0xdc9aecaa241475ec598,0xe4d7655120a2bf6ad472,0x6bb28290515fb5663935,0xd941482e4bd9b4eb22c2,0xa0a41725ecd765916150,0x520b96762caae8b22c09,0x56e3b16559259160482,0xa6cd994ccbaa8b02413b,0x8ec5a85516258120b957,0x6aba2c8b12c0904ee3b1,0x6995458960483654d3ac,0x8aa2c4b0241d2ae51745,0x898158120acd76ad4ac4,0xa0ac0905a6bb56918658,0x950482d71d8b48c32c4a,0x824169aed5a161962541,0x20b55768d0b0cb12a090,0x5e63b169165589504835,0x35d42caca2c4a8241e2a,0x619745916254120f852c,0xaba2c8b12a0907a2bb46,0x195458950483d14c3328,0xaa2c4a8241e8a6196455,0x16254120d4d30dd2b22b,0x12a0905b2bb569186509,0x50483955dcb0cb2284a8,0x241f0a5d965591425412,0xe65772c32a8a12a0907,0x32996619545095048369,0x4d32ecaa284a8241f42e,0xcd765514254120e4d30d,0xcaac4b0aa0904c6dbaa1,0xd6558952443a4cba2c9c,0x9b04b022171a6d697589,0x5258110dd22c9d1b04a0,0xac0885c69b6a9d625495,0x443914cb30ca9284a82,0x81c8a659865514254120]) else 0x37060800)
def g251D7 (j : Nat) : Nat := if 10 ≤ j then 0 else (if j<5 then (if j<2 then (if j<1 then (natLimbs [550364699,0x955855048357976e5561,0x54120f1e5d9655855048,0x3ae9865896154120ddae,0x556258550483e6965589,0x615412093fe9596a1d62,0x4424fda6e61755891093,0xf6a68759562442c7da5a,0x1d6558910a3f69a87611,0x624424fda6e617458910,0xa5f69697619524428fda,0x6a1d8654910a5f696876,0x195244257da5e6176549,0x1095f6a68759552442c7,0xda6a1d6554910b3b69a9,0x758952442d6da5a5d625,0x4910b3b69a8758952442,0xd6da5a1d6254910f1ba5,0xd6558952443c6e875956,0x254910a3f69a97619424,0x429bda4a5d8650910b3b,0x69a9758942442dada4a5,0xd6250910b5d696975496,0x1443c76975955258510f,0x2e5d16460d60443cb974,0x5918258110cf66179360,0x9604435db75e4d825811,0xd765d793609604433d9,0x84e4d8258110d76dd393,0x609604435d974e4d8258,0x110db65939360960442e,0xeba26156258110bbae89,0x84589604426f9a6e6152,0x58110b5e696975496044,0x3cea975895258110f9a6,0x1562549604434f8a7659,0x4258110eea6118250960,0x443dab746094258110fa,0xa5918250960443ea9845,0x894258110fac59183505,0x60443eb1646094158110,0xbf4e8d8250560442beba,0x264d8654110af6e8d926,0x1950442cf9a6a5d62541,0x10ebae89865895044357,0xa976556254110f1ea5d6,0x558950443b6ba2619525,0x4110f5aa9d6254950442,0xbdba36498650110f2e5d,0x964609404427b9a4e616,0x2501109f6e8d98589404,0x435b8a76594250110eea,0xe898650940442faba261,0x94250110fac591825854,0x44365b9558d3158150c,0xaee1792591605034bb75,0x6536358140da65939360,0x9605034b995593725814,0xe2ee1564dc9605034bb,0x756536258140b3a68b75,0x589605034b96464b7158,0x140d3a64962dc5605032,0xb986e496454140d8e597,0x92591505038b98659372,0x54140f0e59564dc95050,0x32b9866536254140d8e5,0x9594d8950503a6986589,0x5254140cae6598650950,0x503aa9865894254140f8,0xa5956250950503b29865,0x494254140f4add952509,0x50503d29765494254140,0xb2e683655d1644838b97,0x459180d8520d3a5d592d,0x9160482cbba55d164581,0x20e2ee1574591604834b,0x9975915458120b3ae957,0x4589604838eb855d1625,0x8120b3a69d5458960483,0xca9745916258120cba61,0x992d91504836696564b6,0x454120e2e61974591504,0x83c39655d16454120cba,0x61b945895048366965e5,0x16254120e3a619745895,0x483c69655d16254120e,0x9a61954589504832e996,0x6194254120eaa6196450,0x950483e2965591425412,0xeca6195450950483d29,0x765514254120d9a59592,0xd8550482c77a25d56558,0x510b2de8974591614434,0x75955977358510d2d651,0x64dcd614438757559782,0x58510d1d65565dc96144,0x34b5945937258510b2ee,0x8974591604434b994593,0x7358110d2e65164dc960,0x443cab745894258110db,0x8e496258560443a69865,0x895254110d9c59792585,0x50443c7165dc96154110]) else (natLimbs [0x8120d3e2,0x9997551604827f3a1659,0x5458120d5e65d6555160,0x483ea9a25915458120d6,0xe65d6455160482eeba56,0x516258120bbae8594589,0x60482eeba56116258120,0xeba6158458960482eeba,0x16116258120f3a695745,0x8960483ce9955d162581,0x20f3a6157458960483ce,0x9a15d16258120bba6a15,0x458960483ea994551625,0x8120b7ae957458960483,0xce9755916258120b7a69,0xd5458960482ee9a65516,0x258120faa59154589604,0x835bb945d18158120dae,0xe516460560483cb97459,0x18158120cfa617926056,0x4827e9a4e498158120d,0xba59392605604836eb95,0x5898158120eba6156260,0x560483ce975589815812,0xdbae516260560483ae9,0x845898158120f3a5d162,0x60560483c79755956158,0x120daee516458560483c,0xb9745916158120dbae51,0x6258560483ce97458961,0x581209eee91985456048,0x27eba26615158120f9c5,0x9561545604827eba2661,0x4158120faa6896450560,0x4836e9a95894158120db,0xa66162505604836e9965,0x894158120faa59162505,0x60483eb1646054158120,0xfb85898150560483eb16,0x45854158120fb8589615,0x560482b7ba565186541,0x20afae899461950482bf,0x3a16518654120afa6939,0x261950482b7ba5645865,0x4120aeee919161950482,0xbeba26458654120a7eea,0x1945d950482d7ba56517,0x654120b7ae89945d9504,0x835d994e4d7654120b5e,0xe95915d9504835db9364,0x57654120b7ae89915d95,0x482f73a165165541209,0x7e6a6965d1504829f9a8,0xa597454120b5e696965d,0x150482db9a4a59745412,0xb7a68a965d1504829fb,0xa86597454120b5ee9596,0x5d150482ddba36597454,0x120b7ae89965d1504835,0x7b965957454120cfae89,0x98d9150483aeba261b64,0x54120c7eea1975915048,0x357ba565d6454120d76e,0x8d97591504835eba265d,0x6454120eaee918659150,0x483aeba26196454120d5,0xe65d9559150483c79975,0x956454120d5e65d65591,0x50483c79765956454120,0xe6e6197459150483d399,0x55d16454120f4e595745,0x9150483ae98664964541,0x20dda6559259150483e6,0x9656496454120edae898,0x655150483579965d9545,0x4120f56e8d7655150483,0xaeba46196254120eba69,0x18658950483aeba16196,0x254120eba68586589504,0x82f6ba46556254120f9a,0x6916558950483e69a159,0x56254120afaea1945895,0x483ae9866516254120d,0xda6559458950483e6965,0x6516254120e7a6197458,0x950483d69955d1625412,0xf5a5957458950483ae9,0x865916254120f9a59564,0x58950483da9745916254,0x120bda6a55458950482f,0x69a65516254120eda619,0x5458950483f299455162,0x54120fca591545895048,0x3ae9866456254120bdae,0x95915895048376995645,0x6254120f9a5959158950,0x4833eba96194254120cf,0xa6598650950483ba9a46,0x194254120f72e8d76509,0x50483ba9865914254120,0xf6a5d96450950483f29a,0x55914254120fca595645,0x9504833eba266361541])) else (if j<3 then (natLimbs [366551271,0x6e0f90605764835eb92e,0x41815d92087fe9598a19,0x744835cf93e49865d120,0x97e69790619744835db9,0x3e41865d120d7ae4b906,0x19744830ff96a19855d1,0x20a6f69286615744829e,0xda2a19855d120a7e6828,0x6615744829dfa3619855,0xd120a77e8d8660574483,0x1efa266175d9120a7be8,0x9985d7644828ffa66558,0x759120a6fe919561d644,0x829efa26558759120a7d,0xe859561d644829fba065,0x58759120c77e579361d6,0x44831dd95e4d8759120e,0x73e4f9261d644831df93,0xe458759120a3fe999161,0xd6448297fa5645875912,0xa6fe919161d644831df,0x936458759120a7be8991,0x61d644829fba06458759,0x120a7e6979061d644839,0xdb93e418759120e7ae4b,0x9061d644831dfa365f85,0x59120c7ee8197e156448,0x33eba064b8559120a77e,0x8d87615644831f587e45,0x855912093f69b985d564,0x48297da5a617559120a7,0xb68a985d5644829f9a0a,0x61755912093fe99985d5,0x6448297fa56617559120,0xa7be89985d5644829f7a,0x16617559120a7ee81985,0xd5644825bda4e5975591,0x20b1fe958759564482cd,0xfa361d6559120a5fe958,0x759564482cdfa35d9655,0x9120b2fe99955d164482,0xdb7a16157459120f0f65,0x5655d164482cbfa66457,0x459120af9e8585609644,0x83c6d755958259120c77,0xe8d97e05644831fba065,0xf8159120cfae8192e056,0x44829dfa361d81591208,0x7f6a69661d544830ff96,0xa598755120a7e6829661,0xd544829f7a1659875512,0xa7ee819661d544830fd,0x962598755120a7d68496,0x61d544821ffa66617655,0x120c3fe99985d9544831,0xf7a16617655120c7ee81,0x985d9544828ffa666176,0x55120a7de85985d95448,0x29fba06617655120c776,0xa3935d9544831dd86e4d,0x7655120c77663935d954,0x4831fba066174d8520a7,0xee81985d3614829dfa35,0xdb8458520a6f692985d1,0x614829eda2a617458520,0xa7e682985d16148297fa,0x56617458520a6fe91985,0xd1614829efa266174585,0x20a7ee81985d161482cd,0xfa365d6458520f2d6857,0x459161482cdfa35d9645,0x8520a3fe99985d941482,0x97fa56617650520a7be8,0x9985d9414829fba06617,0x650520c776a3935d9414,0x831dd86e4d7650520c77,0x663935d941482d9fa365,0xd6450520b67e8d765914,0x1482dd7a35d96150520f,0x2d69d6458541483ea5a2,0x5916150520f2d5d96458,0x5414827e9a4e49855812,0xb7ae89965d560482cfb,0xa66517558120b3ee9991,0x5d560482d7ba45d56558,0x120cfa6179261160482c,0xfba66557458120b3ee99,0x915d160482ef3a165564,0x58120baee91855916048,0x2eeba26156458120f2e6,0x917559160483cb9a55d1,0x6458120f2e6557459160,0x483cb9855d16458120f2,0xe68574591604836e9956,0x496458120ebae1592591,0x60483ce9756496458120,0xf2e5d191591604836e99,0x26456458120f1e5d5655,0x9160482dbba55d164581,0x20f2e59574591604827e,0xba266154581209fce859,0x8551604834fba665d545]) else (if j<4 then (natLimbs [0xd6454140,0xdce6559359150503e396,0x564d6454140aeeea1925,0x9150503ab98664964541,0x40dce6559259150503e3,0x9656496454140eae6196,0x45cd50503e3965591735,0x4140ceee9198d8d50502,0x3f9a8e5d63541409de69,0x79758d5050277ba565d6,0x354140f1e5d96558d505,0x3ab9865916354140f8e,0x5956458d505035799659,0x77254140e6e61964dc95,0x503d39a55937254140f,0x4e59564dc9505029f9a8,0x9d97254140b5e696765c,0x950502db9a49d9725414,0xb5ee95765c950503ab9,0x865917254140f8e59564,0x5c9505033bba46636254,0x140eaee9186d89505023,0xf9a8e5d62541409de697,0x97589505027b9a4e5d62,0x54140b3e69a975895050,0x23fba865d62541409dee,0x9597589505027dba365d,0x6254140eaee918658950,0x503aeba26196254140b7,0xa68b7658950502deba25,0xd96254140d5ea5d95589,0x50503579976556254140,0xf1ea5d6558950503c799,0x75956254140f1edd9655,0x8950503c797659562541,0x40eae619945895050373,0x9956516254140f8e5959,0x458950503ab986591625,0x4140f8e5956458950503,0xae9865c96254140f9a59,0x57258950503b6ba26195,0x254140d5ee5b76549505,0x2779a99d95254140ade,0x6a27654950502d79a79d,0x95254140bce692765495,0x502f69a29d95254140d,0x5ee59765495050357996,0x5d95254140f5aa9d6254,0x950503d69a7589525414,0xeda6196254950503d6b,0x765895254140f5a5d962,0x54950503f29a45895254,0x140fca59162549505033,0xbba96194254140cee659,0x8650950503ba9a261942,0x54140aee6a2765095050,0x2db9a79d94254140bea6,0x8a7650950503daba25d9,0x4254140beae897650950,0x503ba9865894254140f6,0xadd96250950503da9765,0x894254140fca69562509,0x50503f29655894254140,0xfca9d95250950503f297,0x65494254140a7be89876,0x11654c31f587e4584595,0x30a7be8987605654c31f,0x587e458559130b2fe919,0x7595644c2cefa265d655,0x9130b1fe9587595644c2,0xbd7a16158359130b3be8,0x997595614c2ef3a16556,0x458130baee9185591604,0xc36d99564d6458130db6,0x64d91591604c2edba461,0x56358130bb6e858558d6,0x4c2edba56116358130e,0xb66158458d604c2edba1,0x6116358130daee516460,0x5604c36db9558d815813,0xeb661563605604c36db,0x9458d8158130eb661163,0x605604c36bb945916158,0x130db6e5563585604c36,0xdb9458d61581309eee91,0x98545604c36d99858d51,0x58130db665963545604c,0x3e71655855158130fb45,0x8d61545604c36d99858d,0x4158130db66596350560,0x4c3eb1646054158130fb,0x458d81505604c3eb1645,0x854158130fb458d61505,0x604c25f9a5e41845d920,0xd7ae4b90611764829dfa,0x5653835d920c7765594e,0xd764829dfa1653835d9,0x20a77e9191e0d764831d,0xd94647835d920a77e958,0x4e0d764839cfa2613835,0xd920a77e8584e0d76483,0x9dba0613835d920c77e5,0x383605764825f9a5e418]) else (natLimbs [0x60b815d9,0x40c6fe5382605765031b,0xf94609815d940a77e8d8,0x2605765023bfa4657825,0xd9408fee8192e0576502,0x9bfa464586dc940a6fe9,0x19561f625023bfa46617,0x5d894093fe9596a1d625,0x23f9a5e418758940cf6,0xe4f9061d625035eb92e4,0x1875894097b697925d96,0x25031fba065f85589408,0xfee8197e15625033bba0,0x6538558940a6f693875d,0x5625029f9a0e1d755894,0xa77e8d875d5625024fd,0xa9a1d6558940b1f69687,0x59562502c7fa561d6558,0x940b3b68b7659562502c,0xefa25d96558940bba683,0x655c962503c6d7559572,0x58940a3fe99879d95250,0x31f987642765494097b6,0x8b985d9525029f9a0a61,0x7654940a7ee81985d952,0x5023fba06617654940a3,0xf69b875d9525029f9a0e,0x1d7654940a3fe99875d9,0x525025dfa365d625c540,0xa7ee819261f615023fba,0x66172d8540c7de8597e,0x9615029bfa461d72585,0x409ee68b9461560502eb,0xba56496458140eaee159,0x259160503ab985591835,0x8140dae5d594d8d60502,0xebba46156358140f365d,0x57358d60503ab9855918,0x258140cf661793609605,0x35db75e4d8258140d5e,0x65565dc960503cb9a559,0x37258140f2e61564dc96,0x503cb9a15937258140d,0x6e65564dc960503abb85,0x5917258140f2e5d5645c,0x9605036b975653625814,0xbaee918558960502eeb,0xa26156258140dae65594,0x58960503cbb756516258,0x140ebae157258960503c,0xe9755c96258140faa651,0x72589605036b99464562,0x58140b7a68b755896050,0x3cbb755916258140faa5,0x9172589605026f9a6e61,0x52581409ee6939854960,0x5027bba466152581408f,0xe6a397549605026f9a6e,0x5d52581409ee69397549,0x605025f9a9a5d5258140,0xb5e6969754960502de9a,0x2a5d52581409bee99975,0x49605025f9a7e5952581,0x40daee6164549605036b,0x9985915258140daee5d6,0x454960503cba97591525,0x8140dae65d6454960503,0xcb9975915258140faa68,0x964549605036bb965915,0x258140dae65964549605,0x3cea975895258140f3a,0x65d6254960503ea9a458,0x95258140faa591625496,0x503ab9645cb8158140e,0xae59183605605036bb94,0x58d8158140dae5939260,0x560503ab964609815814,0xaf6e8d82605605035bb,0x94dc98158140f2e59372,0x605605036bb945898158,0x140dbae496260560503c,0xb96460f7158140f2e591,0x82dc560502ddba360b71,0x58140f2e591725c56050,0x3ce9725897158140f2e5,0x937258560502bb9a2e51,0x8654140aeee919361950,0x502beba264d8654140ae,0xee919261950502bdba36,0x49865414097ee89979d9,0x50502d79a2e557654140,0xb5ee95935d9505029fba,0x86497654140b5ee95925,0xd95050357b9564976541,0x40b76e8d925d95050277,0x9a2e557654140bcee919,0x759550502d79a2dd9655,0x4140b5ee897659550503,0xabba36196454140eae68,0xd8659150503abba26196,0x454140eae68986591505,0x3e39a35956454140f8e,0x6896559150503ab98664])))) else (if j<7 then (if j<6 then (natLimbs [763517508,0xb3096312c0254449b092,0xd1248248448f09151218,0x23dc47408df11ac23344,0x6208bb116422a4450089,0x7111c221443b086d10bc,0x210c41a081910141fbc3,0xe707cb0f841ee43db07a,0x70f3c1e543c307830ef4,0x1dac3b4075f0eac1d1c3,0x9c07290e1c1bcc36906b,0x10d2c19ec32d06450c48,0x183c2fa05d90b7016742,0xbe055b0a74144c27f04e,0xf09b41314255048908d0,0x1134216041107c80f0c1,0xd4037b06b40ce418c02f,0x105ac0ad414d027904bc,0x8f410b01fb03d807440,0xde019b030005940a5012,0xf022803fc07200c9015c,0x2340390057006c006c0,0x29f7a165582dc1618f,0xee8192e15745823fba06,0x4b815d1609be69790609,0x645829f7a165185dcd60,0xa6fe9191617735829bfa,0x465584dcd60a7de85956,0x13735829f7a165185dc9,0x60a6fe9191617725829b,0xfa465584dc960a7de859,0x5613725829dfa45d7835,0xc960a77e8575e0d72582,0x9dfa55d3835c960a77e8,0x574e0d725838dd755938,0x35c9609be69790611625,0x826eda5e497458960d3b,0x5d7925d1625831df85e4,0xd725c560c77e13935c97,0x15834dd64e4d725c560a,0xbb69782589715838ed75,0xe09625c560abb6938258,0x971582ddba35cb805c56,0xc7de8594e09765429f7,0xa1653825d950a6fe9191,0xe09765429eda2e13825d,0x950c77e1393609765431,0xdd84e4d825d95097e693,0x90609765435db93e4182,0x5d950d7ae4b906097654,0x31ed92e0b815d950a77e,0x8d82e05765431bf94e0d,0x815d950a7be898360576,0x5431bf94e09815d950c6,0xfe5182605765429dfa36,0x9815d950a3fea1945db,0x625438bfa45d984d8950,0xb1fe95945d962542cefa,0x26517658950b3de85945,0xd962542ceda4e4976589,0x50b1fe95915d962542cb,0xfa46457658950b3be899,0x15d9625425eda4e49765,0x8950d1f5db9560562542,0xb7ba46158058950adee9,0x581601625431eda2e617,0x650950a3fe99985d9425,0x429fba06617650950d6b,0x651925d942542deba064,0x97650950cdee179058d6,0x154387d76e156258550a,0x3f69a985d931542779a2,0xe558458150d9e6559359,0x160542cfba7649645815,0xd9e6559259160542e7b,0xa56116358150adee9584,0x609605433d984e4d8258,0x150db65939360960542e,0x7ba46556258150b3ee9d,0x94589605436799565162,0x58150b9ee95845896054,0x2eeba26116258150b9ee,0x95915896054367995645,0x62581509dee959850960,0x5434fba76594258150d9,0xe69596509605425fba76,0x594258150d9e65965509,0x60542f3ba56114258150,0xeea6118250960543ea96,0x46094258150faa611625,0x960543ea96458942581,0x50d9ee55636056054337,0xb956098158150af6e8d8,0x26056054367b95589815,0x8150dbae496260560543,0x67b9558d6158150d9ee5,0x562585605421fda5e498,0x79d940a6fe9191e09765,0x25bfa4657825d940c77,0xe1793609765031dd85e4,0xd825d94097e697906097,0x65035db93e41825d9409,0x7ee8192e05765029dfa3]) else (natLimbs [0x8c21154,0x218842508020f741e883,0xad07120df41ac8335065,0x20c7417c82d505920a94,0x140827504a2091411082,0x1503e207340d4819d02f,0x20554098810d01d20314,0x50807d00e2013401480,0x4ffc1fe93f907ee4fd8,0x1fa13f307e0cfba1f6b3,0xed07d7cfa81f3b3e647c,0x8cf8a1f053dec7bb4f72,0x1edb3d987b0cf5a1ea53,0xd387a34f3c1e633cc079,0x74f2a1e4b3c907914f1e,0x1e393c6c78b4f121e1b3,0xbf477c4ef71ddf3ba077,0x4edc1daf3b587674eca,0x1d7f3ae0756cea91d373,0xa38744ce851cf539d873,0x8ce671cbf3978729ce49,0x1c8338e871ace311c593,0x8a07134e221c3b386470,0xbce131c1d38347044e07,0x1c0b37f86f6cde01b9f3,0x72c6e34db61b5736786c,0xccd921b0f36006bacd6b,0x1ad335946b1cd621ab53,0x54c6a74d4d1a9735106a,0x14d3e1a7934ec69ccd32,0x1a5534a46924d201a3d3,0x47468dcd171a2b344468,0x64d051a0734086804cf9,0x19ef33c06774cea19cb3,0x39066fccd819a1333066,0x3ccc31983330065f4cbd,0x197732e865c4cb7196b3,0x2ac6534ca51947327c64,0xd4c961929321c642cc84,0x190531f863ccc7818ed3,0x1d46384c6c18c9317462,0xc4c54189f3120621cc3f,0x187530d8618cc3018573,0x8460ccc0c18032fdc5f,0x64be517c12f585e5cbc1,0x176d2ec85d6cba917492,0xe5c5c94b8817012de45b,0xa4b6d16cb2d6c5a9cb4f,0x168f2d1859f4b3d16772,0xcdc59acb2e16592c9459,0x1cb2216352c4c588cb0d,0x16172c1c5814b0115f92,0xbe0579caf215e12bb057,0x3cae315bd2b6856acad1,0x159f2b205604abf15752,0xad8558caaa154b2a7854,0xcca8f15092a0053dca7a,0x14eb29c45364a6814c72,0x97c52d4a5614a3294052,0x5ca47148528f851cca35,0x146128b0510ca1d14312,0x8445064a08140d28144f,0xbc9f613e327c04f5c9ea,0x13d1279c4f149db13ad2,0x7484e6c9c9138927004d,0xc49b4135f26b84d4c9a5,0x1341267c4cd499613232,0x6344c1497e12f325d44b,0x8496c12cf25984af495a,0x12ab25444a3493f126f2,0x4cc497492a124b248448,0xfc9181221243c4854906,0x11f723ac471c8dc11972,0x31045fc8b8116722bc45,0x548a311312250447c888,0x110121f043bc87310d12,0x160426c840106b20c441,0x481c102920043f9c7ec,0xfc91f683e7c7c80f7b1,0xee43da47ad0f571e9c3d,0x147980f1b1e243bf4774,0xed91d943b047590ea91,0xd343a447440e731cd439,0x6c7200e2b1c44384c702,0xdf51bc037446e70dc51,0xb7836cc6d80da71b3c36,0x3c6c30d7d1adc35946ab,0xd4d1a9434ec6990d2f1,0xa5834a46900d1d1a2834,0x446870d0b1a0433cc675,0xcdb19a4330c65d0ca51,0x92032046390c6318a831,0x2c61e0c2d183c3054603,0xbfd17c42f1c5d60b911,0x71c2dfc5bb0b6d16bc2d,0x545a30b37165c2c9458b,0xb0716082bbc5730add1,0x59c2b1455b0aad153c2a,0x2453d0a7114b8294c525,0xa411464288c5100a1d1,0x42827e44f509e713b027,0x544e609c3137426c44d4,0x99f132c261c4bf09751])) else (if j<8 then (natLimbs [0x50703d0a,0x20610218203202c10058,0x240ae077021821902b81,0x8600aa06138182184015,0xe041046bc085e04088b8,0x504416f02108b905840,0x160d81ac084606080c80,0xb005a8508088068f03a0,0x4200ca03e813c08807c0,0x5cf09a04200f02088105,0xf02014088b8050441609,0x588b84015708120a037,0x8088be810422fa04100,0x6a70240019c08370809,0x588505a040d42808842,0x220b001058408c222c16,0x180580504014081a3c0a,0x8506606080502e060846,0xbc08580f308100038182,0xa3440ae0730226106428,0x402102c0840000020040,0x81082008080003e02080,0x200da0210000200408,0x100200000004240a1010,0x30d08304a08000080002,0x128081002a3421240,0xc1ec180b84e020bc282c,0xc0b8082c0c0b0302c20,0x98d02634080803e020a,0x8d0ca0442c0f8081d842,0x3f706304e022403dc184,0xc2031570623e210b3808,0x5234820213706248d208,0x84dc1dc10a078083e02,0x8002cc401580822420a,0x1000584078083b040141,0x1e02081d8283fe02118,0xd78085704054128d00b2,0x87c070903082cf0b7042,0xc00b109187e070a82e,0x80ee09b0482c28096070,0xb9878842d025b0461e2,0xc00b109187e070b61e,0x2c81c180c00900b5072,0x878a41c02da1e181788c,0x20b5070823081f704c16,0x202490b4096075078a03,0x241fb05024201780c80b,0x507e070a030032c17b04,0x41e280c80b005c076078,0xa23042d81c01781ea143,0x10b4074850681f01c140,0x7105c850602901c82418,0x2380a20940708824014a,0x1c50d11e288900528744,0x31478a016b1f10c41c20,0xc00b0c7d070150a0548,0x2d02431e201a01501a81,0x78c7b070030e02e02c71,0xf01c054281520b4071c7,0x8805e05406a06881c71e,0xc3809005010a0740b0,0xa06803202d41d91e280c,0x80ba47b05d070a03282d,0x2541d11f214301500cc,0x90478806822e82d81d5,0x1e288be07147b0588032,0x82d01d21551e281500c9,0x47c070803202c01781d5,0x1e288b90b005e0728564,0x78c42d11f81d2142047e,0x70511e41781d2142021,0xc47a070603202f41cc16,0x91e290d40780bb870843,0x501e02ee1c2010003687,0x1078803e00c41fa1c204,0xa68720d10789a1c02e41,0xe190910780be87086340,0x2ec1d21e200800b60718,0x78842402002d81c61e28,0xbc07287b080802e0760,0x7a41c200b00581ec0760,0x78a12923401681e200cd,0xc14082078926924c9498,0x92c525724ab4944927d,0x24e24994920923524524,0x874908920523c246f48c,0xc917522d2457489c9115,0x21e24334848906d20c24,0x154818902520023fd47e,0x88fc51f423e547c48f65,0x1eb23cd47888f051d923,0xa947348e451c1237346d,0x48d6d1a9234946808cdd,0x197232546388c0517f22,0xf545cc8b7516d22bf456,0xc8a851492289450089f5,0x13a226b44b8894d12522,0x41447088d51132211441,0x87cd0f821e143a4870d,0xd421994320861d0bc21,0x6f42c085450a7214b428,0x484fd09b212d4248846d]) else (if j<9 then (natLimbs [578947232,0x81ccc0c8d07706086100,0x50d2340521e08014a8d0,0x6047234101b817840620,0xf820205e0f8202002383,0x70608028205c183d0a08,0x1608003c181b840940,0x72062f04a08280c80b00,0x5a850809208605ef06a0,0x8282502092081b892009,0xdc19058a336f02416182,0x40925c190588014088c0,0x504088416f02190588c,0x5b060270101ec181640,0x40600020200006ea0610,0x1b892042480800106bc0,0x84000502000040900505,0x2405410005e08020200,0x202070202016080c,0x80b040000102b8184010,0x2b818401028223008023,0x88c6c104231b041403,0x8300e080582000000000,0x15202b8187e0808,0x85033040805820021,0x817bc1a8508000002382,0x8e0800001280cc10282,0x4128120902385b020b81,0x317c0813a82840720f4,0x2020720e8003d0208063,0x6088dbc0d0006236c001,0xc804681c0588032011,0x800180c00468186708a0,0x7206180c60404a36088d,0x80450006606b03206188,0xd80440807206606b021a,0x8d82236088d83e060ac2,0x50008d8818817c0c8d0c,0x67018723530a108d8818,0x423608c278184c013081,0x48d0c270187235308150,0x70208641c10070a70810,0x1c2020021915040021,0x8208400008704c100d10,0x70404150204150205408,0xa08028200a0800287,0x20000800020000a8703,0xa1c0a8702000abc08408,0x7054101a1c0e87020340,0x80f5c284034080d28705,0x21c0821bc1c150608605,0x421c18018261c081b020,0xb8182000080002000080,0x200008000200008000,0x800020860e42020000,0xe420206a0e030206a068,0x54181583a000c0b80c0,0x40060987020000360340,0x6002200000080000080,0xe8700084a1c08,0x3a1c0a8702d020b40,0x8206cd02128702000080,0x8000200008000008,0x20000f40820560520,0x541e4083a1c0e8702000,0xa8702d0a08005ad0a17,0x40839020e4202e068348,0x21e40b8004834e06101,0xa02016081a0205c08030,0x2001a0178405204c1000,0x3208058206805405e181,0xa81a017a430150af0203,0x2100ca0b04052634f020,0x4c0562bc08220502e0c0,0xb80c04046081e0203008,0x378104033c0082c181a,0x3e04081a0178406805e,0x17010200c084c03b0be0,0x400c180c003f004053c2,0x8a03000ef02180c003dc,0x268109204a0470a198d0,0x206a06805e90c054280c,0x8203282c101581481318,0xd3c0a430c088068703a0,0x4270000b8400d708100c,0x68140b8770b70800c19c,0x8220470b801a041a080,0x208a0c08011840014820,0x8a0811803ec087204604,0xb0a1811820460202141c,0x811812c086046214128d,0x11840460a8d01184046,0x811a8d05e0408170323,0x4319c04181482c01b021,0x1e015ac2a0008078052,0x204181e02b0204210c27,0x8104c01308148d0c2701,0x72353081000680f8102,0x68081e0408170381c00,0xa1607020860889b42858,0x1c088f5428423408000a,0x20610028200000028207,0x4282000001a0341c00a1]) else (natLimbs [657411,0x209213e100000d82000,0x200000001c20208,0x808220208e0800342020,0x7c0822820780c0b60804,0x208001c18203c08205,0x8002000d02001b080817,0x60ec202000c80b0408e,0x82382205d0408238220,0x408a07a17410208a07c1,0x8d021460ec183b060bc,0x18200008000250970650,0x4f02200420081e851840,0x80336f02c00416200,0xb82416f0208818cdec18,0x5b060b8282000c820300,0x905b000408e082382146,0x90582000c00b84088f0,0x2c1618028201740b4001,0x8008770615c182184030,0x42c100c00b8c20c10833,0x740015c183a0a082281e,0x8408a08cdd000407a146,0x10000010203c08223e0d,0x8002002080000d020000,0x2002080000080002004,0xd0360008003070200008,0xa0802820001020023,0x8200238280e0e4102000,0x30200008000200008000,0x20000803020000800000,0x8000200208010205e038,0x100b905f004053c28a06,0xb030101c8242401610cd,0x820593060681ec182184,0xe0808000c0bc08220409,0x260842c181e0200cf0a1,0x40901504068054110900,0x584016080c820920c0c0,0xb8500e081501a0510cc,0x102303e0800c140c00,0xbec106c0002410c18000,0x17820080800003020000,0x5e080202208082481b81,0x7ac18820a10c08006a05,0xe101a01505c000301009,0x209208005440c104b83,0x30b304c001dc10150513,0x460930218cd820460202,0x15704244d1825c1cc089,0xa080a080208a820a0818])))))
def g251H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [4471756478,0x75847838000816c8c705,0xe1a00078a80000006a2,0x8c9a6c000e229aefc48,0x43e00000000000001094,0x7513840e398f3540005,0xa16ca800004e8cbe5e80,0x250e000826800000054,0xc6100000000000e47e00,0xc000a0a0000c17ca291e,0xc2558b00000002110003,0x52611d1d800028a5a0dc,0x7e8d8c10000d64a90c0,0x9c096a58ba24400070,0x60540936000000155400,0x84f214800000023a624,0x80000000007082c8c456,0xdea9c0000000,0x1e15c1a00000000,0x11a800000089d02279,0x5c37f838000345000050,0x30002b07c8e000f2aef1,0x5002000c4f9120cb1e96,0x60b0000001a14000186c,0xa040000000c5e000b,0x4ab8fe47a0005130f130,0x26650e03f43278da40f2,0xb594ee1a000b184e4984,0xa0000000060000000000,0x12c000f21000302c000,0x4270819c820000000,0x243378ee01488791d9,0x4f804a878472e4c11d80,0x5c8000081,0x73028e4c00000001e2e4,0x4001e4648db8ce000094,0xb21788fda6cb480fa08b,0x3885aa9160388c10f061,0x89622350e3000000000])
def g251D8 (j : Nat) : Nat := if 17 ≤ j then 0 else (if j<8 then (if j<4 then (if j<2 then (if j<1 then (natLimbs [0x765dc910,0xafcc86cbb92211fd9859,0x7724432fb0ab2ee48847,0xf66364dc910c7ec36c9b,0x92215f591d9372442bf3,0x21b26e48847f66164dc9,0x10c7ec32c9b92219bd84,0x593724429fb2d43ac488,0x57be497658910b7cc86c,0xab1221c7d7559562442a,0xfb2b43aa48847fe61765,0x4910f36b2ac4a92211ff,0x985d942442b7f28bb284,0x8856f65b7450910e5ebb,0x2c8a1221daf745894244,0x2bef24baac28857de497,0x4585109faca706b0a215,0xf595dcd614439eacbb9a,0xc28857d6537358510e7a,0xb26e6b0a219f775e0961,0x4433eaebc12c2886bdd9,0x78258510d7ab2f04b0a2,0x13f594e0961442beb2bb,0x92c28873dd977258510e,0x7ab2ee4b0a215f594dc9,0x614439eec9b92c28873d,0x5937258510df3c12c4b0,0xa21e7565549614427ed3,0xa12c2886ede11425851,0xedbba284b0a21eb5645,0x9614427ef24c3282885,0x7ee497558110afdc92e8,0xb02216f993d9160442df,0x325b22c08857e6577358,0x110afcca6e6b0221cf96,0x4dcd604439f6eab1ac08,0x873e5d56358110b7dca2,0xc6b0221cfb7458d60443,0x9f2e8b1ac0887b658d53,0x58110b7ccb286b0221eb,0x96450d60443db2c6a1ac,0x885f6e4d8258110afcc,0xaee4b02219fb85dc9604,0x42bf329b92c08873ed93,0x7258110e7cb26e4b0221,0xafb85589604439f6eab1,0x2c08873e5d56258110b7,0xdca2c4b0221cfb745896,0x4439f2e8b12c0887bc6,0x456258110f74b12a4b02,0x216f99650960443b76e8,0xa12c0887ae5914258110,0xf74b1284b0221ef16358,0x560442fe724b0ac08877,0xcdc96158110f78b12c2b,0x221ef16350560443de2,0xc4a0ac08857ee4976541,0x10dbcc32a6a8221d7b76,0x54d50443af2eca9aa088,0x57e65b7254110cfcc36e,0x4a8221d7965dc9504435,0xf30cb12a08879e595625,0x4110bbdcb2a4a8221779,0x96549504436f30ca92a0,0x8875edd95254110ebcbb,0x2a4a8221f69625495044,0x2fe726b0aa0887dc54d6,0x154110bf9c92c2a8221d,0xf37258550443ee2a4b0a,0xa0886ee6194350110edc,0xbb286a02217b99650940,0x4437770ca1280886ee61,0x94250110eddbb284a022,0x1db97650940443f52c4a,0x1280885fce4d6150110f,0xd8a1ac2a02217f392585,0x40443f6284b0a808843f,0xe61761d931b5aca0ecb0,0xa631df9360b74582d772,0x4b22c0a05ae653635814,0xe5cb26e4b02816b994d,0x8960503572c9c0ac0a07,0x2e5937158140d5cc32c8,0xa8281e396559150503e5,0x2a4a12a0a05b664f6458,0x130b6dca2c6b02611df9,0x361f644823bf26c3ac89,0x477e4d87d8520b74c96,0xc8b0241cb97459160482,0xdd728b12c09073a5d162,0x58120d74c32c4a8241e6,0x96558950483e52a8a12a,0x9046fe5187595108efc,0x9b0eb1221c7575595614,0x4396ae8b22c28872d5d9,0x6450510e5cba2c8b0221,0xcd97358d604439d2e4b1,0x2c0887ac5914158110f6,0x8b1a62b0221ee1624856,0x443ce2cab0aa0887d45,0x4d3154110e5cbb2c8a02,0x21eb16458540443f2286,0x98a80887e85092150110]) else (natLimbs [0xa05ee65,0x36254140d7cc32c4a828,0x1e7965589505036f30ca,0x92a0a075edd95254140e,0xbcbb2a4a8281f6962549,0x505037730ca12a0a076e,0xdd94254140edcbb284a8,0x281fa962509505023fb2,0x9c2aec9847f657845d93,0xaf7c930eb2a616f990d,0x95644c35f2c8c06c2987,0xb664d6458130f6cc2ac6,0xb0261ed98458d604c3db,0x2cab1ac0987b65916358,0x130f6cb1b02b0261ed96,0x3585604c3db2c6a8ac09,0x87ae5914158130f6cb1a,0x82b02611fd95e1176482,0xbdf24c22ec9057ee4184,0x5d920ceeca706bb2419d,0xd91e0d764833bb09c1ae,0xc90677e0d815d920afdc,0x8302bb2411fd95e19744,0x823fb31432e89056f652,0x865d120af6c950cba241,0x5f990a1974482bbf26c3,0x2e89057be49865d120af,0xdc830cba2411fd96e157,0x44823fb30baec89065f6,0x1575d9120cf6bab05b22,0x419f975603644823ff2a,0xc3ac890677e4d8759120,0xcf7c930eb22419fb9061,0xd64482bbf26c3ac89057,0x7e4d76591208fecbf0ab,0x22413ed92e1564482df3,0x21b2ac89056fe5574591,0x20e5fb2ae8b2241cbd65,0x5d1644823fb2fc0ac890,0x4fb64b81591208ffcb30,0xeaa2411fd985d954482b,0xbf26bb2a89047f66174d,0x8520cdec22e9b0a41cbd,0x74593614833f2eac06c2,0x9067e5d180d8520d7cb2,0x301b0a415df935d96148,0x397ae8b22c290577e4d7,0x650520f5ab22c2a0a417,0xeb9261560482bf728baa,0xc09075e5d56558120bf5,0xc9308b02415fb955d160,0x4833f70aba2c09073e5d,0x76458120d7dc2ac8b024,0x1cf97559160483dd324b,0x22c09076e5d16458120a,0xfccbaa8b0241eb964551,0x60483dd328b12c0907ba,0x6116258120f74aa2c4b0,0x241de97458960483dd2c,0x8b12c0905fae49815812,0xf74b1302b0241ee9625,0x8560483d72c8a0ac0907,0xba5894158120df5c930c,0xa82415fb945d950483bb,0x726bb2a09075e5d96554,0x120bbdca2caa82415fb9,0x65d1504833f30cba2a09,0x75e59574541209fccc6,0xc8a82415f997d9150483,0x5f30db22a0905de65764,0x54120f3cb2ec8a82417e,0x992d9150482bf32eb22a,0x906be6196454120f3cb,0x2ac8a8241db974591504,0x836f30caa2a09075e5d9,0x5454120df4c32c4a8241,0xf699558950483ed2cab1,0x2a0905fae516254120ef,0x4ba2c4a8241f69545895,0x4837d30ca12a09077a5,0xd94254120fd4b2284a82,0x413f998d8550482bf32f,0xb0aa0905de6576154120,0xf3cb2ec2a82417e992d8,0x550482ef72ab0aa09079,0xe59561541208ffc930f3,0xb2213f792606764423fb,0x2bc1aec8847f653835d9,0x108fecaf04bb2211fd94,0xe09764423ff24c36ea88,0x47f65b825d5108ffc930,0xfb2a213f792607654423,0xff24c3aca8855fe49755,0x95109fac9702b2a211ff,0x9261b744423fb2dc12e8,0x8847fe4987d91109fbc9,0x303b22211ff9261d6444,0x2b7f24ba2c88847f6616,0x5dcd10cbec2acbb9a211,0xfd98593734431fb0cb26,0xe68866f61164dcd108ff,0xcab0db92211ff9461b72,0x4423fb31b2ee48857d64])) else (if j<3 then (natLimbs [0xdf24bb2c,0x4a847f65f8458950c7eb,0xb708b12a137d95e11625,0x427f321c22c4a847f65f,0x81589509becaf02b12a1,0x3f990e05625436f30ac0,0x2c4a847fe617650950c7,0xec32eca12a11ff9261f6,0x15427f720c1ec2a847f6,0x4b8758550cbebb70ab0a,0xa137d92e15615423fb2f,0xc1ac2a84fe6438358550,0x8fecbf04b0aa13f990e0,0x9615423fb2dc3a62a847,0xfe5d864c5509fdc830c9,0x8aa19f787585315427f3,0x2dc0262a86f658f804c5,0x50df8b0f0098aa13f992,0xe1160542ef72ac22c0a8,0x5be64f6458150b7cc96c,0x8b02a1e799559160542d,0xf726b22c0a85bee49645,0x8150b7cca6c6b02a16fb,0x9458d605427f329c12c0,0xa85f6e4d8258150b7cca,0x6c4b02a1e79955896054,0x2df728b12c0a879e5956,0x258150b7ccb284b02a1e,0xb96450960543dd2c4a12,0xc0a84fe64b8158150bbd,0xcab02b02a177b9558560,0x543cf2cab0ac0a85dee5,0x53158150f6cb1a62b02a,0x11ff9261e765023fb2bc,0x12eca0577e4d825d940a,0xfdc8304bb2811fd92e05,0x76502b7f28c0aeca047f,0xe5586dc940adeca4ecb9,0x2815f9909d9725023ff2,0xac3ec4a047f66375d894,0xcdfbab09b12819fb756,0x36250277b29c3ac4a04,0xfe6438758940a7ecb50e,0xb12813df9361d625027f,0x720c3ac4a057b64b7658,0x940af7c92ecb12811fd9,0x7e156250277b29c2ac4a,0x47f6637558940af6c96,0xeab12816f990d9562502,0x3fb2fc0ac4a04ef65381,0x589408fecc50ea92815e,0xd92a1d525023fb31bb2a,0x4a047fe6176549408fec,0xc2c5b8a819ed8258b715,0x23ff24c3ec2a047f663,0x72d8540cdec26e5b0a81,0x9fb72603615023fb25c3,0xac2a04ef65387585409d,0xfca30eb0a811fd97e0d6,0x15027f321c1ac2a047f6,0x5f82585409fcc8704b0a,0x811fd96e1d315023ff2e,0xc3262a067de1d614c540,0xbddca30ab02815f992dd,0x560503d7324b22c0a07a,0xe5918358140afccaee6b,0x281cfb75d8d605039f6,0xeab1ac0a07b65cd63581,0x40f5cb2304b02817db93,0x60960502bf32bb92c0a0,0x67ee177258140edcb26e,0x4b0281eb9645c9605039,0xf6ebb12c0a06bee15625,0x8140e7dbaac4b0281eb9,0x9458960503dd2e4b12c0,0xa07ae5916258140f5cb2,0x2a4b0281ee9625496050,0x2f7728c0ac0a07ae5918,0x158140e7cb1ee2b02815,0xf992dc5605039f2c5b8a,0xc0a07ae5917158140f5c,0xb22c2b0281eb9644c560,0x503db2c698ac0a06eee5,0x18654140afcc96eca828,0x13f9989d950502bf32f3,0xb2a0a05de6567654140b,0xdcca4eca8281d7b955d9,0x50502bf724bb2a0a05de,0xe557654140ebdbb2caa8,0x281d797659550502ef72,0x6b2aa0a05dee49655414,0xddcc32c8a8281f39955,0x9150503e72cab22a0a05,0xeee4d6454140bddc92c8,0xa82813f998d8d50502bf,0x32fb1aa0a05de6576354,0x140bdcca6c6a82815fb9,0x758d50502bf32db92a0a,0x67e61b7254140ebcb2e,0xe4a8281db964dc950502,0x7f331b12a0a057e65f62,0x54140d7cc36c4a828177,0x995d8950503cf2cbb12a]) else (natLimbs [0x8560483d,0xf2cab0ac0905fee51615,0x8120efcba2c2b0241ef9,0x6458560482ff330a8ac0,0x905fe6595158120fbcb2,0xaa2b0241ff1615456048,0x2ff330a0ac0905fe6594,0x158120fdcb2282b0241f,0xe96250560483fe302a0a,0xc0907fc5854158120dfd,0xca30ca8241bf99461950,0x4837f722c32a0906fe64,0x58654120efcca2eca824,0x1df9915d950483ef328b,0x2aa0907de6456554120e,0xfd4b2e8a8241df9965d1,0x50483bf32eb22a0906fe,0x6196454120efcbb2c8a8,0x241f799559150483ef2c,0xab22a0907fa649645412,0xff4ca2c4a8241fe9645,0x8950483fd322b12a0906,0xfe6196154120efcbb2c2,0xa8241f7b9558550483ef,0x2cab0aa0907fa5896154,0x120cfecaf04bb2219fd9,0x4e09764433fb2ac36e48,0x867f65186dc910afecad,0xeb12215fd94a1d62443,0x3fd0ec2ac48857fe6175,0x58910e7f43acab12219f,0xe8761162442bff30ba2c,0x48857f65a8754910cff4,0xbb0ca92219fe87619524,0x42bff30bb2a48875fa1d,0x6554910ef74bac4a9221,0xdee87589524433fd2ec3,0x2848867f25d8650910ef,0x74bac4a1221df6975496,0x1442ff724c2ac0885fee,0x498458110dfcc2b06b02,0x21dfb7560d60443bf2ea,0xc1ac0886fe6118358110,0xefdba306b0221df97460,0xd60443df2c8c1ac0887b,0xe6156358110f7cc22c6b,0x221bf98560960443bf6,0xeac12c08877e5d582581,0x10dfcc2304b0221dfb74,0x60960443bf2e8c12c088,0x7be5918258110efcc2ee,0x4b0221df984dc960443d,0xf32ab12c0887be615625,0x8110f7cca2c4b0221ef9,0x8458960442ff730a92c0,0x885fe6615258110efd4b,0xaa4b0221f79855496044,0x2ff330a12c0887ee6114,0x258110ff4c1284b0221f,0xf18350560443fe304a0a,0xc0886fee4d8654110dfc,0xc9b0ca8221bfb9261950,0x4437f324c32a08877ea5,0xd6254110fbccaac4a822,0x1f7996549504437f726c,0x3280886fe64d8650110d,0xfdc930ca0221bf992619,0x40442ff724c3280886fe,0x6198250110efcbb304a0,0x221fb96460940442ff73,0xb1280885fe661625011,0xfdcca2c4a0221fe9825,0x8940443f730ca1280887,0xfc60961501108ffc8305,0xba2c31ff92603745863f,0xf2ac1ee0b0c7fe5183dc,0x1618ffcab05b82c31ff9,0x460b705863ff2ac36e09,0x8c7fe5186dc131aefca2,0xc7b82631fd94e1573d82,0x3fb2bc22e7b047fe4984,0xdd5608ffc9303baac11f,0xf92617745823ff24c0ee,0x8b063fdd78259160b7dc,0x8304b22c11ff94617735,0x823ff2ac26e6b047fe51,0x85dc9608ffcab09b92c1,0x9dd75e0d725833bae9c1,0xae4b06b7593835c960b7,0xdc8308b12c16ef925d16,0x258357f08b22e2b0577e,0x4d725c560d77c12c4b8a,0xc1abf84591615835f2c7,0xc02c2b04fe64b8058560,0xd7cb1700b0ac1adf8558,0xd31582dbf28b1a62b06b,0x7e11634c5608feca704b,0xb2a15df9360976542bf7,0x20c12eca847f64b815d9,0x50abfcab02bb2a15bf94,0x605765423ff28c3ec4a8,0x63f5d984d89509bfcab0,0x3b12a1cef925d962542b]))) else (if j<6 then (if j<5 then (natLimbs [0x61ebf845,0x91614c3dbb26b22c2987,0x3f5d96458530ddfc22c8,0xb0a61bdf8558d614c3db,0xacab1ac2986f7e116358,0x530f6eb22c6b0a619fd8,0x65d9514c3bf720bb2a29,0x877d5d96154530fbbcaa,0xc2a8a61fd563585514c3,0x3fb0cbb2829877ee4176,0x50530efabb2c2a0a61fb,0x794585414c3faac6b0a8,0x2985fee518558130bfdc,0x8b0ab02617fb95611604,0xc37f30ac22c0985fee45,0x8458130f7ccaac8b0261,0xef985591604c3df322b2,0x2c0987be5956458130bf,0xdcab02b0261bf9856056,0x4c2ff728c0ac0986fe6,0x118158130f7cb2302b02,0x617fb95585604c3df2ca,0xb0ac0985fee516158130,0xf7cb22c2b02617f99854,0x5604c2ff32ca8ac0987d,0xe5955158130fecb1aa2b,0x261ff161545604c2ff3,0x30a0ac0985fe65941581,0x30fdcb2282b0261fd963,0x505604c3fe302a0ac098,0x7fc5854158130affcab0,0x8bb2419fd8561176483b,0xdf24c22ec9057fe45845,0xd920efdc8308bb2415ff,0x94605764833fb08c0aec,0x9077ee41815d920afeca,0xd0cba2415fd91a197448,0x2bff2ac32e890777e4d8,0x65d120ef7c930cba2415,0xff9161974483bf720c32,0xe89057fe59855d120cff,0x4330aba2419fd8661574,0x482bff2cc0ae89067f61,0x9815d120cfecc2ebb224,0x19ff9561d644833fb2ac,0x3ac89067fe458759120c,0xfec8b0eb22415ff9561d,0x64483bbf26c3ac89077e,0xe418759120cfec3b0ab2,0x2417f79161564482bff3,0xbaac89067fa61755912,0xafecc2eab22419fd985,0xd564482bff2cbaac8907,0x6f6517559120e7ec3aca,0xb22419fd87595644839f,0xaecb2ac89076f6557459,0x120edec2ae8b2241dbd6,0x55d164483b7b22ba2c89,0x6fb6158259120ef6bab,0x4b2241eed6560964483,0xfd720c12c89067f61d81,0x59120edeba302b2241be,0xd82605644833ff2cc3aa,0x89067fa598755120cfec,0xb30eaa2419fc9661d544,0x833fb30bb2a89067f619,0x7655120eefc9aecaa241,0x9fd985d3614833faedc2,0x2c29067fa617458520cf,0xecc2e8b0a415ff965d16,0x1483beb22ba2c29073f6,0x5d6458520f5fc22c8b0a,0x41eed9259161482bfb2e,0xb22c29073f5d96458520,0xddfc22c8b0a41dbd7459,0x16148377f28c32829067,0xf6617650520cfec32eca,0xa41ddf935d941483b7b,0x2eb22829076f5d964505,0x20fd6c92c8a0a41df576,0x58541483f6f28b0a8290,0x7ed5916150520bfdca30,0xab0241feb9261560482f,0xf722c2ac09077e659755,0x8120efcca2eab0241df9,0x915d560482ff72ac22c0,0x906fe6158458120efcba,0xb08b02417fb916116048,0x3bf32aba2c09077e6157,0x458120efcb2ae8b0241d,0xf9915d160483df32ab22,0xc0907be6156458120f7c,0xc8ac8b0241df97559160,0x483df2cab22c0905fe66,0x15458120bfccb2a8b024,0x1f798555160483ef2caa,0xa2c0907ee5915458120f,0xf4aa2c4b02417fb95605,0x604837f30ac0ac09077e,0x5d58158120bfdca302b0,0x241bf98460560483bf2e,0x8c0ac0907be591815812,0xbfdcaac2b0241df9755]) else (natLimbs [0xcbceca92,0x819fd879d952502fdb25,0x3b2a4a05fe6427654940,0xaffcc2eca92819fe985d,0x9525033fb30bb2a4a067,0xfe197654940cfec32eca,0x92813fd985d9525033ff,0xebb2a4a067f61d76549,0x40cfecc2c5b8a815ff92,0x5d971502bff2eb12e2a0,0x57f65d625c540ef6b92c,0x4b8a819fd9261f615027,0xfb30b96c2a067f61d72d,0x8540ddec22e5b0a81bed,0x825cb615037f2e4c06c2,0xa04ff64b87585409ffc9,0x30eb0a815fd92dd96150,0x2bff24bb2c2a073f5d96,0x3585409fecbf04b0a815,0xfd96dc9615033ff0eb92,0xc2a067f61d7258540e7e,0xbb2c4b0a81df5725c561,0x503f7728c2ac0a05fee4,0x98558140fbcbaacab028,0x1bf98560d60503bf6eac,0x1ac0a077e5d57358140f,0x7cbaec6b0281ef98558d,0x60503df2eab1ac0a077e,0xdd56358140f7cb2ac6b0,0x281bf98560960503bf6e,0xac12c0a077e617725814,0xefcb2ee4b0281bfb855,0xc960503bf2eab92c0a07,0xee5917258140f7cbaec4,0xb0281ef99558960503df,0x30ab12c0a07be5d56258,0x140f7cc8ac4b0281dfb7,0x558960503df2cab12c0a,0x7fa5c96258140bfdcc2,0xa4b02817f99854960502,0xff72ea92c0a077ea5d52,0x58140bfccbaa4b0281df,0x99754960502ff72ca92c,0xa05fe6595258140fbcc,0x2aa4b0281f7965549605,0x3f72c8a92c0a07fa589,0x5258140dfcb9702b0281,0xbf98360560503df2c6c0,0xac0a05fee498158140df,0xcc1302b0281dfb726056,0x503df2c4c0ac0a077e6,0xf7158140efcc16e2b02,0x81df9725c560503df2c4,0xb8ac0a07be58d6158140,0xefdb92c2b0281ef96258,0x5605037f726c32a0a06f,0xe64d8654140dfdc930ca,0x8281bf99261950502ff3,0x273b2a0a05fe64a76541,0x40efdc9aeca8281df993,0x5d950503bf724bb2a0a0,0x77e6497654140bfdc9ae,0xca82817fb925d950503e,0xf32eb2aa0a07de5d9655,0x4140fbcc9acaa8281f79,0x9259550503f7326b22a0,0xa07ee6496454140dfcc3,0x2e6a8281df9765cd5050,0x3ef2cab9aa0a07ee5917,0x354140bfccbec6a82817,0xfb9758d50502ff32eb1a,0xa0a06fe6196354140efd,0xbb2c6a8281df97658d50,0x503ef2cab1aa0a07ee59,0x16354140fecb9ac6a828,0x1bf9865c950503bf4ecb,0x92a0a077e5d97254140f,0xbcb2ae4a8281fb9645c9,0x50502ff32fb12a0a05fe,0xe5d6254140efd4bac4a8,0x2817f99758950503bf32,0xeb12a0a06fe619625414,0xefdbb2c4a8281df9765,0x8950503ef32ab12a0a07,0xde5956254140fdcca2c4,0xa8281fb96458950503fd,0x2e4b12a0a07de9d95254,0x140fbcbb2a4a8281fba7,0x650950503f72eca12a0a,0x57fe518759530cfec3b,0x8b2a617f791611654c3,0x3fb0ec0aca9857fe5587,0x59130cfec3b0ab22617f,0x791615644c39fb2eb2ac,0x89873f61d6559130e7eb,0xb2cab2261bdd8560d644,0xc3dbacac1ac89867f61d,0x8159130deec1b02b2261,0xedd65591634c33faedc2,0xac29873f65d6558530f3,0xfc2acab0a61cfd765956,0x14c36ff0ab2ac29867f5,0xdb8458530e7ecbac8b0a])) else (if j<7 then (natLimbs [0x58560d7f,0xc22c6b0ac1aff8458961,0x5833ff29c12eca867f65,0x3825d950cffc8f04bb2a,0x19fd91e0976542bfb29c,0x12eca867fe13825d950a,0xffca304bb2a19ff84609,0x765433fb08c12eca8777,0xe4d825d950ef7c1304bb,0x2a1dfb90609765433ff0,0x7c0aeca857f64b815d95,0xcffc1702bb2a19fd82e,0x5765433ff06c0aeca86,0x7f60d815d950affc9302,0xbb2a19ff82605765433f,0xb04c0aeca867fe5187d8,0x950cfeca30fb12a1cff9,0x45db625439fb28bb6c4a,0x857fe518758950ef7c93,0xeb12a1cff945d962543,0x9fb28bb2c4a873fe4576,0x58950e7ec8aecb12a15f,0xf945d962543bdf24bb2c,0x4a85dfe518558950affc,0xbb08b12a19fd87611625,0x439faecc22c4a86df615,0x8458950e7ebb2c8b12a1,0x9fd87605625439faecc0,0xac4a85dfe558158950db,0xec2b02b12a1bf9846016,0x25437f302c02c4a867fe,0x617650950cfecc2eca12,0xa19fd865d942543bdb24,0xbb284a867fe4987d8550,0xcfec930fb0aa15ff925d,0x9615439faecb1ac2a85f,0xee416358550e7ebb2c4b,0xaa1b7f85589615433fd,0x30bb262a867f261764c5,0x50bfdc9308b02a1ef993,0x59160543df324b22c0a8,0x6fe6118358150f7cb230,0x6b02a1ef98458d60543d,0xf2c8b1ac0a86fe611825,0x8150f7cb2304b02a1ef9,0x9458960543df308b12c0,0xa87be6456258150f7cb2,0x2c4b02a17f9985096054,0x2ff32ca12c0a87de5954,0x258150fdcc2284b02a1f,0xb96450960543fd304a12,0xc0a87fa5894258150dfc,0xc1b02b02a1ef96360560,0x542ff724c0ac0a86fe60,0x98158150f7cb1302b02a,0x1ef96358560543df2c4b,0xac0a867f649879d940c,0xfecaf04bb2819fd91e09,0x76502bfb2bc12eca057f,0xe55825d940cffc2b04bb,0x2819fd8560976503bbf2,0x6c12eca077ee41825d94,0xafec9702bb2819fd82e,0x5765033ff06c0aeca06,0x7f60d815d940affc9302,0xbb2819ff82605765033f,0xb04c0aeca04ff657825d,0x940befc9b04bb2817fb9,0x609765027fb25c0aeca,0x5efe51815d940cfecab,0xdb92819fd9161b72502,0xbfb2b3b2e4a057f64676,0x5c940affcaaecb92815f,0xf915d9725033fb2ac3ec,0x4a04ff66175d8940cfec,0x3aebb1281b7d855d7625,0x377aeac26c4a06fe5d5,0x80d89409fecaf0eb1281,0x5fd95a1d625027ff2ac3,0xac4a06f7e4d8758940df,0xdc830eb12815ff9561d6,0x2503bdf24c3ac4a077ee,0x418758940bfdc830eb12,0x815fd95dd962502bff2a,0xbb2c4a04ff65f8558940,0xcff43b0ab12819fd8761,0x562502bfb31baac4a057,0xf65b7558940cffc3aeab,0x12819fd875d5625039fd,0xeb2ac4a073f61d65589,0x40e7fbb2cab1281cfd76,0x5956250377b0ac22c4a0,0x76fdd58458940f5eb2b0,0x8b1281fbb9061162503b,0xdaecb92c4a077b5d5725,0x8940f77b2ae4b1281eed,0x655c962503f5b08b92c4,0xa04ff65f8158940cff43,0xb02b12819fd876056250,0x377b08c0ac4a057f65a8,0x754940affcb30ea92815,0xfd98dd9525033ff0dbb2,0xa4a04ff6627654940afe]) else (natLimbs [0xd410d29,0x8d14cd000cf38ce18ccc,0xccbd8ca8cc940c8a4c78,0x4c60cc518c424c388c31,0x8c250c130c068bfa0be5,0x4bd34bc6cbbd0badcb9e,0x8b8f4b82cb764b670b5a,0x8b4b4b3c0b2ccb154b03,0x4aee8ae20ad58acbcabc,0x8aad4aa0ca944a8a8a7b,0x4a6c0a5f8a530a43ca37,0x4a2aca210a174a0ac9fe,0x49f489eac9de49d1c9c8,0x9b8c9af09a5499b898f,0x9828978c96c495fc953,0x4946c93d09308926c91d,0x913490408f4c8e848db,0xc8d208c588b648a70897,0xc88e08818875086b485c,0x84cc84048368827481d,0x8813c80747f807e8c7df,0x7d547cb87bf07afc7a3,0x47914787877dc7714764,0xc758474bc73c87300720,0xc71186ff86f306e686da,0x6d046c686ba06b046a1,0x691c682867346640654,0xc6458630c62186150603,0x5f3c5e485d545c8c5bc,0x45aa459b058e857f456d,0x455e0551853f85304521,0x511c50284f344e404d4,0xc4c844b644a184924485,0xc476846744554448c439,0x842a441b040bc3f9c3e7,0xc3d883c943bcc3ad839e,0x438f037fc37083614352,0x3400330c32443150305,0xc2f942ecc2e042d102c1,0xc2b282a342940284c278,0x4269025c825002438231,0x821f820d81fb81ec41dd,0x1c841b641a44197c188,0x8179416f8160414e4139,0x812d0118410640f440e7,0xc0db40cec0c240b5c0a9,0x40974088007b806c4062,0x80534046c037802b001e,0x800f400033feebc02c6b,0xe7fdd38058d61cfecab,0x5b82c39fd9460b70587,0x3fb24c26eab04ff64b84,0x5d560bfbc8b08baac13f,0xd94e0975582ff720c12e,0xab04ff64b815d560bdfc,0xa302baac19ff92617745,0x833fb24c2ee8b04ff64b,0x855d160bdfca30aba2c1,0x7f79161574583b7f28ba,0xae8b057fe49755d1609f,0xecaf04ba2c19fd75e097,0x4582ff720c12e8b04ff6,0x4b815d160b7fcab04b22,0xc1cff7560964583df720,0xc12c8b067fe5185dcd60,0xcfeca30bb9ac19ff9161,0x7735833fb22c2ee6b067,0xf65584dcd60cfec8b09b,0x9ac15ff945d573582bff,0x22baae6b057fe55745cd,0x60affc8ae8b9ac1cfd75,0x59173582dff28baac6b0,0x5bfe457558d60b7fcaae,0x8b1ac1cfd755d163582d,0xff22ba2c6b067fe5185d,0xc960cfeca30bb92c19ff,0x91617725833fb22c2ee4,0xb067f65584dc960cfec8,0xb09b92c15ff945d57258,0x3bdf24baae4b057fe457,0x55c960affcaae8b92c15,0xff915d1725839faeab22,0xe4b05bfe558458960b7f,0xc8b08b12c1efb9061162,0x582dff2aba2c4b073f5d,0x57458960b7fc8ae8b12c,0x15ff925d571582bff24b,0xa2e2b067fe15735c560c,0xffc22e6b8ac1cfd645cd,0x715835ff0ab1ae2b073f,0x5d5635c560d7fc22c6b8,0xac1cfd7458d715827fb2,0xbc12e2b067f5d7825c56,0x9feca704b8ac19fd74e,0x9715835fac9c12e2b06,0x7fe15725c560cffc22e4,0xb8ac1cfd645c9715835f,0xf0ab12e2b073f5d5625c,0x560d7fc22c4b8ac1cfd7,0x458971583bf2e7c02e2b,0x7be58f805c560bfcc97,0xb8ac1df972e0171583,0xdf2c5c02e2b06bfe1563])))) else (if j<12 then (if j<10 then (if j<9 then (natLimbs [0x6651a63f,0xa635e631a62aa623a619,0xe610260925ff65f025e9,0x25df65d025c3a5b9e5b2,0xe5a6659ca58d6583a579,0xe5702563a55ca55b2559,0xa54a653de539a52d2520,0xa514250a64fb24f164e4,0xe4d5a4cea4c4e4bde4b6,0xe4ad24a624a1e492a48e,0x6484a46fe4636456e44d,0x24436439a4356428e421,0xe4156408e3ff23f2a3e6,0x23dc63d2a3c363bf23b2,0xa3a8e39f2392a386237c,0x636fe36ba35c634d2343,0x6336e32a631b230be2ff,0x62f5a2eea2e7a2d862ce,0xa2c4e2b5a2abe29ca298,0x628be27f6272e26be264,0xe25b224ea2422235a22b,0xe224e21b22116207a1f8,0x61f421ed21e0a1d9a1d2,0xa1c8e1bc61b561ae61a4,0xa19ae196a18a21806176,0xa16ce15ae14e6141e135,0x6128e119a10d210620ff,0x20f2a0e620df20d560c8,0xe0bf20b2a0a6209c608f,0xe0862076e06d2060a056,0xe04fe043603c6032a02b,0xa024a01ae016a00ce005,0xe0019ffd5ff65fe71fe2,0xdfd91fd21fc59fc15fba,0x5fb09fa99f979f859f7b,0xdf6f5f62df591f4c9f40,0x1f339f245f151f0b5efc,0x1ef25ee89ed95ecf9ec3,0x1eb69eaa1ea05e8e5e81,0xde729e68de56de4fde46,0x1e341e24de12de091dfc,0x9df2dde0ddceddbcddb5,0xddac1da25d989d895d7c,0xdd6add5e5d575d505d49,0x5d425d35dd2c1d1f9d10,0x5d095cff9cf5dcec1ce2,0x5cd89ccedcc51cbb5cb1,0x9ca7dc9e1c945c87dc7e,0x1c719c651c55dc4c1c42,0x5c35dc2c1c1a1c081bf6,0x1be6dbd79bcb1bb91bac,0x9ba01b939b89db7d5b6e,0x1b5edb525b45db33db24,0x9b1adb0e5aff1af55ae6,0x1ad99aca5ac09ab6daa4,0xda985a915a879a7b1a74,0x1a621a559a3e1a345a27,0xda1b5a0eda0519f899ee,0xd9e259d5d9cc19bf99b5,0xd9a9599cd9931986997c,0xd96d995e594f193d192d,0xd91e990f5902d8f398e4,0x58d518c058b1189c588a,0x58785866585f5850183e,0x1829581a180ad7fb97ef,0x17d217c2d7b917ac97a2,0xd7965789d78017765767,0x1757d74b57419737d723,0x1716970a170056f696ec,0xd6e056d3d6c756bd96b1,0x16a1d6955686167c566f,0xd6635659964fd6409631,0x5627961dd6115604d5fb,0x15ee95e215d855cbd5bf,0x55b015a3958ed5825573,0x1563d551d53fd52dd51e,0x9512150594f0d4dc14cc,0xd4c5d4b694a1d48a5472,0xd460d4545445142d941b,0x940f13ffd3f353e6d3d7,0x93cb13be93b213a2d390,0xd37ed3725365d3569347,0x533813209311530212e7,0xd2d892c112b1d2a29296,0x128992779268525e924f,0x523d522e122192151208,0x91f951e751d551c611b6,0xd1aa519b118bd177116a,0x9158914951349125511b,0x9111d10290f610e990d7,0x90c590b650a450925080,0x506e505c504d103b1034,0x102d102350141004cff8,0x4febcfe4cfdb0fc38fb7,0xfaa8f9e0f918f87cf80,0xcf770f6a8f5b4f4c0f3c,0xcf330f23cf1a0f104f01,0xef1cee28ed8cecc4ebf,0xceadce990e89ce800e79,0xe6c8e5d4e50ce418e2f,0x8e204e110e048df54ddd,0xcdce8dbc8db2cda64d97,0xd8a8d7e0d6ecd5ccd53]) else (natLimbs [0x7d070808,0x807f0e07a202201fc381,0xd89c0207f0e076202200,0xd05b0710f076303d00c0,0x381b83b140303d01c0ec,0x402085b0710f076280e0,0x6e0ec302e0581e80e076,0x2e0e41603c1e88040058,0xe01e0dc508183a0783b,0x130704001e0ec4024040,0x700f06e281201403807,0x83b178abb8a1f89af893,0xf88cf87db873f867785d,0xb853f84a3843383c3835,0x382b781ef81ab80e3804,0x77f7f7ee37e477d7f7ce,0x37c477bd77b3b7acb7a0,0x3796778cb7803776776c,0xb7603756774737403733,0xb72737203719370f7708,0x76fbf6f236e876d936cf,0x76c2f6b3b6a4769ab68e,0x3684767ab66e3664765d,0x7650f6447637f62b7621,0xb6127605f5f6b5ea35e0,0x75d3f5ca35bdb5b3f5a4,0xb595758bb57c756ff566,0x3559b54a7543753c752a,0x7520b519b50ff5063501,0xf4faf4f3f4ea34d834d1,0x34c4b4baf4ae74a4b49a,0xf4913484b478346e7467,0x7460744e7441f4357426,0x341c7412b40633fc73f5,0x73e8f3dc73cff3c633b6,0xf3aff3a6339c738a737d,0xf374336a7360b3517344,0xf33b33317327b3187306,0x72f732f032e3b2d9f2d0,0x32c932b9f2ad72a0f297,0x32903289327f726d7263,0xb259f2503243b234722a,0xb223b219f20ab1fb71ec,0x31dcf1d331c6b1ba31ad,0xb1a13191f18af17bb171,0xf1657153713eb1323120,0x3119310f7108710170f7,0xb0eb30e170d4f0cb30be,0xb0ba70adf0a1709d3090,0xb089b07ff076306c705f,0xf058f051f04af043f037,0x702af021301a30133009,0x6fffaff5eff1afed6fe6,0x6fdf6fd2efc92fbf6fb8,0x6faeafa7af9def96ef92,0xaf862f7f2f782f73ef6a,0x2f632f56af4cef432f3e,0xef352f2e2f272f1d6f16,0x6f0f6f05aefbeef4eeed,0xeee16eda6ed36ec9aec2,0xaebbaeb4aeadaea6ae9f,0xae98ae972e95ae866e7f,0x6e786e692e622e5b2e54,0x2e4a6e436e39ae2fee26,0x2e1f2e182e0e6e04adfa,0xedf3edecede5eddeedcf,0xadc8adc1adbaadb3ada7,0x2d9aad90ed81ad77ed6b,0x6d646d5aad50ed446d35,0x2d28ad1eed152d0b6cfe,0xecf52ceb6ce46cd7ecce,0x2cc72cb7ecab6ca46c9a,0xac8e2c81ac7d6c6e2c67,0x2c65ac592c4f6c486c44,0x2c3d2c336c242c17ac10,0xac06ebf7abedebe42bda,0x6bc86bbbebb22ba5ab96,0x6b89eb82eb7beb722b60,0x2b53ab446b3aab30eb27,0x2b126b08aafc2af26ae5,0xead96acceac32ab96aa4,0xaa982a912a8a2a832a7c,0x2a752a6b6a5c2a4faa48,0xaa3eea352a2b6a246a1a,0xaa13aa0caa02e9fbe9f4,0xe9ede9e9a9dd29d369cc,0x69c569b8e9af29a2a998,0xe98f298829812977696d,0xa95e6954a94829412937,0x692da91e6917690828fb,0xa8f1e8e568d8e8d1e8c8,0x28bba8b4a8a8289ba894,0xa88ae883e87a28706863,0xe85a28532849683ce833,0x2826a81fa81b680ee807,0xe7f8a7f1a7ed67e3a7df,0x67d5a7c667bca7b2e7a6,0x679f6792e786677f6775,0xa76be7622752e7466739,0xe7302723a717270aa6fe,0x26f726f026e0e6d466ca,0xa6c0e6b466a5269b6691,0xa687e678a66ee665265b])) else (if j<11 then (natLimbs [0xe0cc350f,0xc1c0a4402e61b0710f42,0x2816420838c350f1422,0x83b05343f070a1170750,0xf0f0710f0760a4408bc0,0x44be0e101d83d41c1817,0x2c83810d0f144c817c1,0xc43c108a0b84a60e41e2,0x60fc1c114302e05107c0,0xe07a2e0ec1e114341f83,0x81d8602a07e0e0762098,0x81f8380fc8a158808a41,0xf0381d8ac3810c0f0d87,0x2181e1d0e41e0dc3041,0x4381120f100c82004543,0x9078a07e8720f0442018,0x50c07e0850e41e350e41,0xe0f43a1c085078706a87,0x28641e202341f4381e88,0x8c1dd0e41e2010a1c83,0xc1e8805e08286a1c83c5,0x82083e8703d100821241,0xf4381d8a05e08286a1c8,0x3c5030a180fc10a1c83c,0x602e0f41d90e104a00fa,0x1c0f4402143a07823128,0x700f076180fa1c0ec331,0x403e8703b1010b0e81e1,0x816a1e8381082e140b02,0x1a1e838148a0580820ea,0x1e070502e05907021a1e,0x281661f0381102e140b3,0xf81c0a4110a0610b410,0x81cc3c504846dc2c1642,0xc3e070f0581202181cc,0x3c581cc3c1c83b101211,0xb82c84187c0e1a0b0246,0x1f038108a0850800ea1e,0xdc542c0420750f03829,0xf81c0ec1b894680750f,0x6e2610f0a07203f0182,0xc301661f0381703d1608,0x40e42cc3c402c0ed87c0,0xe0522816424a1987c0e8,0x20301842d0420730f140,0xb40e61e0f4482c841c2b,0xf81c0f4682c05e0730f,0x42281281c25d8783b16,0xb21061f0381d8b0580b,0xb0f81c084582c0ec4bc0,0xe07a289702c03a8783d1,0x44b81081d43c1d8a6288,0x7c0e076201642062a071,0xf0763016e0225cc500e,0xa1e0ec70200f50703b06,0xe2d010768381e880581d,0x81041c0f4502c25c1ea0,0xe0762d1a03885a0820ea,0x1e321641c08687881140,0x5e0f41c0f450160f607c,0xe06e280b81f03908037,0x140a82081f0381b8a114,0x800bc1f0381e8c1250b,0x20b07b03b078c04105a0,0xf81c0f4502c02e0760f0,0x7a2a0b81c83c1e8802e0,0x740f1280f45092252074,0xf07a281601703a0783d,0x150840b81f0381e8a052,0x5c0f81c0f4512902c07,0x40f07a2c1001683a0783,0x7144a80b04003d070371,0x89180b81e8381e8a0420,0x7a0e07a209441603d070,0x3d140903b81f0381b8a0,0x7e07c0e06e208a81d03c,0x1d8804a0740f07620160,0x2503a0783b160900a81f,0x381d8b04a0740f9140e,0xc50242280740f0762812,0x82083a07837140941001,0xe8381b8a0490740f0762,0x28a42403d0703b140e82,0x3e07040440a013c201,0xdc16d1f41c482d0480,0xc03ba1e83860308480b3,0xf07703860428610b012,0x61f03860308480b30f07,0x7038606e84b0710f0762,0x82242d8388783b140b09,0x982482c8c60e81e39188,0x242670720b01e3094824,0x82c0780e214301623763,0xd07080edc240e71e0e45,0xe05c000dc86d1e2822d1,0xe4383e05c000dc86d1e2,0x821b0805c0b58f41c301,0x20422601541631e83870,0x76e11c78431010c16055,0x5c8538f01c381607a45,0xd05e8f81c303d13245d0,0x5a8f81c320b21423e070,0x80840ff0e41e201b0400]) else (natLimbs [0xe11c0b85,0x81c0dc670ae05c240e06,0xe2b847020e41109981c3,0x3857020e41109881c303,0x9b0b612c0a0e06e3585b,0x96041120e072302402c,0x46d0320eb1e302113085,0x8c7e0e14120162368190,0x758f18c78430b8004309,0x75840861b85708e0411,0x40e15c2b8470381c110a,0xe15c08410862585b080f,0xc218811821858394782a,0xc2382ac1406b0700500,0x210c804261b0702a1010,0xa0e30c0a840428388b02,0xa13c2f8185410c441483,0x8150683815040ab0748f,0xc24d0e91e10c422842c,0x47d0e50c2914016a3c87,0x486140a10b51e43a430a,0xaa8728f0e15785707e0,0x4218a0a82190e0c2182a,0x21c191bf0be0683c9814,0x8de85d0341e4c0a11c0d,0x89861d23c591e2618706,0x2600b48f61c250e03023,0xc15080aa0940aa1c23d4,0x30d04a0502a032262870,0x8f1c2381b130c3a478a2,0x6247b0e0e47d0e080d81,0xa51f438403721b81700d,0x1e2847a1d23c21884488,0x508fa1ca185054448853,0xe11f218602842d4790e,0x90c291201443947c8614,0x4c01651f4384d0ba1340,0x822a0e2a1a2244281502,0x3130c38479006e43702e,0x1a3c50460620d08611f,0xc38682d02d0706058c7c,0xe05e200b0420bd07486,0x16c241282c838431e05a,0x702a101541231f0390b,0xa0be0920b31f219070c,0x58c7e0e0d0582f03105,0x8c7a0e181dc16015e17c,0x8171308388025e17c08,0x2105483a0b0e0d01782a,0x6a018c7a0e1c4c21631,0xf8384076063c2f812141,0xc670ae11c083b42405a,0x70e05c0b40681ce3c5f,0xbe041502121403a0b0e,0x85c2b8102e0584c40e1,0xc0804541c1823b0b6100,0x8581086302104605ec2d,0x8402d60507100844c216,0xc1c63c502e05810a0eb1,0xe2c16816838351e10c22,0x7e0742843101040b607,0x6044c8431a0589911f83,0x8401723e0702a100ca16,0x82523e0720ba143c1205,0x406505c0e11e301902d2,0x3f070840e478430c1a01,0x902d23f070a065059861,0x1f838503282cc308fc1c,0x291791e83b058810c152,0xe91e201901605a47e0e,0x144ca0b11f838402582c,0x1520e11e281902c02e47,0xe0e1421a1681683a478a,0x4840c917f09e05058168,0x1c420b07ae040a11781c,0x3121f0882fc089922f03,0x87c16a3e07117130580e,0x54a3c4417039478685a,0x47a0b81d4285c1742821,0x80e91e290ac1623e0708,0x640b48fc1c210391e10,0xc303282cc308fc1c2819,0x41661847e0e1405a0e22,0xf23c404082c47e0e1010,0x99417838478b2180f82,0x61c201f90c081870808,0x987d0e0c1130fa1c1845,0x7ac3e87081141db0fa1,0xc260f61c0f4305d83e87,0x606a4360f61c201a90c,0xc3a078808707b0e0c0bc,0xf61c084170a2658740f,0xc1de0f61c1829c1f438,0x303521b07b0e100d4866,0x1d03c404383d870605c1,0xb0e81e202e04543f070,0x98388782205c20290454,0x3f070808b0750f0f0710,0xf0440a4461f8382286c3,0xf070450cc350fc1c1817,0x30d83887a10140b21030,0xc83a878a1141750fc1c2,0x2ec1c43c1e8861a87e0]))) else (if j<14 then (if j<13 then (natLimbs [0xb014032,0xe050589781c3c16c1703,0x84bb0f15c08970320581,0xea0b81c389812e85a87c,0xec163216c16260c510f,0x81c3216c1625cc500ea1,0xe350f086120bf0643c1e,0x8451505e831470588783,0xd181f016d060dd0590f0,0x7a382041703887837140,0xb60b01d43c1b8a068028,0x161c11c508e0d187d0e,0x108e618c2ce0f09785e0,0x9e0780582282391f42c8,0x48870a0858750f0d0904,0x521e0ec461f838238608,0x4c360e054202141c4581,0x508c3f070470d4360ea1,0xe181822521887e0e140b,0x48661f038890a4484bb0,0x4c1c209a22410c3e0811,0xf070626f05785f0325d0,0x75121c0509a224838405,0x52188d20e108d04741c1,0xe0ea1e10c312e43f0706,0x11c1560ea1e200641d43,0xc15080584ba0ea1e201f,0xa1e10c303e25c87e0e10,0x1a82f00d83f070a0a84a,0x60f41c203400d83b0782,0xa1707e0e08e182a04343,0xb078843b07821054230e,0xc1e11c350d83e870605d,0x4350e41e448502c44887,0x486c1e2823c1ec383136,0xf107864480f84541e20,0x1c07983e870843b07837,0xc2283cc1f438408b83c,0x8703c100f60fc1c181fc,0x1d83c1b8807c1be0e81e,0x221203902e0b10f14090,0x16a1e838412e42bc2f81,0x76061070ec120703707,0x2201661e08a07034140b,0x30f90d039090a0908dc1,0x6424c3e070de17824160,0x1c070200c0eec2d83b02,0xc10218d8480e70480f05,0x8561e05a070341209216,0x81cc3c404205fc2f8102,0x50390b0e0ec09785f02a,0x1a0702a1c0b30f90d039,0x90ac3c218405e0b2126,0x1f038542402bc2f81c00,0x60218e0ec4bf85f0242,0xa0b00e0544018025616c,0x81607625e07100600b2,0x602443e070c25d0b00e,0xa1e221202043c1d84514,0x803cf07e081b81621e0,0xec804846d0b021a1e838,0x602d43d07021100ba160,0x4343d070be088783b080,0x210f06e0f01d8807c87c,0xe06e1005a1e03820037,0x101bc1681683c401683b,0x782a120920b06e05b07,0x8a11c091862060df078c,0x82fc1837824265078c0d,0xc0911841e2037f0683c2,0x38811c0900b41d83c503,0x882fc1a0f08e2837425e,0xc4cc0f144c818816849,0x8183702d03c881604a07,0x89941c281281703d0709,0x9140c918825e0fc120b0,0x6e05a07920de0900f416,0x1105f07e081bc1213282,0xc07918220900b81e8388,0xc0b04a07a0ec16460503,0x205a0760f102381681d8,0x3c44160640918641f038,0x642402d07c0e2302c0ec,0x1e490308e04805c0ec1e,0x284942d04905c0ec1e30,0x1941683e07412140960b,0x81c83c403205a0760f10,0x2381681d83c405e0640b,0x40ec1e2a0b032048c320,0xf81c309403282cc340e4,0x1e321241f0388c60b140,0xc80b02d83e070a26505a,0xf81c201902c02e07c0e,0x140a40b42503e070a85a,0x584702884a07c0e1c4a,0x40b01d03c442d04a07c0,0xe4174286c174280940f8,0x1c281802d82e8501281f,0x38782503c0710ac1628,0x39c1c63c3073838c787e,0x13c0838a11264502d23c,0x1130e100b28f0454384f,0xbe041c8221308386072]) else (natLimbs [0x99702237,0x3896104ce070c8ba0bd,0xa428441642b42917108,0xba85a041846222e07058,0x908242a020e42a056076,0x48d0a214c091a0cc302,0xc0f6044841216c08611,0x5c2850680d00408a2045,0x5c10450420a43042e14,0x2042e102a02086c28608,0x410432088286886c2040,0x84107a0f0107a1220600,0x8008106141002080830,0x940c10e85081021a20c2,0x5040760f010761021235,0xa103128080202002f031,0x1ae02e0860240430311a,0xe02e086810c041c86e14,0x90501810211a21902103,0x80dd808390c8fc0840d,0x404423442604206101ba,0x10b060e4482008580d83,0x6e2c10042c06c183716,0xc1b01086192080f60dc2,0xf011603d8302e1d83602,0x10c323f01d03583a022c,0x7b0605c342160ec1043,0x1024a0b6028584042849,0x80847100ba1007a1c100,0x166098083d02c321012f,0xc041d8804a08301b040e,0xc5c0c46b80860dc17e06,0x30646b808c480ca040f4,0x5a160c1b82ac0c60c8d,0x7011809582076c050b0a,0x47c03b83e026280b8c46,0x884a080c8d10970681c4,0x707c041b860e418b8370,0x4883808c0590800b441c,0x5c10c10c17b83704883,0x808da1490842538083d0,0xd0809407a1b83e020dc3,0x720b1c1a1fe022a1f02,0xce0b808810c153837048,0x7f808c4680b701704230,0x10541407014158205411,0x1ae02104330646b80882,0x2b8083b0d0f807024028,0x402c6098083b024282a4,0xe160f31c0ec3c1e6381,0xd8608987c8e0c1130f91,0xc1b0f91c118361f23823,0x7839878370f0730f06e,0x1c0e61e0dc3049838c78,0x60930718f0e47b0e08e1,0x81a82cc3a478905a47b0,0xe0c0d41691ec38483085,0x947d0e110b09f82fa108,0x70b83a0b18f0cc7e0e08,0xe1c16c1c63d450863f07,0x470d8cb0b708e074103,0x7198c31270ae07410371,0x98c217839a09c2216190,0xb021831611070a0840c2,0x1741c11c504623c1d845,0x1308681d0ba12c103718,0x1191721c1144e0008c47,0x83b101f10e0780dc407c,0xf087060f80b03c21c20,0x1c02ca3c1ec0e141240e,0x76a3c1b8aa3e0703b06,0xe2034034c3e870986705,0xf84f036081b8c4810b20,0xb0924385042c3a878682,0xc8784507a2616c17e0fc,0x1044164360e61e182f03,0x205b0750f141048621f8,0x384e0a0f60cc1641c291,0xae0a838309343c21860d,0x10c89742d43f070c1244,0xb90fc1c250f0861020a1,0xe10c304025c87e0e1287,0x843081ea19b06e050a04,0x31805e0fc1ca28423226,0x4b91601783f0728a224,0x360f61c181c90c43b078,0x808d8760fa1620a32170,0x3c1e8903d8703d0c0e03,0xec1f438421d83c1b8611,0x41f60fa1c2045c1e4381,0xf0807b07e0e0c1060ec1,0xe0dc441d83c1b8608207,0xe0e06e200b81c0df0788,0x3b078370c1040e41e0d,0xc410743c218607105f83,0x21e11c50160590750f03,0x82e0b02c25e87a0e141b,0x81982ce05058441a0b00,0xb13083a878b05b058984,0x1d43c502d82c4c40e61e,0x2e0b81cc3c1c8811c058,0x1681cc3c5f0207203c16,0xc162816c162620730f16])) else (if j<15 then (natLimbs [0x8406c84,0x3000cc26000440e44040,0x8042072c090d68113846,0x104408049020e421328,0x6f840607d00840e50d68,0x10d0d601044183983fa0,0x5800808a408390c4c21b,0x80d808a001c08503400,0x110806c045000d40d000,0x7208840342f8222c081a,0x1921484082078405068,0x4610890ac00501342022,0x2c081a01321031020c1a,0x908c003016020c211be0,0x62819011c0c303002381,0x860dcc2303a062018c10,0x1022132e07040802cc27,0x306e202241014080442,0x643236023818660681b0,0x30c0800830846f818a0d,0xe819816062010309c0c1,0xb8846c046030e0460330,0x2088423602301d811204,0x603308088405c6108df0,0x310c60be08c6021088da,0x610c822c60a46904603,0x3182029237c0c3236023,0x187c0ec0886042211b0,0x10219035891408184e06,0x191a30980c3c1c011c28,0x760dc184330a61050548,0x3821878380d3810c1520,0xe0861e0e08ae10303560,0xdc1843309604604c8382,0x186e141034e04200ce14,0x285460c218610d0702a0,0xc0d3810821a0e0541835,0xd6141a02f140358509,0xc198630a182bb020a410,0x826140d38330d6044092,0xa0c2187439c28410dc0d,0xe70a201aa1ce0430860,0x69c2d0e7022843054e14,0x308640e150610c1510e0,0xc03b03b024144831c1c2,0x5e0880f903202282,0x5030a0d4089a10106a0d,0x1502f10219056060a84,0x5408901805124230308,0x618350680bd4302a1446,0xb810321f02033c014308,0xac1482650c0a8570211,0x282f0280c0605c4c050,0x5e0504c0c0d5810c4482,0x3081e020d41a00605e0a,0x8500c0806706e04306a0,0xd0033837020bc150e094,0x6a81a1c200da06a0403,0x8810c81e8d0c23a83086,0x1b0303e8043034082504,0x6a15418806b40840ac14,0x826054204360686b4088,0x2181181f0e0f817d02c0,0x404440c0d6811181c81,0x86182303e2603435c0b,0x8002390c289804128095,0xb438401340e838610c8,0x1e890c15303435a04443,0x402581c811005300d021,0x81a01321181882041834,0x2483086e0e281901601,0xf81384160b1028161819,0xfc09c08902dc182f08,0x620350680a94302f1418,0x2e04ca18178a06003d8,0x4e042502604614382406,0x2e04468206a0d017a86,0x542a0b0328583c00065,0xb060ac1482650c0a851,0x32e04220606405984604,0x5850780b85031c0a430,0x805a03e0013220440686,0x78108604220402d0b04,0x613002060ec2f0240c21,0x8400e21a0338d1011807,0xe056044a046158107040,0x1184040c20450e811816,0x41c1030808c30460580,0x8184e042823048d02308,0x904073020584b0208c22,0x3408c223e61011860f81,0x7184e04218c17c118c04,0x2111ac0463030780a781,0x60f01e0560443021104,0x35890421810309c08323,0x461301060640b00b40fc,0x9c20c1101a381e04201,0x940ee0781080f817384e,0x4202a81ca1421881181,0x340e50a10c5132235c08,0x4410460be08156850821,0xb8350a0a84086c0c1568,0x510c37020a42b0308618]) else (if j<16 then (natLimbs [0xedc1047,0xc0d011706604403c081,0xb03460ec0881140d5817,0x42011040d3833056044,0x336082c3185b0906858,0x23a120c0f817b02181f4,0x31605090811c1a040681,0x4840644a0408c0d04052,0x4310030c201130ca040d,0x811dc08440c40844082,0x3d85088690b024191221,0xa02c322442c0686e1417,0xa081770a10830861047,0x860a9070811c153850c,0x1520e0861a0e054100a2,0x24c00306805022240502,0x38620c21856141070049,0x81905102382a0823e820,0xac28205d418850e41105,0x81c1056060a84904415,0x106416412020c248306,0xbc0a0c0c0970a0c40a,0x80970410c1834054140,0xa80e140a70b01c390c02,0x9800610c0f8406ac0840,0xe18181ab02203b08c104,0x720c103405441830680a,0x820280482092048208e0,0x50200c25020922142024,0x40020000760dc0a28350,0x22814024101402410490,0x3e07041881140a086080,0xa08608150210808c8630,0xc181ad021183035a043c,0x200a50d0611dc18430c4,0x18430823d82088910a00,0xe190a20e048322441c05,0x6069c104115c1040680,0x88406808840ec81a0106,0xf20c508a0f02035a0420,0x35608204760822048041,0xdc8210154100340a4482,0xc41205860640590ae08e,0x8501621909060de0430,0x4072240807215830680b,0x34160d1090606582583,0x6e2034416072c1a1214,0x8df0404921848240dc4c,0x86c12c18430e03d83086,0x1849416c110b098000ca,0x160e0940705418340541,0x1250d01c150882c1a21,0x20c4c849080c80b60860,0x80b0a82c1a582424203c,0x8c1017e09218302d04b,0x991003f044252184e,0x8084906e0bcc1f04170,0x208608006a0bc4321210,0x1a2060541812c0810490,0x405a1608c160040c1812,0xb0b6084320616c2f0440,0xc218405481c206f4101c,0x8608d005043060dc5020,0xe082287411c18430c22c,0x10a08183b046058c1504,0x2030394106048d0881d,0xc18430e085810540a440,0x7704014b828242821046,0x60c1b8846811840ec1e0,0x5c11c18370c2503906e0,0xc5c1704180c816016c28,0x409210c17b83e082e047,0x6070310b810c107a15c,0x18370c240440720b1c0b,0x83d0a381670411c30860,0xa9c1e851302383038181,0x608ee0a090902dc08340,0x882016c0006109082541,0xb84a0c4c894092192422,0x7a15c1a000900dc74164,0x2b42918120442c094282,0xc0a0442c0ac182c080b0,0x47080e21210a1848c086,0x41c83315025832480dc,0x42060dc240a0dec18760,0xc920370ec192406e1808,0x58141280e028350a0a8,0x250a0a8282501c150604,0x8150405823858104285a,0x141086848c1e85118182,0xad0a1986e081485b0410,0x1290a816c10826782094,0xe09582e082644231a14,0x8507216c11180c0382a0,0x909094090b0474241812,0x50a60830300594298202,0x42839062e103010c0ac0,0xd84120cf08098101a17c,0x1839058e14306760580a,0x2cb0a2c18e1010390620,0x898168415808390660b0,0x40452101c8606c84381a,0x2039044a12840806ac]) else (natLimbs [0x1582044030270408,0x8061181f041181e0411c,0x21841240e08305f6105c,0x3385b05860d040844b04,0x2216b0482c3092086c08,0x78670b60b0c0b38209c1,0x8430805585090c212508,0x1e18c2d84b4208a10101,0x5214421851022034b041,0x814909208238884823a1,0x60c05021b021817814e1,0x7800905c1ac180c80417,0x83018167081047702e10,0x3034e04208a069c23811,0x23b8170a1845034e043,0x272144181b100f48530,0xa1815908610303c61140,0x81a101b984072189b032,0x40205e831700021084d8,0x18201a0c43080de41a83,0x1300021080b3840823b8,0x1708181a7021045034e1,0x1c08811dc0b850c2281a,0x702180a90ba0c4118514,0x21e83504181190ba0cc2,0x88052426832006105022,0x61341a810342984d0610,0xc3031029c2f001380381,0x42190083105c3031610,0x8004710c2c825041e000,0x42101190a2040d080444,0x81a908201a02aa06408,0x804c41c8103620375080,0xe4304626c41d00400298,0x35020de418808c4d8834,0x10405306a041bc83101,0xf02eb041814903208228,0x80f014d820c0d00a9021,0x1440476082286052c1c8,0x1400a045014612c1a810,0x8a2a84b0610c307a08f4,0xa0008a283d304a16410,0x808d000450c1d9825032,0x8403405a081835022b8,0x306e141008a101a02d04,0x1c1982502302102c1143,0xa0008c207740011860ee,0x800230dc202e05c20406,0x9c084069c23810c23834,0x7086042258218c258208,0x2484305ee10401560cc1,0x760dc0984304242f306,0x10c308760c178610c179,0xe0c0d81a30760440920,0xf5c1581100d182b02181,0x1706101eb08101b03561,0x1c1183b02304507c0b9c,0x10806808d84302201ab0,0x8e0cc1581140c8167081,0x847702110305e0640b38,0x41023b81088180b70810,0x4905e83821880640b00b,0x5142044068e074109a09,0xc083d0c1f03d05ce1341,0xa02d45040640b2820dc,0x2700032180be0b613800,0x180143038016c0c82082,0x604b80a0ec23002161e8,0x213025c30714158181ab,0x2283e07b414088828c4,0x8b0b0c2303d3021d8308,0x642c313560c233812162,0x819015a1341016016303,0xd06e02941a81140580a0,0x82182f706a284032059c,0x106125c18430c0d01108,0x1e9034020de418b81482,0xe8113426052040f41f09,0x4005183d0c1e837081e8,0x37080938208e18480722,0x4c4c037c16309713182c,0x306ec141c860dec18390,0xc0c305b060dc403082e4,0x183906e2d8360a10c3b0,0x610c213025f05860600b,0x1260b608508c0f810b8,0x14162d0560b6084c0971,0x41b82a42c60f828a02d0,0x37050c0c80b02c818403,0x4ac12161382d820300,0x58400f611c18431382d8,0x4c0005c0b0b4141c8408,0xd005053060dc5020e082,0x286e0ec0d05086203d04,0x6058c150502030230426,0xd0040bb020dc7a0b604,0x1e83e1023837054c29c1,0xb071823b85080d182702,0x1b8508e100270a1014b0,0x6c003b06e04c29821215,0x18308618470860a88708]))))))
def g251H8 (j : Nat) : Nat := if 4 ≤ j then 0 else (if j<2 then (if j<1 then (natLimbs [0xc5905a90,0x60d06d4a7cc24b11a5d8,0xdef1cbb826490f9686b2,0xcd427700008c2f90bd68,0xf9b003925420611dd230,0x7481aa34550490025c89,0x56000021b3d8f5a1e9c4,0xfb999a9cb20000906300,0xe0660cf8e11fe1bc74,0x9c882fdcbb501c000086,0x79667108da00002c01d1,0x9cb1ab000000001c61e2,0x7aa5c1617d0000000000,0x62458e1600,0x513de2c90000e145b2,0x9170d3c2dd000000009c,0xd2d2f6b1770000827461,0x5e64a069e0902f00a458,0x53909cb047c0d630e880,0xcca55c4027c841ea76d0,0x5cc22d6c2ea24620e0f1,0xe6188b841dc02aa64340,0x7d0000e45c6c1c52d901,0xb2b072ca670000ce0ad2,0xabca0f923f00004dce74,0x18f0a1a091340f218162,0x320000f161409b641704,0x2962946ed5090bb48306,0xc6021169c160c968ad30,0xebb652c21c026871f500,0x16a5fa5d7058603c32,0x62000000002a77c26c00,0xf1830c150000025700,0x81a289d99a1200,0xf191fe49a8f052d400,0x60d20000000040a760,0x113120722226aa302bfa,0x5e511dd15f5cb3d25acd,0xa286ae42bdf8ddd58d4c,0x9529c3305f92f0519325,0x20428d642c51d1d069f4,0xa21171a113d27ff1fe9c,0xbaa186ec92424e064c00,0xe1ee76a44914593eaa,0x2f2e508129e9ee9c781,0x44f2b0b4f6000082592a,0x7b49b62182a00b92ebc0,0x6c5cdf14c694eba943a2,0xedd9dad2a6f9ba224c00,0x611712763138515d51,0xf170c0f01ad16b482371,0xef09b13413303252f882,0x1679f700003e1079c2a2,0x610000b250b55592c800,0x50fc000019fdd90851,0xde19b422e70000225bae,0xc2d0814263c00d000000,0x71c5204cb22be27181,0xd3a0d990ec6cd48e0bee,0xc421e20242f543b24830,0x5d4645a507404bb07c00,0x5a1ad077616482,0x58b55965d24059f2d5bc,0x3e90ce122ee29b108494,0xfae2184106094fc25300,0x124a72ca1e25eda000,0x60ba595332e2f0e2f1,0x9ee41ec6a7f0ea911b41,0x9b94f7e4a10e480000b2,0xa3e093bce1fa5f2c0af1,0x4e4530228882f2000004,0x872e00060f4141190101,0x101a8004d011603000e,0x132d0305081b05560f01,0x7010603044e1e000022,0x1b0700233d520f470d,0x23b760d3906010b7500,0xc5705011c521f510604,0x51000f50270403050342,0x7b505061a100b145701,0x10b05280d007116030d,0x9000323000d13030301,0xc700a0f03220d153e01,0x2200100c0b2c53410009,0x1282600190801a40040,0x10041c5d10083613011f,0x50104000e0300060401,0x3a580e0a2a2619010217,0x10a0d0d08000c0a0204,0xb16140104070003020c,0x60006201a00130e0e01,0x80301140700131c0002,0x40040c11000e040d0903,0x1012003010005221c,0x1d0502010d0203000201,0x4b0200020112710c06,0x80a00010100030b0000,0x222b021d008f05040001,0x10001013f1d2a0106,0xc12010b010104011413,0x901001f0908120f0003,0x10109040c0000202202,0xa00050106000e011e29]) else (natLimbs [7414018,0x822a2760de0156511ca4,0x93417f38270000f1a0ba,0x7dd4bc000029120000ba,0x179204c1f4d0f126b2c0,0x8a16632fa907e000076,0x4d348fa2b5e22ace0111,0x99d5ce7a3d6054000032,0xc7bddf00000000712d95,0x6e8116214d4153000082,0x34522900004a7242a088,0x147865cde6e16a0000c6,0x4a9a062112f110100200,0xe918c08c669d00,0x881094d582fbf2aa31,0x75d15551fd1c810000fd,0xe1707b82a4a22c8e4b41,0x5262df18db000042d6e0,0xf40000885132026c4880,0x976169b0174dcc00000a,0x47da10683a285ee088d8,0x1a1904e1ae55cfd10742,0xd8e247f23bd1d6213774,0x92000000000000000000,0xee1e80a5308300,0x30d1f194aa,0xa6be2681af0000513980,0x1fa4fe038d29d000032,0xe1319c6a23ea4fc82,0x7c8192e26ece45d0be21,0x8b64b0b1b7d8400000b0,0x6b0b52d0720b2000000,0x42f10000b16e384f2c,0x9901a1a16d0000e28400,0xe115e0f55830b172a2,0x95e2bcc0aa68d6baace6,0xadb2360000c1890000a1,0xc7425f007ae146c2de00,0xa2434045a481111eb2,0x5d2da10142000000b6d2,0x8160bf00009296412820,0xe700000000ae11719072,0x2600000000b0b405d300,0x5497086400000000d6,0xabb8d5b94b150d0000a2,0x866d5d42bf61e1000062,0x1e0000b01dc2f9000088,0x318a97c240a403000096,0x58a593000002a2000000,0x24826255c02e000021,0xbe000000000000f03018,0x5000000000b24f000020,0xd538af149500003caa50,0x36000000000000000005,0x8b6e441a4840390000d4,0x9d4d4b0000a10c083c00,0x2936252a99b000000,0x42b400000000b1,0xf2d007a425713c000000,0xa17300008050000000,0x21a7f63972a5947e20,0x8e109454e6325e21b414,0x7f0421b0e5d8d9b499a1,0x4161eaa073000000007c,0xa1d88640870154c53c72,0xe82dcf5220082cf09e52,0x518127fa7871bb000000,0xb5c07e0c82afc2,0x7232926015492d1c1d90,0x2c9082645a818c745250,0x1bf03ea2d2b219104246,0x3ed5d421e5f4a8d23732,0xd332f542a9b0b3ea42d8,0x13f18a00000000c14f80,0x25a07970bb2a1fe49440,0x9f10aee2b20000816070,0x6400fa95010000ce0da8,0x4550abf100f096000000,0x52871a692e75c0dc00,0xa2e99004b1,0x4b4ea49f80000000024,0xc9aebbc1958ab90000e9,0x1a116c000035080000e9,0xffc2ce21a90000e1d8c4,0xfd383fe688b2e6e0b950,0x46600c142d5968053a50,0x169014154070f314da80,0x8571e4f1dbc188d04afc,0xab0000815c7dbc000012,0x3d8159000071b122b8ee,0xbe0000624d0000f10900,0x413300006c,0xe602ba0000808a0000d2,0x1000011760a0e02c600,0xe04100000000810381,0x6346b4c0f0c04db2d1b1,0xf632a762a100001269d4,0x27d123b1c800002af982,0x1f91404a65a49a000041,0xd501cd4d0601fbe078ad,0x43ba74ac7e4136103d00,0xe2c4000021b601,0xa518e3187600fc26042])) else (if j<3 then (natLimbs [0x7b000069,0x2484e700007834ca016a,0x68ac02d00530296048e2,0xad6275edd11086000000,0xc16261050000a070ba,0xaa849851858672e69255,0xd0410bf052c0fb71fcc4,0x2050a8706a0000141531,0xd4c031000024c8000091,0xfa50d7ec8a00000cb500,0xe1f8000024ff802800,0xe1dd407f9135363b00,0xa03f70c8313f00,0x225b04f91299c1650,0x13a2dabd7e908901ce00,0x9273c480f0a3c13ef2,0x5dc0f39077e15705175,0x26e0ef20cf52ec014bae,0x24101edabb5ede1a6a82,0x9fb1c0b055b212e00e72,0x6acc680e4cc33910111,0x7ba54b51ba8e0e62c210,0xb1c020b224f179b9e580,0xcd0d52f4d900d4000000,0x6a09c21b0000a5,0x2203a49786ca0a2b1ed,0xde49b5ecfb5cdbcb15d,0x10417e501f14c7020900,0xa8aef278901851c664,0xcd8ecd2075a092508df1,0x8d1ddc01a4d638419d8c,0x9336be8131919a426702,0x3074f25134e21791cc00,0xb0feb0a2720762e300,0xdbd14c51dfe5c4a42ae2,0x3c48d000016eb521d91,0x4a79d85a370925b94929,0xc5aa1eaa0ae521c1ad00,0x6bb2c07147f08f30e9d4,0xf951c1988785dbe17882,0xc109e4206fb28f00002c,0x971244bca9f20e617a02,0x8e72e1888508f4000049,0x15cc8d000081d9c1d0a8,0x1b411a3241e0fdb22811,0xdcb1ffa1d71024ba61fa,0x64441170ada05e258c72,0x7d9215c1b5012b920a44,0x1cb552103bf0805982b1,0xe8b488bc8ca2897e0224,0x5784df06a8509df2f49e,0x76dd9fa283610802b68e,0xd9819f5a98606501b900,0xd9d569b371f06de074,0xf8c265e0984a03054900,0xf8f31000c06286afb2,0x569033206700494e0ff2,0xcbb1b8b0a924166c9c00,0xb99c11cf40c75491f4,0x28ee03c0370000a2d751,0xc9bd0882144a2091c3c1,0x2410f900000000527ec1,0xf30000c8360000929969,0x69c00a212580ed012681,0x49bac240c6e673b642dd,0xe4c2d035c249d79e14c2,0x49000000006c180a43fa,0x6010a662b7000012f300,0x611459fed5980000e0,0xbcd9230239c99d8cad19,0x95280617416ac494a20,0xacc52baece32fc000000,0x40b7242b36a92a5000,0xe26fa49ec056583200,0x126d0000e1c2a83300,0x82cc00000000621aec,0x9400000000d0b878e4da,0xa90a000082be81f700,0xda5c58b99edb0000de,0xb9d1e700000000549f00,0xa0680095f012d2eec1,0xe350096023727950da00,0x9b251eb9231820fb5,0x920000a18f72ef10ee00,0xc122223a152900,0xb9c900003a04000031,0xda7578c5bfa419719700,0x90c200002026590652,0x35f52a7648220bc0c100,0x90c4b29a5168d0ff56,0x572297b0350000a28b62,0x2700f7d4a74119164e6a,0xbca19b0f646c580cac4,0xe2602d6043f022026400,0x6ea2084118992c10,0xe3a0d0e071910e91a300,0xeaab026ba2a8ecac70,0x5b510f0000f2666edc50,0x53f0d8328cfc4e9a0891,0xd241bd000000000000e8,0x96651f0000c26a000000,0x5950a5be000000,0x481f05d10000f04000]) else (natLimbs [0x20f200009cb092,0x2f40e6d2c3d2ea89c4e8,0x39b2f7f019164b54f3f1,0x5afc1ab0900000b1bf61,0x43d0ddc4b97c34190e00,0xce0b102bd62248781,0x5b310d5888512e9e07c1,0x6f949632e4c0b0b1e011,0xc4e150356d512c22dc65,0x1e14e3b010365981a6e4,0x8600004a29b29892db29,0x4452cfd23832bb000031,0x1141980000a2ae000000,0x4ed6440000000084,0xdce28591b00000b63722,0x2152100000b0e1497ad9,0x9e327b52330000a0cb41,0x480000d099edd541f939,0x19248e0000963ae2e02e,0x3d10a0dac0e1ed313205,0x6c8223f270fe12108b31,0x5800004e4a0000e1ec42,0x9ea1ac56c770210000d0,0xafdc9821809a757a0cf2,0xc000095cb0000000010,0xdf88d8709a0000312a70,0xf80000000000000000d5,0x6bc2b321840000f96600,0x21a80000d947bd4900,0xd2b989dfd8d7000000,0x2a18a1960a0550c500,0x742e2a0d1d40915156,0x84517c51700000b165f0,0x34420d2a1162131ebaf2,0x3c4076b157c1ca00000c,0xb498dc0000e0c30000ac,0xd300005da3412f0aa4c2,0x9000000000e63c02acf1,0x3a000000000000713079,0x99129c0000328a304400,0xd13b00008167205725])))
def g251D9 (j : Nat) : Nat := if 10 ≤ j then 0 else (if j<5 then (if j<2 then (if j<1 then (natLimbs [0xb6258140,0xef96258140bfb8158140,0xdfb7158140bf98654140,0xdfb7654140df97654140,0xf796554140fb96454140,0xdfb7254140f795254140,0xfb942541409ff855d930,0x9ff845d9309ff815d930,0xdfb805d9309fd87d9530,0xbdd83d9530bf980d9530,0x9fd87d9130bdd83d9130,0xbf980d9130bdf8458d30,0xfdb8058d309fd87d8530,0xbdd83d8530bf980d8530,0x9ff8758530efb6458130,0xef96458130fd96358130,0x9ff845d920ddf835d920,0x9ff815d9209ff865d120,0x9ff855d1209ff815d120,0x9fd87d9120bed82d9120,0xbf980d91209fd8759120,0xdbd74591209fd8755120,0x9fd87d8520bf980d8520,0x9ff8758520bfb8558120,0xdf97558120df97458120,0xefb6458120ef96458120,0xfe96258120bf98654120,0xdf97654120f796554120,0xdf97454120f795454120,0xfe96254120fe94254120,0x9fd85dd9109fd84dd910,0x9fd83dd9109fd82dd910,0x9fd879d910bf5819d910,0xbf9809d9109ff855d910,0x9ff845d9109ff835d910,0x9ff825d910dfb805d910,0xbfb805d9109fd86dd510,0x9fd83dd5109fd82dd510,0x9ff865d5109ff835d510,0x9ff825d5109fd87d9510,0xbf581d9510bf980d9510,0x9fd8759510d7d7559510,0xbf781595109fd86dd110,0x9fd83dd1109fd82dd110,0x9ff865d1109ff835d110,0x9ff825d1109fd87d9110,0xcfd76d9110bf581d9110,0xbf980d91109fd8759110,0xcfd7659110dbd7459110,0x9fd86dcd109fd85dcd10,0x9fd84dcd109ff865cd10,0x9ff855cd109ff845cd10,0xdfb805cd10bfb805cd10,0x9fd87d8d10bf581d8d10,0xbf980d8d109ff8758d10,0x9fd8758d10ddd7358d10,0x9fd8754d10bf78154d10,0x9fd8750d109fd86dc910,0x9fd85dc9109fd84dc910,0x9ff865c9109ff845c910,0x9fd87d8910bf581d8910,0xbf980d89109fd8758910,0xbf781549109fd8750910,0xdbf7450910df77558510,0xdf57558510ef76558510,0xef56558510bf78458510,0xdf77458510df57458510,0xef76458510ef56458510,0xbf78358510df77358510,0xdf57358510bf78258510,0xdf77258510df57258510,0xff38058510bf58650510,0xdf77650510df57650510,0xfb56450510bf7864c510,0xbf5864c510df7764c510,0xdf5764c510bf7844c510,0xbf5844c510fd5634c510,0xfd5534c510fd5434c510,0xff3804c510df77648510,0xdf57648510bf78448510,0xbf58448510bfb8558110,0xdfb7558110df97558110,0xbfb8458110dfb7458110,0xdf97458110efb6458110,0xef96458110dfb7358110,0xdf97358110efb6358110,0xef96358110dfb7258110,0xdf97258110efb6258110,0xef96258110ff16158110,0xff14158110ff13158110,0xff12158110bf98654110,0xdfb7654110df97654110,0xf796554110f795354110,0xdfb7254110df97254110,0xf795254110ff16154110,0xff13154110ff12154110,0xbfb8650110bf98650110,0xdfb7650110df97650110,0xfb96450110fb94350110,0xfb94250110ff16150110,0xff13150110ff12150110,0xeb96458140ed96358130,0x9df835d920ee96258120]) else (natLimbs [903418047,0xf825d910bfd83d9510bf,0xd82d9510bfd83d9110bf,0xd82d9110dfd65dcd10df,0xd64dcd10dff7658d10df,0xd7658d10bff8558d10df,0xf7558d10dfd7558d10bf,0xf8458d10dff7458d10df,0xd7458d10dff7654d10df,0xd7654d10dfd7650d10df,0xf65dc910dfd65dc910df,0xf64dc910dfd64dc910df,0xe8758910dfd8758910df,0xf7658910dfd7658910bf,0xf8558910dff7558910df,0xd7558910eff6558910ef,0xd6558910bff8458910df,0xf7458910dfd7458910ff,0x58158910dfe8754910df,0xd8754910bff8654910bf,0xd8654910dff7654910df,0xd7654910f7d6554910fe,0xd6254910bfd8650910df,0xf7650910dfd7650910fb,0xd6450910fed6250910ff,0x78358510ff56358510ff,0x55358510ff54358510ff,0x78258510ff56258510ff,0x55258510ff54258510ff,0x56350510ff56250510ff,0x98558110ff98458110ff,0x98358110ff96358110ff,0x95358110ff94358110ff,0x98258110ff96258110ff,0x95258110ff94258110ff,0x96354110ff96254110ff,0x98650110ff96350110ff,0x98250110ff962501109f,0xf845cf619ff805cf619f,0xd83dd1619fd82dd1619f,0xd80dd1619fd84dcd619f,0xd80dcd61aff865cd61bf,0x78158d619fd85dc1619f,0xd84dc1619fd83dc1619f,0xd82dc1619fd80dd9319f,0xd879d931cff769d931bf,0x5819d931df7815d9319f,0xf805d931cff765d931bf,0x7815d9319fe871d931cf,0xd761d931bf9801d931ef,0x77658531ef47658531fd,0x78358531fd56358531bf,0x780585319fd86dc1319f,0xd85dc1319fd84dc131dd,0xd63dc131df561dc1319f,0xf855cf609ff845cf609f,0xf815cf60aff8458f609f,0xf855c7609ff845c7609f,0xf835c7609ff825c7609f,0xf874c7609fd874c760dd,0xd734c760edd634c760df,0x5714c7609fd84dd5609f,0xd83dd5609fd82dd5609f,0xd81dd5609fd85dd1609f,0xd83dd1609fd82dd1609f,0xd81dd160afd83d9160af,0xd82d9160aff82591609f,0xd85dcd609fd84dcd609f,0xd81dcd60afd84d8d60af,0xf8458d60efb8058d60bf,0xb8058d609fd85dc9609f,0xd84dc9609fd81dc960bd,0xf835c960afd84d8960af,0xf84589609fd85dc5609f,0xd84dc560cfd64dc5609f,0xd83dc5609fd82dc560bf,0xb80585609ff874c560ed,0xd634c5609ff825d9509f,0xf815d9509fd87d8950cf,0xd76d8950b7d85d8950bf,0x980d8950cfd76589509f,0xd87d8550b7d85d8550bf,0x980d85509ff8758550b7,0xf85585509ff874c550bf,0xb804c550f796558150bf,0xb8458150efb6458150ef,0x96458150efb6358150ef,0x96358150bfb8258150ef,0xb6258150ef96258150bf,0xb81581509fd82dd9409f,0xd81dd9409fd879d940bf,0x9809d9409ff825d9409f,0xf815d9409fd86dc9409f,0xd85dc9409fd81dc9409f,0xd87d8940bbd84d8940bf,0x980d89409fd86dc5409f,0xd83dc5409fd82dc5409f,0xd87d8540bbd84d8540bf,0x980d85409ff87585409f,0xf874c540bfb8558140df,0xb7558140fb96458140df,0xb7358140efb6358140ef,0x96358140dfb7258140ef])) else (if j<3 then (natLimbs [0x8560efd6,0x558560bff8458560efd6,0x458560efd6358560bff8,0x258560efd6258560bff8,0x54c560bff844c560efd6,0x44c560dff825d950dfd8,0x25d950dff815d950dfd8,0x15d950bfd84d8950bfd8,0x1d8950dfd8758950dfd7,0x658950f7d8558950bff8,0x458950bff8158950ff98,0x58950dfd7650950bfd8,0x3d8550bfd82d8550dfd7,0x658550f7f8558550bff8,0x358550bff8258550bff8,0x64c550bfd864c550dfd7,0x64c550ff5614c550ff98,0x458150ff96458150ff98,0x358150ff96358150ff98,0x258150ff96258150ff94,0x258150ff98158150ff96,0x158150ff93158150bfd8,0x29d940bfd819d940dff8,0x25d940dfd825d940dff8,0x15d940dfd815d940bff8,0x25d940bff815d940dfe7,0x65c940dfd765c940dfd7,0x55c940bfd87d8940bfd8,0x5d8940dff75d8940bfd8,0x1d8940bff8758940dfe8,0x758940bfd8758940dfd8,0x758940dff7658940dfd7,0x658940bff8558940dff7,0x558940eff6558940efd6,0x558940fbd8458940fed7,0x258940bff8158940dfe8,0x754940dfd8754940dff7,0x654940dfd7654940dfd6,0x2dc540dfd765c540dfd7,0x25c540bfd87d8540bfd8,0x3d8540bfd82d8540dff7,0x2d8540bff8758540bfd8,0x758540dff7658540dfd7,0x658540bff8358540dff7,0x358540bff8258540dff7,0x258540ff57158540bfd8,0x64c540dfd764c540ff56,0x14c540ff98558140ff97,0x558140ff96558140ff98,0x358140ff97358140ff96,0x358140ff98258140ff97,0x258140ff96258140ff95,0x258140ff98158140ff97,0x158140ff96158140ff93,0x158140ffa7654140ff97,0x654140ff97354140ffb6,0x354140ff96354140ff97,0x254140ffb6254140ff96,0x254140bfd84d9530bfd8,0x1d9530dfd8759530dfd7,0x659530bff8459530bff8,0x159530bfd85d9130efd6,0x5d9130bfd81d9130dfd8,0x759130dfd7659130bff8,0x559130eff6559130efd6,0x559130fdd8359130bff8,0x159130fdd6558d30fdd6,0x458d30bfd85d8530efd6,0x5d8530bfd84d8530efd6,0x4d8530dfd7658530bff8,0x558530eff6558530efd6,0x558530bff8458530eff6,0x458530efd6458530fdd6,0x358530dfd7654530ff56,0x154530dfd7650530ff56,0x150530ff98558130ff96,0x558130ff98458130ff96,0x458130ff98158130ff96,0x158130ff95158130ff94,0x158130dfd845d920dfd8,0x15d920dfe865d120dfd8,0x65d120dfd855d120dfd8,0x15d120bfd85d9120dfd7,0x5d9120bfd81d9120dfd8,0x759120dfd7659120bff8,0x559120dfd7559120eff6,0x559120efd6559120fed8,0x259120bff8159120dfd7,0x655120bfd84d8520dfd7,0x4d8520efd64d8520dfd7,0x658520bff8458520dfd7,0x458520eff6458520efd6,0x458520bfd8650520dfd7,0x650520fbd6450520ff56,0x150520ff98558120ff96,0x558120ff98458120ff96,0x458120ff95458120ff98,0x158120ff96158120ff95,0x158120ff94158120ffb6,0x454120ff96454120ffb6,0x154120ff96154120bfd8,0x39d910bfd829d910dff8,0x35d910dff825d910bff8]) else (if j<4 then (natLimbs [741864503,0xbc378e3756371e36fa36,0xc2368a36523624360035,0xc8359a3562352a34fc34,0xc43482344a33fe33bc33,0x843338330032c8327c32,0x4e322031d4319c316431,0x2c30ea309e305c301a2f,0xd82fa02f682f3a2eee2e,0xac2e6a2e3c2e042dd62d,0xb22d7a2d422d0a2cdc2c,0xb82c8a2c482c102bd82b,0xa02b722b3a2b022aac2a,0x742a3229e629ae296c29,0x2a28f228ba2878284027,0xfe27c6278e2760271e26,0xe626ae2676264825fc25,0xce25a025722544251624,0xe824b0246e2440241223,0xe423c02388234622fa22,0xd6229e22702238220a21,0xe621ae2176213e210620,0xba206e204020121fee1f,0xb61f6a1f1e1ee61ea41e,0x581e201dd41d9c1d641d,0x401cfe1cd01ca21c741c,0x3c1c181bd61b941b5c1b,0x241aec1ac81a861a4e1a,0x2019e819ba1996196819,0x44191618de189c186418,0x2c17f417b2177a174c17,0x2816fa16d616a8167016,0x42160015c81590156215,0x2014fc14ce14a0147214,0x4e142a13e813b0138213,0x54132612f812ca129212,0x6e124a122611e411b611,0x88115a1136110810da10,0xac107e105a103610080f,0xda0fa20f6a0f3c0f0e0e,0xe00ea80e700e420e0a0d,0xc80d9a0d580d160ce80c,0xba0c820c540c260bee0b,0xca0b9c0b780b4a0b260b,0x20ad40aa60a780a400a,0x1c09ee09ca09a6097809,0x3608f408c6088e084c08,0x1407dc07ae0776074806,0xde069c066e064005e005,0xa8057a054c051e04e604,0xae0480045203fc03ce03,0xaa0368033a030c02de02,0xba0282025e0230020201,0xde019c016e0140011200,0xd0008400420000fff845,0xd560ffd845d560fff825,0xd560ffd825d560fff815,0xd560ffd815d560ffd855,0xd160ffd825d160ffd815,0xd160ffd8458950ffd645,0x8950ffd8158950ffd635,0x8550ffd6258550ffd825,0xd940ffd815d940ffd75d,0x8940ffd8758940ffd765,0x8940ffd8558940ffd755,0x8940ffd6558940ffd815,0x8940ffd8754940ffe765,0x4940ffd7654940ffd625,0xc540ffd72d8540ffd765,0x8540ffd6358540ffd725,0x8540ffd6258540ffd845,0x9530ffd8159530ffd855,0x9130ffd6559130ffd815,0x9130fff8558530ffd855,0x8530ffd6558530fff845,0x8530ffd8458530ffd645,0x8530ffd8559120ffd655,0x9120ffd8159120fff845,0x8520ffd8458520ffd645,0x8520ffd8558910ffd845,0x8910ffd8654910bfd80d,0xcd61bff805cd61bff805,0x8d61dfd83dc161dfd63d,0xc161dfd82dc161bfd83d,0xc161dfd73dc161bfd82d,0xc161bff835c161dff735,0xc161bff825c161dff725,0xc161ff78058531bff845,0xd560bff825d560bff815,0xd560bff855d160dfd755,0xd160bff825d160bff815,0xd160efd8259160dfd755,0xcd60dfd745cd60efd645,0xcd60efd7558d60efd745,0x8d60dfd755c960dfd745,0xc960efd645c960efd845,0x8960efd7458960efd645,0x8960bff855c560dfd755,0xc560bff845c560dfd745,0xc560efd645c560dfd735,0xc560efd635c560bff825,0xc560dfd725c560efd625,0xc560ffb805c560bff855]) else (natLimbs [0x80b03c3d,0x10100801c2561002c0f0,0x38882c1003a0f120f038,0x3d0e102500b0f40e03c6,0x83a0b03c3d100b03c0e0,0xf4402c0f0383d120f0ec,0x400c1604a0e83c3b160f,0xec400c4083a0f0ec483,0x84003c3b100f038400c1,0x483b2280e03c61020e,0x3c3b101203c0e0ec404,0x80f0383b101804a00059,0xf83860191be1784e043,0x9038706e86e1784e0607,0x181705b85e138103869f,0x6a9f289efa9ecc9e9e9e,0x529e109dd89d969d689d,0x309cee9c989c569c1e9b,0xf09bb89b769b2a9ae89a,0xa69a5a9a2299e099b299,0x7a9942990a98d2989098,0x4e982097de97a6976497,0x2c96fe96c69698966a96,0x3295f095c29580955295,0x1a94e294b49472943a94,0x293d493a69378933693,0x1292e492c09288925a92,0x2c91fe91d091a2917491,0x4690fa90ae906c902a8f,0xac8f608f1e8ec88e7c8e,0x308df88dac8d6a8d0a8c,0x968c408bfe8b9e8b3e8a,0xfc8aa68a5a89fa89a489,0x58891688d48874883287,0xdc879a874e870c86c086,0x748650860485cc859485,0x66851a84c48478841883,0xea839e834882f2829c82,0x6e824081f481a8815c81,0x2e80e280aa807c804480,0x27fca7f887f507ef07e,0xa47e6c7e167dca7d7e7d,0x3c7cdc7c867c447c027b,0xb67b747b1e7adc7a867a,0x447a0279ac793878f678,0xb478867858782a77e877,0xa67750770476ae763a76,0xc75d475b07582753674,0xea74bc747a742e73f673,0xaa737c734472f872b672,0x88725a722c71f471bc71,0x70712470f670be709070,0x4e70166fde6fa66f6e6f,0x186ec26e766e3e6e106d,0xb06d646d0e6cb86c806c,0x206bde6ba66b6e6b226a,0xcc6a946a5269fc69ba69,0x786936691268ee689868,0x56682867fa67d667b267,0x8e672e66ec66be669a66,0x6c662065f265b0656e65,0x4a6526650264de649c64,0x6e644a640863da63b663,0x74633262f062b8628062,0x48621061ce6196615461,0x1260d060a2607460325f,0xfa5fb85f765f2a5ed45e,0xb05e6e5e365de05d8a5d,0x665d1a5cf65cc85c7c5c,0x585c205bfc5bba5b965b,0x4a5b1c5ac65a8e5a4c5a,0x1459d259a4596c592a58,0xe858925850582c57d657,0x8a575c572e570056d256,0xa456625634560655d855,0xaa5568553a54f854c054,0x7e5446541853ea53c653,0x985360532852f052b852,0x8a5252521a51e251aa51,0x7c514e512050f250b050,0x78505450264fee4fb64f,0x7e4f504f184ee04eb24e,0x7a4e424e0a4dd24d9a4d,0x4e4d204cf24cc44c8c4c,0x4a4c1c4be44ba24b604b,0x324afa4ac24a944a664a,0x2e49f649be499a497649,0x2a48de489c485a482247,0xea47a84766472446ce46,0x82464a461245da45a245,0x744550452244f444bc44,0x844456443243fa43c243,0x8a4352432442d842a042,0x68423a420241c0419241,0x5a412240f440b2408440,0x5640283ff03fb83f763f,0x483f243f003ec83e903e,0x583e203df23dba3d823d,0x543d303d0c3cd43ca63c,0x6e3c363c083bd03ba23b,0x743b3c3b0e3ae03aa83a,0x703a383a0039c8399039,0x58392a38f238c4387838])))) else (if j<7 then (if j<6 then (natLimbs [0xc181b43a,0x8f0e4406d0ea3c391022,0xa3c1643840f90e0f0361,0x2263c1683850ec98610,0x1663e0e1806e1422e138,0x1038391c1a63c430c03e,0x1784e044315810801f83,0x8406986a3e0e0a8501a0,0xe23c2a108f0860e0c1aa,0x1003a3c431421a128f05,0xd0e1421a128f0590e141,0xa0a843a3d0e141202821,0xa89823d0e1c350d02f0,0xa80623d0e1c03a068f10,0xc4a068f0590e103e4383,0xc0c3d6158f05a0e14060,0x840b0be1663c0e1c1208,0x42a8590a63c0e1c21611,0x8f05a0e143b261840598,0xf838608785e138105c16,0x3870f41602e8f838505,0xb8108043a3e0b03870f4,0x9902c8f83850482a82c0,0xe23c502c8f83830f7814,0x5e8f82c0e1a0b4280e23,0xc4c390f0842e130e43c2,0x10a4406f0f4382109c50,0xf50e0ec306f0121820c3,0x81f181cc38860801007c,0x60410e0801607c506f00,0x43f0e0f4506f0043f0e0,0xec5c3c2243830f410114,0x3bc3d0e18160810e08c1,0xf14204381f08c406f008,0x3f0e0f4583c220810e12,0xf4383d0f0e83c210b84,0x8a0f438301a0f4382e1,0x1b0581ac3a0f1422070,0x86c381a03c6088164382,0x183c506f00c382183c50,0x8806c380f0f450700006,0xb0e03c99181bc020fc38,0x3b160f0881f438483d0e,0xec3c3a0f08429110e08,0xa0f0c0683d0e0a4406c1,0x606b0e83c5c381f05a0f,0x102207086c381a03c608,0x8164382183c506f00c38,0x2183c5c030e83c3b1022,0x1b0003f0e0ec6c3c228,0x3830190f8382e100643e,0xe0a4408a0e0f427110f,0xf4270d0f8383b0c1007,0x8200381f070604021080,0x1f07852182007e0e1020,0x2181f83840f4160383b1,0x210801f83840842007e,0xe103d0181b0383b160f,0x838210c0f0860e0e0f83,0x8210c3d0ec450430f838,0x60190f8382e100643e0e,0xa440f60e0ec26110f0e,0xc260c860801f838407c8,0x60820e103d0580e0ec40,0x842007e0e100f0860e0e,0xf838210c8a4400f8384,0x400fc383d102201b0e0,0x3c2114222180fc382017,0xc380f0f440700fc383,0xb101003f0e0ec408806c,0x380f08450888603f0e07,0xc5c000fc383b101a8420,0xf4383714230801f83c22,0x43860801f43821103e84,0x20f0f03d438605e0f0f4,0x100ed0e182007d0e0844,0x4382008c1f101c0030e0,0x3c211700c382183c4c03,0xe0860f1010c030e03c3,0xb143d0ec270c210801f8,0x3840f43b09c30842007e,0xe100f8383b0c0f0860e,0xc1c0f40e0ec40400e03,0xc3710100380f0dc40782,0x381f07050f43b09830,0x842007e0e100f8383b0c,0xf838210e0e0590f0f44,0x858106160e43c3d18220,0x1a168382143c68381643,0xc3b12160420e43c3b142,0x201a168382143c608a0e,0x582143c5040168390f0,0xec501b0f03837103d018,0x370383b143d0580e0ec4,0x5810e17010721008439,0xc3c0e283d0ee16c3c100,0x3860183d0383b103b058,0xe0f4404385c04978401,0x60870f03890de0e0f416,0xec585a0e0850f10160f,0x40e0ec40583d0383b101,0x602e0e83c3d141082e0e,0x83c3d160b83a0f0f4483]) else (natLimbs [0xfa383c1,0x8ec3c370c00a382007c,0x1e143a0002007c39141b,0xa010fa383e141ba010fa,0x383c1701c3c2223840f8,0x11c043c11b0f238708b0,0xf4382109c5218200741f,0x705c3c1d0781c102007,0x48607c1c142100020074,0x1f0706c050ec3c371000,0xc3c1d0781c17030750f0,0x7021170f0a02209c4c07,0x30770f2181c1b0f0a02,0x209c4c382007c1e130e0,0x801f07844382007c2308,0x450f4060e03b0dc50f81,0xa0f20f438371b0183b0f,0xdc48390f0dc38390f0d,0xc301b0103b0f0dc50801,0xf43e0e0dc56143d63c24,0x83856103b63c24838508,0x20607e0e103b6118f092,0xe17000830e08c8f141f,0xc382323c40f90e0f030f,0x10e0f830881ea3c21838,0x54182007e0e10010f41b,0x383b143d0181c0383b1,0x4204181f838411c3705b,0xe23c506d0ea3c39101a,0xa168f10c406f0e068162,0x3c50dc16c388f101b43a,0x8f0e4406a8400e8f10c5,0x6c1a05b0e23c5a10160,0x728f4385a101705a8f43,0x858583ba3c1843856141,0xa0598f838511c1a0598f,0x83850582007e0e103b63,0xc160620e15848398f0e4,0x401b85e1024e040e0dc7,0x5b8509384e040e0dc76,0x141a0598f838511c1a05,0x98f83850582007e0e138,0x5e1381a0837143b63c16,0x620e158463c430c3708,0x30e0588f14160dc1fc38,0x8f1437c008fc383b141b,0x43a8f0e44a068f10c30d,0xd0e0f8160f050702d838,0x321016a068f03837141a,0xa1a0bc3d0e141bc38214,0x3c40583d0670f83850bc,0x160f70f0660e183d43d0,0xb0660e142108381c3c16,0x390b1c1925c1642f0f8,0x3860643705b0e83c5088,0x1ce0f0e0640f42c70dd0,0xe42c1683c506f00c3823,0x83c5e0c1c28c20c390b0,0x3c70181e83e0e110b03a,0xf0c840f4378381902d0,0xf05870de0b8381643c50,0xde0e82c1643c52601683,0xa0b43c508781c3e0b058,0xe1b810581c0e70f82c0,0xe1c20e070f82c1603860,0x8781c3c1603a0b1b8125,0xc16c3e0b03860de0b838,0x1643c506a86c3d0e0a85,0xc390f0842910472183b0,0xdf0fc38121c3b0df0f43,0x81604860481ac1047c3d,0xe181bc382143c406847,0x4b0f83850190f838341,0x218390f0c470ec16c3e,0xe15120ed0f0620e1512,0xef0f03816141bc38218,0x3c408a0f43830190e83c,0x2a10470603705b0e83c6,0x44837c380f0605448374,0x381683c506f00c382383,0xc50181e83e0e12120de0,0xe0590f1422858128390f,0x1600060120dc3b8390f0,0x58808704c3c0e0dc5c12,0x120ef0f0580e18160704,0xc1039c3c0e1c2185b0f,0x480e17048483bc3c160,0x38605a1225d0ac3c0e1a,0x120de0e0590f142285a0,0xe0850f14168480b2660e,0x83c66181282e0e83c506,0x1604a0b83a0f1a12264,0xb8380f14124620e82c0,0xf160b0480e83c4428948,0x480b03c0e181282c0e03,0xd0a141a6160e63c39141,0xa6120e63c3915810801f,0x83840581be1784e040e0,0xe4706d0ea3c39101b43a,0x8f0e4408a8f0590e101b,0x43a8f0e442181ba3d0e1,0x22a3c1643840ed84839,0x8f0e45e1784e04240381])) else (if j<8 then (natLimbs [0xe102223f,0xe0c23218202648fc386,0x7c2323f0e108fc38220,0xc232181f2630e23c6a16,0x84a042243839181b4593,0x90690ea3c608c1a21b0e,0x23c54581b0e50ea3c508,0xc1a21b0e23c56118102e,0xe0dc505984604222660,0xe198560412838371416e,0x17810889883866058561,0x1083837181661584604,0x2283860861663e0e1021,0x8598f83846120ee17810,0xa8431a0ee17840984314,0x21e1781839860a8682b8,0x5e04438382a18350d02f,0x61a0e23c2a1c210ac290,0x99868388f0a882648fc3,0x834510b0bc8f43a86182,0x30688623f0e144710c2a,0x7f85e0498438807e854,0x1503a050126043209823,0xf0e0d1442e860bc18438,0x8f1c9823f0e0c992630e,0x23c40ef85e0417028984,0x3872608fc38345d1610d,0xea3c52608fc3834490a,0xa90e23e86189823f0e0,0xd0541103a1684a04431c,0x1f08c8fc3844490a0aa8,0x6068234388f202307c86,0x23f0e14232181f2630e2,0x3c62601a0f08fc385069,0x174584343a8f18212630,0xe23c408c1a21b0e23c50,0xf784e040b05a0e182161,0x18105899838611c12615,0x810ed8405a0e2021e178,0x10589883868598f83831,0x1423041856118105a0e2,0x2108d856118105a0e1c,0x2185a0e63c40861663e0,0xe120b6188f838461a0b2,0x3e0e120b6188f8384605,0x860820b23e0e18860801,0xf43842182007d0e10210,0x801f4384084204381f10,0x1cc061007c2043860842,0x7d0e101a0408643a0f,0x7060409743a0f084506,0x8102190e83c1c181025d,0xe83c21142243e0e0f44,0x8410f8383b103d8383b0,0xc1b0f60e0ec40403943e,0xe0f456151043e0e0f45,0x901b43e0e08450420e4,0x3c390ec54410f8383b10,0x2406d0f8382114154420,0xe83c3714150820e83c37,0x141383e0e07c37160e43,0xd8684048410f8383d120,0xe43d8684048410f8383b,0x1021e178425d1083860e,0x260ee0e0f450f60e0ec,0x34403d8383b101025d0f,0x8383d15854410f8383d1,0x42e05e0e43c211497839,0xf08446149743e0e0f45,0x409743e0e0ec54410f8,0x383b102905d0f8382114,0x170443b8383d143d83e0,0xe44094142e09a0f8383d,0x14102520f8383d144925,0xc940420f8383d1d1083e,0xe0f440520f8383d1094,0x3e0e0f4425c9483c0e0,0xf4525c8a0420f8383b1a,0xf839100ec4c068a83e0,0xe0ec5419102280f8383b,0x1b0125c8a83c0e0ec608,0x10e07c2310100f50e0ec,0x37149503d0e08037140f,0x4381f0dc40810e07c231,0x125c3d4383b1410250,0xf4383d14106280f4383,0xb142143a0f0c2143a0f0,0xc0be0f820dc1643c3d1c,0x12e0f820dc1643c3b1e1,0xe1701038370e4604301,0xf40e0dc3b18218400e4,0x3c3714218400e43c3716,0x106138503b0110c605b0,0x125c3d0383b181081816,0x390f0f460581081b016,0x290f0383b21240701082,0xe0f0383d1c1082e0f038,0x3d1416e0a0f0ec40141c,0x83c0e0ec4015860a40e8,0x3c2a141203a0f0ec40e9,0xf0e430730f0908e1022,0x741c83c406d8283d8e0,0xec506d8083d8e0ec5a0d]) else (if j<9 then (natLimbs [0xf8370ba,0x1682f83e083d43c943e0,0xe2630b10236070b2190f,0x838201c490bc2183b84e,0x50b10c825c1642f84e0,0x43d0660e2049e1019053,0x8142c9783888390f25f0,0xb120e43c97c2c40f416e,0x100ee050b10c74651642,0xc8683e0ea28709183c2c,0x8643a0f070743a0f25f0,0xb11034083e42c3783c3d,0x1f83c000f28c20170b43,0xa0f0dc4a070b83d0e0f8,0x50dc3283e0e0f4271820,0xc2e0e83c37150b0f41e8,0x3a0f0dc6c2c0f838200d,0xc511c1804a0be0f820dc,0x1643c9e0b830de0b0589,0x843c7e043703a0b0e452,0x1b840f7810e40e82c372,0x3d0580ee138182c431f,0x84e043d0580e82c971c1,0x68590f03a0b628608c10,0xe0f820de0b0590f0f49a,0xd810dc1643e0b0f83d2,0x200ca0b0390f0dc6e17,0x810ee1225d0e1b83e083,0x743e1207c3c1c3b05b85,0xe050e11c6860470ef85e,0x4430a90e2037e0f820e,0xd0f11c60de160f029e0f,0x8243c3b201f05b85e050,0xe11c6a1b00e090f07c40,0x1821a1585a0581839860,0xa8811c3b46285c128161,0x58145a0e0a8ba198643e,0xe0d02a1816e17810ee0,0xe11c60490f83899110f8,0x3a86448443c1f8383c10,0x1fe17814489783860878,0x5e049744a0e18478281f,0xe178110e0e0a88c10218,0x3b85e042a10c7a1505a0,0x5010ec9744a0e204705a,0x85a0505c11014483b25e,0xe2c128390f25c405e86,0x43e0e44858390f25c326,0x49743e0e1112e1781060,0xa25e0e1c3b02b85e049,0x70382a1c128390f25c41,0x1d062511283e0e18350d,0x1060aa0e83c2f1c14219,0x1283e0e15184591211c1,0x483e0e1c1783d0e08444,0x598283c3b10058428661,0xa0f4382a0a4706383e08,0x3783c47190e0720f0e44,0x490e83c97110e83e864,0x48407f8283c3c10050f3,0x8283c3b100540d020dc3,0xc4483b83c7449034083c,0xde0f0ec783d0e0dc401,0x230690e08a0f141283d,0xe0f0408c1aa190e83d1,0x21810e080f0ec40141f8,0x3e0e0dc40143b83e0e0d,0xc40141f03e0e0dc40161,0x202c99e0f820dc1643c8,0xdc1202f83e0a1643c34,0x201660d82848372650f1,0xe12c100e0dc391785038,0x37100484886e17810ec0,0xec10390dc90ee1261581,0x3b0410c70ec12e17814,0x2a160382a2212e178105,0x83b0390a25c804a12858,0xe43c5848100f383e083,0x70590f0ec985810e090f,0xec401a120dd0f0f03b1,0x41f43c0e0dc4015820de,0xbe0c1261a0f1c470638,0x3e081682c1283c861a0b,0x3a0f0b058481282c0e6,0x1a0f1a124901c6181282,0xc0e83c80498682c0e83c,0x2a1a1204a0b0398683c6,0x8498604a0b03a0f188f0,0x8b0e0c2223f0e0c390c4,0x20e1381264224388a128,0x10890e26439181b2648f,0xc38406c9923f0e102223,0xf0e0c2223f0e0c2223f0,0xe0c390b3810ef8540498,0x438222685a0422438980,0xe4606c8f2630e102223f,0xe0c992608fc3840e413,0xe178108898438706c982,0x3f0e118460422838990e,0x466158108a0e26039182,0x223f0e0c2223f0e0c8f0,0x8b0e0c8fc38220e85a12,0x810890e0e460802323f0]) else (natLimbs [0x866166120b104785,0x9811103423468661660a,0xb121960c2f10c485a0b,0x6043d1045086166103e0,0xb88c1c47859811103423,0x4611e1860c2a10c51142,0x18583c0a489189825c8a,0xc2c4a0a0b42c9726050f,0x891c2d811183d182408e,0xb42d83a043d0dc88168,0x105d0b0f83d184786183,0x10c2a141f8583c0a4444,0x90da190b0d0511e0a60f,0xa843184706097c101,0x681d121c492670425112,0x25c60d10da090b25d121,0xa1244a82c1300264971c,0x3c118910ec9714350d20,0xb8282f0a861248625112,0x10474611625112161060,0xa090a43b151242a8641c,0x2a141644b000f03b1483,0x8c24a043b0dc642a814,0x1c3c07d12191205c3c0e,0xc4261810889923708182,0x2648cc20be149960422,0x2608dc20626585263080,0x88508898227081086205,0x8508c2014992301a2f84,0xa0708088991086205840,0x8c1f142308898c208906,0x86a0498c202210442658,0x12608dc1c6a1099c1c98,0x103c07c9822707148620,0x58408c1f14982243c068,0x408c1f21a81c1c981894,0xc04974403d148ac04974,0x403b1497251100f44458,0x3e2383c10210801f2384,0xc1704c042423837183e2,0x383c0c370f88e0f040f8,0x8e0f030881a0f88e0f05,0x84202381f11170f88e0,0xf040841f0808e1021080,0x8e07c40841f238201021,0x808e07c40810e07c231,0x1c8660be0f828588f1c,0x2186784e060b8590e1c1,0xce0f828582123c607018,0xe0f8223c471847466188,0x490ba0d83a09820dc162,0x3cc0841804b85e050e11,0xc707383e0a160848f1a1,0x605c8ae17810ec184388,0x4650b61181838370e474,0x611261581838370e4746,0x184838370e450e419611,0x816160e0dc7061856058,0x483837183d46684a0e81,0x6118142c4324470ed184,0x4a85a0e8161581610432,0xc3b46017a16818398410,0xc806017e178122843184,0x785c18615814498405a0,0xe268561681604160ec17,0x620e2423e0f820f48f1,0x146a0e8260d820dd0b23,0xc3d202304383e083b23c,0x451d12a0e8260d820dc1,0x623c3b243c04383e0837,0x23c160ec884281a16844,0x38370e470e685a128143,0x837182304385e110e114,0x6116106158460e85a128,0x110c911685a1010a0443,0x183704383e083d0583b1,0x148c0f0223c238583d1b,0x3c08370f48f0583e1f0,0x3c082323e160ec6c0f02,0xdc3b23c160f0708c39a,0x1684a050e0dc70f10e0f,0x8308e85a101705a81438,0x70783d8388f0dc50788f,0x8383b0dc523e0e0ec371,0x3d86616e138182d0e1e,0x190f4430bf84e060b438,0x80de1682f83e083d43c7])))))
def g251H9 (j : Nat) : Nat := if 5 ≤ j then 0 else (if j<2 then (if j<1 then (natLimbs [556269569,0x3120000914968e54000,0x141b2d18c800000001e1,0xc0f47880000453561630,0x500c000003391b0d9,0x9871bb52500e7515310a,0x5800000000d106010359,0x2d72ac60000792058842,0xe2bfe02fd4d4a441f6aa,0xc000058acc37b140e501,0xb6acbd2f08a20ab10400,0x855c8ae000000000000,0x1443308cbf0b7e011400,0x21b80000609b6025a9,0xa7375d1d075b046d8453,0xe133e863f556280b6d22,0xe311ec590483b9e20996,0x8914529643229ed707b6,0x43d4e449a9c1690ed856,0x1415e50c5408a6c2db2b,0x8eb95798490413742c74,0xca0e82ba886e00005804,0x40c9483980000f24d000,0x38933c0eb51199cc858,0x8d0149f1c0bee5c46b1,0x83a404ee885a10502a27,0xc8478310c6874f8a7f04,0xcc98d84d70a714832168,0xcd55821c010669617015,0xac91c2415507bfebe9c7,0xf219c1096b6096b09518,0x8dd8164dccb807edc46b,0x3ca9860d588ce6450381,0x608ae8823a1ff30d460,0xcde023e205720c2d8dff,0x502b69f7a07619130000,0x700351a30032fc5e323,0x213d3ee835e867008d15,0xa000000c0e60344bc9f,0x5a48d307d409c0000186,0xd78300e8dcf031288c68,0x7a583300000083640000,0x9991938928c0000000,0x61bdcd840001c0a170,0x4b98fef42e179bf030d0,0x2c0049c050c0110000b,0x180710105501c2801411,0x700d0e829030130fc01,0x1614c2f020020f027,0x82f0d8180301b01816,0x3015024190a11816c05,0x2b01403c0006c000040f,0x1fc00020111361a01801,0x270b80085c014b80c470,0xbc260442209c2e00005,0x30040400400c030682a,0x2102837400038010b461,0x118010b0041142c01c07,0x18011c0bf0d82602405,0x600e2100204c31008a7,0x19407008000a45a0ec00,0xc42d350180bc1e0192c,0xfc16050250100207000,0x400205c00088d401818,0x301407001074362b800,0x1a4270900000c0200002,0x32000008071244805413,0x1c030d83d014020f81c,0x640a034020a0090283d,0x8150100011c0b02003,0x5c2b1e0050e0470181a,0x4813040012b80b00846,0x3098000a00000404,0x1ac7b010020007b0c41c,0x1800070060602a20c00,0x82e0b00c07ca402000,0xa40a0180000c410040d,0x94010580a1500201c12,0x1340501408000010b05a,0xa405004090140500002,0x14000040a0103d02c21,0x431340e0002805403,0x250280101c080007d,0x34010fc190100100c04,0x800000c21178001500b,0x1401014000190002f,0x1000084320880205c01,0x100100c7f02c090040c,0x3c060502b03c0001408,0x1405000040100603000,0x181500c040184d0000f,0x9c0007849034190080f,0x18000040307c0200081,0x9c300408205c1e06402,0x424000280000100c23,0x2c260380a03c0100000,0x740002c0006c0000805,0x7c000ec720207100012,0x200c014030480401401,0xc0004c2f0580501007,0xc010281403c091141d,0x4070000100c1002002,0x2e0100011c0000800]) else (natLimbs [0x6bee2f7b,0xae00003c32083c368a6,0x48e80e2f7016e8019b81,0xab44d81b5e88c9000015,0x785048cd0450000164ed,0x4a700005850f495f212,0xe0000702b0c5da824df1,0x8c0c59c4846e3e811d7a,0x69a308aa8161b1a99ece,0xc0001501fc01378c3643,0x4fb35d000069109c19e0,0x7188d634a605dc063,0x20a86517e52a9009,0xe40d59052ac43c2c89ee,0x97400018333e241b8ec5,0x586a994d9413f8bca055,0xc0000ca5176205e69d9b,0x80a16280003809c00006,0x89decd5aa2fb44380000,0x7a2f047b5a4791138488,0xc45f9f805316cb810a0,0x50b42b5612b0000106d0,0xfb2a105300af51573846,0x4693bb81c40000cbd8f0,0x37c4f8548e098d981a89,0x88edc187212611b4d88d,0xfc22c9b6cdca61129746,0x5f218d00b89c5e840a90,0x2059234686f762b982f9,0xb046e118de44cf021c03,0x80261185d7416bb06512,0x4f8120c428d19af089b,0x474683dd353620ae6748,0x3b93b01b638576e52ba9,0x70123358d0580fa62356,0x4651c576e4f144a09093,0xae7ba06366002ddaee4c,0xf3c4ed03a551a1306600,0x4aeb2aec82ae03c30650,0xf3e2e8ab0c660e29604b,0x4e0cf327800724248650,0xe4206a7d4b941c2bc62c,0x63ba01bda1bb09a5107f,0x645ad3179b03f20b9fc4,0xa48246b179b44fcc5ba6,0x4a972394b0f3c424c3cc,0xe07e49246758c82ea125,0x840b80e04f39e48de988,0x51a4334d2d891c30c846,0x29a40a378963923de3e,0x4016490f85091384346a,0xd141e9c60e8013163b87,0x174300fd54baaa7b5060,0x70f6347e183bbb97cae7,0x10177443ffc1e3f82084,0x324416c98a6f88f684c3,0x4a6ec0d2c8090c1dc1b4,0x208a9ae31983e7a26530,0x2ec046e4964e362b567c,0x8dbd43af84b3500d5043,0x782b1d389d8d5810ce83,0x96f033d98a08010c8d54,0xb6efd33de44b0949e076,0x311129215c57508e5b95,0x690d23c4b0e018a20d51,0x16dc01198af39afbc187,0x85bd4053a17d690fc737,0xd6118413911120006dc3,0x4be08cb005cc7f90389c,0x9bb092422b0a0555121,0xea12f43f9ca88f0ab60d,0x7c01d3bb265054b867f4,0x85c604742012a98703a5,0x60ddc1784927503cba00,0x6b1c8b8e6c0000aaab41,0x41e8c54000181f800005,0x4080000000000004865,0xf663661ce0000190f545,0x1481c969533040c725a4,0x909f16f80df494631ad3,0x4a80400698,0x4accbd15607291904b59,0x273703e848b2c69da2fb,0xf1ae621700002ec79424,0x2039a6217c0b51767830,0x50f9cc40e580001687e7,0x8f67cd6b02168436f0bb,0x44034c73e82800c3fe85,0x421c261b9f17b68129c,0x931b9d3a015ee9eb6260,0x60bbe8026622,0x130a910ce80001a3fa00,0x2e2e0611317ca87dd,0x51243c062c1a152b0c1,0x2c76e440100001001726,0x8980f5000058cefc6eda,0x230a09f89208f0b0c2ce,0x107055107000,0x107e8022902f800006c,0x505002ca111d120e8d35,0x85c60000342a682e0000,0x81cacca92cc4ab633e2,0xdca157f2340c8fc63e6e])) else (if j<3 then (natLimbs [0x5f000010,0x71f623a901a948f997ac,0xf8ccd1da30caed52f424,0x7000079224c38921ac18,0x9f32e0e86dd60b0b8017,0x813748560000e8128c0c,0x98302000000006069804,0xa08a9eb083bc7fc0000a,0x3d5ce28b803ad20f88c7,0x68631058412c3d0a,0x8623b9a70903094d9aa4,0xc714926c1b681bd7097f,0x801e03a1d955dc54442d,0x3c2e220303e6c58588b1,0x73115c2654382a9a487f,0x14bcd0181cc40a21143,0x49287c1b98162a43a209,0x3d4558d35c494878a210,0x1c9a1996207004e9863d,0x2380c04a2073dc34408e,0xb4d3e730d942f28ad2b1,0x6d48a7af64f843080e80,0x26df517a20bb502c20de,0x3e66308c5a1eb88169c8,0xe8229880ca40e0fe5ed2,0x37e80fb7892005c87864,0x91f5d06ea85fe4906311,0xc609ac7024194bf21520,0xb1bc297846f506874d50,0xa0f209cbe0c53c43,0x43cfa8aa80dd486cb41,0x7f000040ac4000183c60,0x2278bd427ea847718ad,0xaf168d3c7c24ab8ad4e6,0xe2067d801e5966991b21,0x555c032e1ede11d5c039,0x31775a318080100cd115,0xe20864823f6819e08361,0x8e40b6c91b180b3c1098,0x43c421282226901a,0xd4086e19dd000a868124,0xea0fda9b18000186a8a,0x19341c87102725f1c0af,0xa0954a49081f33b5c311,0x2081bac27a228ca4e73c,0xb1311e980d26131be325,0x830da1a1f174c907275f,0x620c4f870602a8020203,0xe7c2094c058f07062782,0x8240a6e809153d039f9,0xf08a84006003949597b0,0x5588748410f9e028fc83,0x396332cf2516911b2591,0xb17e7d8c52307492a848,0x8d04ea508400000000c1,0x6c6111383a9e10a0181e,0x12539874aa85524564d6,0x3b1a181f1d1c3c234c95,0x2561d14984483a2c210a,0x812ce050bbbf43c8089,0xb898c068e440e000060c,0x8be2f1c6e4ea7ad14e80,0xd770dafd000050d54,0x56528211,0x799c3f17f2926f06c600,0x340c402578480f,0x967800035328817b11df,0x61059509f6398a06714a,0x38054008ff78d7500a94,0x7c223c56205603f900a1,0xa00970cb42b2801a7607,0xa2cab3528d495a3b519c,0x6a40a67069cac3fdcaa3,0x8222c150994ee531f859,0x400000000381680b9400,0x7b8360912908a0148e,0x4410514f0f05983220c2,0x452f589a2278320e020a,0xd88e17c198020be191e4,0xc7c97a54028010dcccc3,0x46f7a239618344aa3c54,0x5a373618ea8f8d60c6a4,0x5920a8b8e73f4f6c131d,0x210361d80000121d7230,0x307cbd701b0abd0b36e9,0x9a1502c9d970993cd40f,0x67ca155017080b9994c0,0xe40c247c7a97c6665fc2,0x149ec6ce71c3d2e11734,0x478000004c5f0f930fd8,0x12018e01dc9b328ef,0xe41df01da825bce35888,0x6207cdc75e82f884ff5,0x426642d60a1c7229e040,0x3e1d8100bc21,0x398e300001f840f02cb2,0xbb244dc0000147ee8f65,0x858720f6000048179126,0xc907130e29c12a0729e2,0x53b12670b30467aa2a31,0xf080d91d335d14750ee,0x58fc474d3828eb127000,0x222f0849fa0bbd8239f]) else (if j<4 then (natLimbs [0x98447f10,0x5fe84800000000059898,0x1a326b0cad8eb,0x80001408b5e24d485800,0x1e36b51031e03b80eb5,0x16400000006c46bc211c,0xf9eceaf5782ae000030d,0x72024ac6625915388290,0x4250465f846b2026edb5,0x82d5c31a0000080f166c,0xf1136a1feba1d7466581,0x5900006867361869297f,0x11405214831627311de,0x6a39ac82ef11db169102,0x7e52434271f1b8883e0d,0x200000000001a3010590,0xe03b000000003f07a2a9,0x811f9f8bef048a000000,0x71acb3884ee000000007,0x73680cf230718a184a2,0xe06040000306c50ed403,0x6922b7003c88e7a82601,0x33b9c6e47098842cd9b0,0xd0f328d99413cdb2f917,0x62c33b019a64b9ce22e8,0xbb8626e3f734c1d0a71,0x87840000d14840c0222d,0x850ef500580000896c00,0x1c83ec21e0,0x4ae2503abf02bd12e,0xc06b4970c00005d8bf8e,0xd80000e1b07008047084,0x4a61127017ca3a5c4f2,0x26f00005857f8625bb1,0xd1063005f4c7519c4240,0x1a609ef07da000000003,0x5fbf1ab0b7fd0c5aaa9,0xbc6bb222091c6992e000,1849078,0x35290ff4cd4cc54e4c2a,0x188b0e078756,0x824586c3861b5271a3a0,0x9640001203171b3a8c30,0x98bf61cec8d8226c,0x3e20d5a9078887d61,0xa4511fe06ab87f1c9d20,0x383689190e4540000,0x30b2d01ad6021f1913eb,0x3c0276f154000034ca80,0x848d000000001c227,0xe36a00000000387be5c3,0x1000000002075bc21fc6,0x4000000c7c1f81e012a9,0x888cc59a63d17c1df0c7,0xd044a7357f4610000000,0x1e45da00f8000321fd8,0x37c580f0000000000000,0x1a36400000000448,0xfd273d865a647340de44,0x58c00007152000000002,0x8753230a000050d64000,0x1822c6024b0cf2096b22,0x280000087a02212ec3e0,0x8823889401df29a5,0xe43450383719640edd0c,0xd100d9e2c0160b94f384,0x4a3a183923b08d332617,0xe1c7f19048538e300000,0x21abf0ec302e829da19,0x4a1d258000122fd81077,0xe5e002260a0946af4f4,0xec0cbe29f511a7816d85,0x9e0000a04224cafa0ca0,0x8c3d00a9860a656681f7,0x7ce10005051d1a04190f,0x5ab0ade44a00001003fc,0x8f2216440591f178254,0xc43939ca9097d0811867,0x36c3941dd4c49c878103,0x1513d4688d0422934ff,0x1ef402b4423b99df4d94,0xa60fe81a3e1845ca8c12,0x12450503b2222740ab74,0x7a0786811c7488281218,0xa3eec567401724754000,0x6052c83040709932d34,0x9d5cc819506a2b6cd98e,0x9065c2eb4147f20dd03d,0x240dba115e0faa8148f8,0xc81139f1d11cf73410aa,0x21d3230b06fc17c941e4,0x20bc011f606b7c0d5da5,0x9078f867f00ed84dc18,0x8be03ce7929615dd0f11,0x45a13401a18be8030080,0xfc3acc0390912e45e903,0x4550c418aaef87a21de0,0xa9988f3b11ea47aa1ee,0x281ff82e4328f0000423,0xf0d4dae1d33cd7800020,0x23d60ea0169c8568e6b7,0x1a6c98b420d2448e340e,0x2493af8fa4c5220000e1]) else (natLimbs [4,0xbcad60d2903ca64803d4,0x31f2247055522cc84000,0x1a9a307fc845650f7c8,0x21c121d83cd387582048,0x207700003848c461,0xc88cca082a4cf9c29e03,0x70e168c0ad0e90a00003,0x51432a8283bbcb810000,0x3c52eac830000711,0x1ce36ec35c0000000007,0x2aac3ce0134888264362,0xb22940b540266000,0x270940000000001,0xe5d8048000040fa00005,0x6a3de1eef1ed00003409,0x398d8c4243d3966c96c8,0xdd6b7d413a0000000000,0x8249501c00000000,0x30dd3b4daa45e41c,0x56116a425928e0000052,0xe088886c242d145a89f9,0xa438a3a600001902e220,0xc629300001a77007115b,0x372d942f0b0060a00004,0x1080000366d3a26681e4,0x1e2a069ef0000000,0x8429a42ca011f0d40c,0x16a31321d9b58cb0c14e,0x50a9248f018c,0xf609280002d7bd03f400,0x1c7d4c4b100003,0x4dc3883a000080c38058,0x3119f613e80ec94c2982,0x72e8f5883968037844ed,0x2cb00001a38c181be037,0x30be38c580000000074d,0xd0000186f2a2ca000078,0x2680001402c000026bf9,0x4d56068589e41050c57,0x8638b993cf0ddec26c1b,0x40621ca0353095d64aa1,0x5321dec4c15393f1de,0xf224f8122793ab46db82,0xf4009f4a2d69cfb653ea,0x2140000000000001d5da,0xa13a80001132a000,0x61970000214616c4000,0x182340000a9911,0x8320a46a12a7d192687b,0x1231000007a14d91,0x92c0c761d5b009e03e8a,0xa7c38b978080f6a180b7,0x90879214941697146000,0x3b83743d6715500,0x2061e00005195390d6,0x8811fb85c0883e8e3a6b,0x3a32971f2c0c2e683200,0x91d9969900001245f5,0xe257a9dbd3bdf9c8e23e,0x3a052c66c00004949fae,0xe40001c800edaa08f2b8,0x284c2d74463511a79830,0x42a841a1b0ac893b6c0f,0xfc53170991c792000009,0xaf20902069fc03d6236c,0x883787eba03800000000,0x280a384acd0a556b1e42,0x53b1575222eca9198384,0x492012e2cbd698700000,0xc080000016569a44f5e0,0x70c0a415dd6a9bc9cce0,0x385c0961104b142008b4,0x1c20200b9d0514e79,0xe0000a54fa8aa44193a1,0x35d96bb4e6f037c249ea,0x873a0000c07400006d32,0xc86bdc162c3935631509,0xf734c421f9c11720d2a6,0x6a200000cf4d90d0a295,0x9c46bdc0ba7444681a35,0xab5de000000000789260,0x30a4b1488cae49022289,0x892ec3dca4624c403109,0x801b603ef6079c10a482,0x68000020bd000000164a,0x9961c9cd125e81262a27,0x15c3a896c94cbe18e000,0x9103e646e201a1468c,0x69d31b7c19be9651ca94,0xf333f5c6a2f26a29,0xfc0c5925370978000060,0x19c04340531b1b0a07b4,0x54100232405aa0693147,0xda8b0b27840b999c8083,0xec54545960a03a000000,0x228991cc80000080c,0xa0f1b1f6608f80000000,0x90327837fc174d03050,0xec0000142cf613800001,0xc9d3892cd19700006e2c,0x9e29ce0bcc255c63d3c0]))))
def g251D10 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (natLimbs [637799438,0x1f0b84c085c1c2c00461,0xf408191f0e1c6e858723,0xc2c2a106f0e4785851ba,0x121c8f0b0a180b2121c8,0xf800d85c26042c0e170b,0x84c08581c28580c1cc2e,0x130239071185c26042c0,0xe170b84c08581c285c2d,0x85c26041c32046f0e478,0x5850c85a1f0e058b810b,0x43c1c0b14808687c3824,0x286025040b4021f0e1c0,0xd0f070484030861c1207,0x8a12820581d0f14240b0,0x703c40b06f0b84c08e41,0xc38183785c2604720e1f,0xb84c08581c285c2d85c,0x2604860e1c2406150291,0xe0e1b0b84c08581c2e05,0x1e0b0708401e8ee1f0e0,0x80c161e842030087c387,0x640187a85870401e3040,0x5c06058861c0f1c0c3b8,0x70401e28482029034004,0x30e0790061143c200e14,0x21011e81a1e3b070e068,0x783820204421011e81a1,0xe3b07103d03042000f87,0xec780040430e078a101,0xe83c760e1422101e83c7,0x60e1a1e06c28407a1680,0x8387648407a0b0703c50,0x9040760e2003c6ff7fea,0xbeeff3bf727ac7cc7e27,0xefa76e3a7bd1ce74f2db,0x8f5c35df3eeaf6cdb18d,0x69ea5f493a04ce8e6572,0xa1914c6c622b079800bd,0x4ddb6e516dab46591ec0,0x55b4abc5516a014cda44,0x51568333ef9e2ce4a69b,0x32397ccaf65272609124,0x7a234715e89143761430,0x6e81dbf91f08f3f781bb,0x41ce0e226e5b661aa6d2,0x67232598b4bfa5d62d7,0x9644aef55e29dd4649ff,0x4dd261d2a8921472a2c9,0xfe8313ff1f2cf1e75c3,0x949bd8d8667e32a1884b,0xdc5c42bf94e8a0e4c224,0x3114c8523ed1cf8d8c63,0xc2eb14e89a844a1fb0d6,0x85a026a10206301bc078,0xffee8b0ffd74587ff,0xb9ac3ff5cd61ffac6b0f,0xff70587feb82c3ffdd93,0x1ffcec98ffd764c7fe3b,0x263ffdc131ffae098ffd,0x31d83febaac1ff59560f,0xfae8b07fd64583feb9ac,0x1ff58d60ffae4b07fd62,0x583feb8ac1ff58560ffa,0x62b07ff62543feb12a1f,0xf50950ffec2a87fd6154,0x3fe98aa1ff9d940ffaec,0xa07fd72503ffb1281ff5,0x8940ffaa4a07fd71503f,0xfb0a81ff58540ffa62a0,0x7ff654c3feb2a61ffd91,0x30ffac8987ff614c3feb,0xa61ff54530ffa82987f,0xf64483feb2241ff55120,0xffec2907fd61483fea0a,0x41ff9d910ffaec887fd7,0x5443ffb2a21ff59510ff,0xae8887ff64443feb2221,0xff5cd10ffec6887fd634,0x43fea9a21ff50d10ffae,0x4887ff62443feb1221ff,0x54910ffa84885fd74d86,0xfeb9ec37f5c361bfee8b,0xdff73586ffb82c37fdd,0x931bfaec98ff5614c6ff,0xb82637f5d760bfae9b05,0xfd73d837eb1ec17f5cb6,0xbfae3b05ff75582ffba,0x2c1bfd9160dfac8b05ff,0x735837fb1ac1bf58d60b,0xfee4b06ff625837eb12c,0x17fdc560bfaeca87f960,0x542ffbb2817f5d940bfe,0xe4a05ff71503fcb0281f,0xe54140bfaec987dd634c,0x3fcb02617f5d920bfae8,0x907f960483fca82417fd,0xd910bfaec885ff75442f,0xebaa217fdd110bfae888,0x5ff73442feb9a217fdc9,0x10bfae4887f561443faa,0xa21fd4c510fea42887f,0x960443fca8221fe50110]) else (natLimbs [0x360f05800788c3e386,0x30782c00681e3c1c0c83,0x1f238782c05062110238,0x3e3088422411a0c0d018,0x7a389032007c8e1e0a16,0x84050021102383e401a,0x628878884e30803a860,0xf870503084401d0f8706,0x190b40c8542209000300,0xc3c5022139a0e1b8c830,0x80803e0e108a01030f41,0xc3b14320b1bc391e161a,0x3d1ba3e1c160c8e180,0x911d08378723c2c40ec6,0xe8f870602c30587385c2,0x6041c371c2c061ce1709,0x81070dc80b8581d85c26,0x4863e1709810b8581c3,0x11420811d8de1c8f0b10,0x21118dd030e4785870b2,0x51e0e1b8b811ec3d0c0,0xe858d810ba192f0f0742,0xc7832181e0e85a286c18,0xde1c8607c2c6c1a050c2,0x1f4381f0b2065064307,0x4e0f0742c81d8de1f0e,0x4304862041200182385a,0x1f0e0912120521a1e0e1,0x50d1282048770f430387,0xb8490d128225e1e0e20,0x28128321929120783880,0x90410c3bc103c803c4a0,0x121bc390c0f1c248620,0x4003e3c8703c88321824,0xf071006032151e22870,0xa3d0ca650a8647c38703,0x2111e22870a3b0c21930,0x8447c387032051e22870,0xa230d2050c8f870d0643,0x23e1c24190c8f8708214,0x223d0d0e147618432610,0x88f870f064323e1c2205,0x1e868708230d2050c8f8,0x70d06434391e221a1c20,0x807c50b0861c200807c,0x60802e1c0f108b861101,0xa00108703c4238650a10,0x804381e3d1c24108703c,0x4229184410034021c0f1,0x8e100c4021c0f1d8c10,0x100841c1f140c101e838,0x762e147b01080e4390f1,0xd83890a8420c86100712,0xb1007838a09c190c1007,0x8388038442020108383e,0x3018203b070f451e85f0,0xb10084052f0f1d838a0a,0x4420c104a0f41c0f2020,0x8680c183f100703d144e,0xf05800c03c580890388,0x30323a1e3c046e8e8785,0x850fe0f05801183c6418,0xf8703780c3d1c3c207c8,0x87c051c3c18843d1d8d,0xe070e87c047040287a3b,0x1c40e030e878dc8870f4,0xc3b1c40c1e37203c068,0x8de1e0e187b0047c383,0x22c00768f8706051206f,0xb84c08181c38903985c]))
def g251H10 (j : Nat) : Nat := if 3 ≤ j then 0 else (if j<1 then (natLimbs [1078976,0x38a4407caf912c3410,0x58c000241d392cf437c4,0x4de98b4132c3063e581d,0x77245e6114c5987b3186,0x8bab5f1c5838a39c9a04,0x3c501ddb8ff8379817a8,0x7004e0c9230140f934c,0x61c85328831f97e4730b,0x3be96f28a52d55f41b9f,0x6a7a1c9f2f122d8c8db8,0x9d30510f5ca4afa9a838,0x2bc05f983bb473b593a6,0x319b764000213e68ae7c,0x204874fc78aa17d022a8,0x56cc988d989e78d00ec4,0x8abd5fd01bf81d8c2d8b,0x96446f289f24b0808f55,0x6d7231d415a857cc5bdb,0x46c6a602ffc24834f10,0x10780e101a8517fc2e39,0x76e07e38829c40ab2ecc,0x9698955775215ee45da4,0x99c89c1f707d420006f9,0x58722966758c47b62e10,0xa5b28ed510806ee8a41e,0x18247d840c540c8c2180,0x35a4ce447618743f2d,0x50504d261c3c8544067c,0xaaf8137c9df86d207928,0x9c4457189814747c620c,0x4eb01a2072dc538283c2,0x3b998bc0000816803989,0x4cac133488007b9b5cc3,0x3b7c23bb4010078012de,0x813c1854a84c7f46ada0,0xa113256402da459cad40,0x489d5a64542417de8954,0x974000000020557c6db0,0x7cf863652d2a407a1ba2,0x4f8b3fe7796b18d8a017,0x1f6c72b47a1a2480085c,0x838000128d8000145214,0x1181961185f192aca2dd,0xaf75843846fa1bf44134,0x52f40836341a74a08270,0xb0f84b7c35886f8c86c0,0x979189988bdb9082addf,0x64065dcc8e845f04940c,0x6f7a0d9896e4326c7b30,0x7e5c175c030083dd1478,0x88943381880e48583130,0x2aeb5eac02305b99590d,0xa1769f444ff9150c4cf4,0x28b3685cae385ec83cc0,0x1e1c3bc446a80340abca,0x443da43872696d1c0a90,0x5b7279488bb56f8a61d8,0x6e94a83a4f24271c18c0,0x934ca04001b96a461880,0x6e5f3e5c4a603b01a590,0x1080000d4dc24eacac3d,0x8fc10132310a72705a8d,0x28150b682ce484c54f19,0x7554a49865a84c087040,0x7c0195781601c6e00d0c,0x104000501e180110552e,0xa00117c2200c0701476,0x503e8280b04c1800000,0x201f0101430cde04031,0x42c000bc0a2f80a00c27,0x88211007a03452000b6,0x888304c1140bc0323c2b,0x5c84022010144ee02425,0x4425050060001f2ec09,0x700c070100100304808,0x2c033b8001281506c17,0x2f0012240100c090343a,0x4d010040800c1680a,0xbca407008008000786b,0x60370380206802004b6,0x3785424c0000c010144b,0x1406000510d82506c0b,0x3073068040040000806,0xe0410181212c371c402,0x1c000a800018070040b,0x2181b0181b0004d0700d,0x647b04c0004c3104031,0x9000270300300802,0x20591a8000000205407,0x14002000122f40000c2a,0xb004060502806402,0xac33050441742300805,0x1782a01c000183102c00,0x280e0105413c030280b,0xc4840b8090081c08409,0x20001e1383a03005,0x4001060030cc0406002,0xf0003f03c3e01804,0x3c1500c000000100040,0x1584a0ac030480601008,0x700f008050084f00c27,0xc8001941000c1c0002b]) else (if j<2 then (natLimbs [348220416,0x3282710e6885d49c88,0x1614015019b02b084b95,0x5fa89bb27e8e7a481880,0x2039637ba079967fc1,0x604a784a700c055763d9,0x892656686bedaeea57e8,0x149d7226024c42b98a40,0x3032ac836811381aec,0x25948661290a2e48502c,0x673c715124ff971dae8c,0xa9bc44545afa51884405,0x3f6cab5907c8462c490e,0x7a0456ad27305c54b18b,0x7bf07f0aa7288cd1154c,0x2fbca6af683b99699cc4,0x896c1b4c419065f33b2c,0xaa277ad4816fa99a8d0d,0x923477043cb481102570,0x7d007527406c8601263c,0x3dc725849b5089b44f40,0x2f768d58e80d18a4e4,0x2140001057a403ce54a0,0x9f6e79db172813a12580,0x156b6618f5a38848f8,0x80e0393c2d4c749a4d9c,0x8dfe6af851ba75f8062c,0x467b65f698b40445825f,0x7ff4a0e836c71370848d,0x94e9ae5c435e9b4c2f32,0x1c721226a880003703d8,0x5168157c3ecc090f7df9,0x69387a7c3b7893cc4744,0x38a8354c73da50503c32,0x79bf1e5c70e4847aa91c,0x92fe7340000504be699d,0x4b4000206b40002c63ec,0x698391984c6481ec44c0,0x256d8a7b04801c3fe2,0xaa80000000013efd1418,0x7758a8bd3dc000353799,0x25566d1e6b6e640cac80,0x3863181fb00dc00014,0x8868809f56803a14a280,0x2863a64560332c3440,0x2a9ea029c8280460f4,0x12105d747f9681ba0d18,0xa57b73e037740eae4f49,0x859c61b0a7301c7c1cf6,0x4d6023e05cdc77a43e04,0x94c86c8c0ae8656c6c11,0x68fa5450509c9bc03000,0x98d08eecad2842e07180,0x3f05601fd400ac3ac6,0x5948b160713c7ac00000,0x2798885a2c4af4,0x62a4645c028000089090,0x5880002840e26e4c9240,0x16118416eb658c,0xaa417fec79e567842274,0x5f5190142d1c4a000019,0xa55d25c82eab0d2ca3c4,0xa9601e704035a23801fa,0x6c6298000000bb09978,0xa67c0f6199b03abd9501,0x4062a5805dc15c815247,0x698b261c2c405cb59448,0x77ea0efea64430c50bb0,0x603879781c1d5eb89448,0x89288a4000180b527dc5,0x3ea4190d5cd8a9e95396,0xa4353d6270a44ec712ca,0x400c72066f6c1470a180,0x2867bc82d809d0666e,0x8eb3188000047d549004,0x4b344f1217af3160a7d8,0x41c0001a2dd434f396b4,0x420000200fb396c09878,0x906490dc53706aa42f51,0x70400c2ea6bb7c3413e9,0x95b4616a33e44bfca6cc,0xa60583b0299826102dc8,0x6d681b0428695e400024,0x660000201ec280c00026,0x6ba0992e97a025c00008,0x50c000144380000a6ed2,0x6c12a6c48f9852462540,0x86ac0589ab88af502928,0x8e00002958ac35c00000,0x319180aff4559c,0xae8831f86dc487d669c0,0x300a69a2e969909ac8,0x1f0459f2391491400036,0x8cdc0890383c5848610d,0x5bb88d0000135518aa98,0x7b642ef455dc5b3f1f31,0x6400001024fc31b4ab0c,0x785c853c69c08fca4392,0x1fdac764bb07aa851f4,0xe6088d856101d4c8780,0x1e1b6c9cd095263980,0x8ab8000209e137b52,0x8ff45763487194375980]) else (natLimbs [0xca15e322c2a3005dc,0x32c00b00001852ac295a,0xaca4370094bc39c02e50,0x1f7238f478f26e162bf9,0x521195f409444da8b13f,0x7d975be076bf624a8e65,0x2b4372a31f807ee93745,0x88a07be15d00001e8a28,0x8c2f32010dd09705559c,0x31400004677c36927eec,0x95dc4548507012800018,0xa7400008758fa3aa45d4,0x5d1b178400f589d67e7c,0x125c49b82c3d2c443d08,0x4ca892805474027428dc,0x8b40003f7c866ebcadda,0xa3ac9189a44000000029,0xab6c22160eb167c00000,0x3a2938102c8c7a6df4,0x66c00000697843d411cc,0xada082155c30a3440cc0,0x293094448000184a92,0x89f01e8c45a93a79a878,0x2b8000021b000000003a,0x6bd89a883d81ac087c4c,0x7015af00001c404c8cb0,0x1c8000183344484430a7,0x312d6c94590c5e800008,0x321e39f467c00028b012,0x6fc00001115d92cf183b,0x3fa821086680000021c0,0x2b3cb5a5285c28859c,0x1070e8c53f806bc62e4,0x683fa4f415c0001d5b60,0xa2128e171e80002587bc,0xaecc49f8765ca8ec0d64,0x2abda4b1aa596eec3a70,0x1944781c6494153d0668,0x20d06a204d6a84e77c74,0x3e8e6b0a4a5445310c2e,0x9cb65a827d91acc89305,0x3e3889e56adc07ed9a1f,0x3f3d535c9fc0003809aa,0x11d08f1c8e4041400010,0x4000029158847f993f8,0x8700001c8ad5556e2d7e,0x8de110c93d0d0bc85e04,0x875209fe0f84051c9d8e,0x416e268000185a783630,0x276c482420310e9e68b0,0xa24c5480626cb06182e5,0x5ad130600a3ba41a338c,0xa3048a282c8438e4af26,0x38b86c400020243c6510,0x550381b27aa876084e40,0x1a03306ad26f8c75d4,0x9671a6000000002d4240,0x2f0a9c8b00002a,0x316994a02794173377e6,0x35426ac19c87eab634d,0x92455a322f44a1e659e4,0x473845d1253c7de8acf1,0x874000143fa808d588f3,0x754c755c54e903a68d7c,0x4f800004117609716b9f,0x4bbc690c64db132a86a6,0x746a34873b9b74c00000,0x1c9f8868fda9c4ac5c,0x64160e7b623228ec2538,0x8d40002768d00dae8440,0x1c81b82328687c9e70,0x59746b8c167c60993724,0x2644998e792289000000,0x2b8f3a84b89d58805e,0xf1759d04321274410c8,0x485074870aca09c7374,0xf115d90244d93196bd0,0x6ffe75489ec47fc70e6c,0x3b893902a4159f09630,0x3e40000018103d46ad2a,0x81d1873c91124de5803f,0x770c077e777c27db6f30,0xfde01685fd4689826e9,0x78099d131ed074102360,0x59839574005ca90c9a64,0x6b1c04f89b36652ca798,0x3535a5ca98dba95c3485,0x956822ff78bfa7e66338,0xbee9d546e1b50456c60,0x42460d7f17fb4dfa5b58,0x2080604c494c842643c2,0x7738a5c6ae1e7e1987c5,0x9c8ba8e471ec33d6a8d8,0x36566285a1a83f403878,0x959491d8307e29e69108,0x6cca65601a6897e49ea3,0x2eae8a9a8cac2b545654])))
def g251D11 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x60e0a003c1860683828,0x10f18180c043c38500,0x8584810e06181a161204,0x583870683810f0e0b1,0x8184810003c386068584,0x810e141a161204385850,0x61000010f0e1fbda8bd5,0x120cd04d1b07c00ffd87,0xfd61ff4c7ff60ff583fd,0x50ff503fd30ff483fd10])
def g251H11 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [4047,0x812855987a000393d01,0x7902521a8000000282a0,0x1003216941ed0f8002,0x2c6100000262826b2,0x535dc000e064000460a7,0x2d5154e6b51920630001,0x82e8144000bda687e686,0x555d85e0c75611408220,0x1c000a9e000000000000,0xc188646,0x1a450000000000202,0x231e75830000000243c0,0,0x2e42917c00089d,0xe415856c000b0f000012,0x4070106c000c8a3167a,0x1a400025ac4270000000,0x313d43d619fc579140c6,0x147f000146f00028,0x4c0003c5db0fda240000,0xf0e8831000,0x1c68d1b3d65000187bdc,0x4000286246500000323,0x19f3120ec0000000000,0x216c0000085b1,0x760e6d220003616dd240,0x21b5a0b2d200000000,40984576,0x2151285e856000060431,0x3542c71f40007d09260f,0x534f6b612024db1ce906,0xa07fc800000000c0d400,0x11c7d37dde20095c260,0x7800000000002e320003,0x70d0074000000000034e,0xdc1071c8938b0d000070,0x44000c0a4000000313cb,0x14961a0003423090d401,0xd978000c9c11553063b6,0xa69da4467c60000e000c,0x36d81400074ea853c053,0xc596021d61c580512c84,0xc0000001b240002f7795,0xfae3b3c4400061500001,0x112e25e1df483157186e,0xdc11c162160e52680184,0x894561b11f00,957415426,0xd6c503701a0001028a02,0xe40f000176615f400010,0xcf96a0000042000146b3,0x5a4076e970000000262d,0xcd0cc0c0000438b011f7,0x600020050003c4efd9ce,0x628598b1ea12675a805f,0x152a10c866898625df03,0x9c74000081ce424000d9,0x60000b170000604ca57e,0xd66c2460b4d310000504,0x802b37094f902f000043,0x944c84b000293558c6c,0x2b0000000e1288472107,0x420e0de9762443450430,0xc130f0c08816c004a454,0x4414400220c08a0041c,0x3040c60001843010000,0x33c00c000c000140180])
def g251D12 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5080c1010037f
def g251H12 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xd24165d800684000000,0x200000000000000000,0x3680000000000c480,0xb100000000001c60000,0,53608448,0xc0400000000000,0x1c0000000000,42,0x90000000000001900000,0x2d6e2000000000,0xec32545400d500,0x36000000000000000,0x5080000000000000000,0x10cd3003660000,0x2c5000000000,50790440])
def g251L : Nat → Packing
  | 6 => (89,6,7,0,0,10,0,g251D6)
  | 7 => (765,5,7,0,0,15,0,g251D7)
  | 8 => (1210,4,7,0,0,16,0,g251D8)
  | 9 => (711,3,7,0,0,16,0,g251D9)
  | 10 => (132,2,7,0,0,13,0,g251D10)
  | 11 => (10,1,7,0,0,9,0,g251D11)
  | 12 => (1,0,7,0,0,0,0,g251D12)
  | _ => emptyPacking
def g251I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 35 223 5 13 7 2 g251H7
  | 8 => lookupWord 321 1579 8 16 10 2 g251H8
  | 9 => lookupWord 466 2129 10 17 11 2 g251H9
  | 10 => lookupWord 303 1319 10 16 10 2 g251H10
  | 11 => lookupWord 60 359 6 14 8 2 g251H11
  | 12 => lookupWord 6 139 1 10 4 2 g251H12
  | _ => fun _ => none
def g251 : Forest := ⟨251,12,fun i => g251Y[i]?.getD (0,0),g251C,g251A,g251L,g251I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P6_0 : block g251 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P6_2 : block g251 6 2 87=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B6 : block g251 6 0 89=true := (@block_merge g251 6 0 2 87 g251P6_0 g251P6_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P7_0 : block g251 7 0 63=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P7_63 : block g251 7 63 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P7_159 : block g251 7 159 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P7_255 : block g251 7 255 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P7_351 : block g251 7 351 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P7_447 : block g251 7 447 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P7_543 : block g251 7 543 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P7_639 : block g251 7 639 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P7_735 : block g251 7 735 30=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B7 : block g251 7 0 765=true := (@block_merge g251 7 0 351 414 (@block_merge g251 7 0 159 192 (@block_merge g251 7 0 63 96 g251P7_0 g251P7_63) (@block_merge g251 7 159 96 96 g251P7_159 g251P7_255)) (@block_merge g251 7 351 192 222 (@block_merge g251 7 351 96 96 g251P7_351 g251P7_447) (@block_merge g251 7 543 96 126 g251P7_543 (@block_merge g251 7 639 96 30 g251P7_639 g251P7_735))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_0 : block g251 8 0 41=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_41 : block g251 8 41 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_137 : block g251 8 137 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_233 : block g251 8 233 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_329 : block g251 8 329 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_425 : block g251 8 425 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_521 : block g251 8 521 7=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_528 : block g251 8 528 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_624 : block g251 8 624 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_720 : block g251 8 720 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_816 : block g251 8 816 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_912 : block g251 8 912 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_1008 : block g251 8 1008 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_1104 : block g251 8 1104 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_1200 : block g251 8 1200 10=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B8 : block g251 8 0 1210=true := (@block_merge g251 8 0 528 682 (@block_merge g251 8 0 233 295 (@block_merge g251 8 0 41 192 g251P8_0 (@block_merge g251 8 41 96 96 g251P8_41 g251P8_137)) (@block_merge g251 8 233 192 103 (@block_merge g251 8 233 96 96 g251P8_233 g251P8_329) (@block_merge g251 8 425 96 7 g251P8_425 g251P8_521))) (@block_merge g251 8 528 384 298 (@block_merge g251 8 528 192 192 (@block_merge g251 8 528 96 96 g251P8_528 g251P8_624) (@block_merge g251 8 720 96 96 g251P8_720 g251P8_816)) (@block_merge g251 8 912 192 106 (@block_merge g251 8 912 96 96 g251P8_912 g251P8_1008) (@block_merge g251 8 1104 96 10 g251P8_1104 g251P8_1200))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P9_0 : block g251 9 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P9_4 : block g251 9 4 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P9_100 : block g251 9 100 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P9_196 : block g251 9 196 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P9_292 : block g251 9 292 43=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P9_335 : block g251 9 335 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P9_431 : block g251 9 431 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P9_527 : block g251 9 527 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P9_623 : block g251 9 623 36=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P9_659 : block g251 9 659 52=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B9 : block g251 9 0 711=true := (@block_merge g251 9 0 335 376 (@block_merge g251 9 0 100 235 (@block_merge g251 9 0 4 96 g251P9_0 g251P9_4) (@block_merge g251 9 100 96 139 g251P9_100 (@block_merge g251 9 196 96 43 g251P9_196 g251P9_292))) (@block_merge g251 9 335 192 184 (@block_merge g251 9 335 96 96 g251P9_335 g251P9_431) (@block_merge g251 9 527 96 88 g251P9_527 (@block_merge g251 9 623 36 52 g251P9_623 g251P9_659))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P10_0 : block g251 10 0 59=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P10_59 : block g251 10 59 73=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B10 : block g251 10 0 132=true := (@block_merge g251 10 0 59 73 g251P10_0 g251P10_59)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P11_0 : block g251 11 0 10=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B11 : block g251 11 0 10=true := g251P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P12_0 : block g251 12 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B12 : block g251 12 0 1=true := g251P12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251T : checkedTables g251 12 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g251 0 0 0 = true)
  · exact (rfl : block g251 1 0 0 = true)
  · exact (rfl : block g251 2 0 0 = true)
  · exact (rfl : block g251 3 0 0 = true)
  · exact (rfl : block g251 4 0 0 = true)
  · exact (rfl : block g251 5 0 0 = true)
  · exact g251B6
  · exact g251B7
  · exact g251B8
  · exact g251B9
  · exact g251B10
  · exact g251B11
  · exact g251B12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251G : graphValid g251 (boundsBefore K235) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low251 : Lower true (varsX 251) (graphGoal 251) 13 := lower_forest (g:=g251) (i:=0) (hints:=16777299) (before_sound K235 V235) g251G g251T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K251 := extendKnown K235 13 [(251,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V251 : Known true K251 := extend_ok (m:=251) V235 low251 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255R : Impossible true graph 13 sevenInputs.toFinset := by
  change Impossible true (graphGoal 255) 13 sevenInputs.toFinset
  exact cut_root (m:=255) (before_sound K251 V251) (4,0,251,0,13) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_meta_122270

open PEqualNP.Outside.L_meta_122270 in
theorem PEqualNP.Outside.L_meta_122270 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fit _ correct
  exact replaceShort g255R gates o fit correct

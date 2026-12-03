import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull requests #142272
   (grayboywilliams, V_meta_128109__k13.lean) and #141867 (b-chase, V_meta_127691__k13.lean). Namespace and row payload changed. -/

namespace PEqualNP.Outside.V_meta_132873__k12

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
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
abbrev Row := Fin 64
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
      simp [eqv]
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
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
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
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
theorem landD (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem shrD (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
def bitv (v i : Nat) : Nat := Nat.land (Nat.shiftRight v i) 1
theorem bitv_toNat (v i : Nat) : bitv v i = (Nat.testBit v i).toNat := by
  unfold bitv
  rw [landD, shrD, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
def sameM (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) true (Nat.beq (bitv v p.2) 1) (Nat.beq (bitv v p.1) 1))
    (Nat.beq (bitv v p.1) (bitv v p.2)) u
theorem sameM_eq (u : Bool) (p : Nat × Nat) (v : Nat) : sameM u p v = same u p v := by
  unfold sameM same
  rw [bitv_toNat, bitv_toNat]
  cases u <;> cases Nat.testBit v p.1 <;> cases Nat.testBit v p.2 <;> rfl
def mkSepsSM (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (sameM u q) s with | some bs => some (q, bs) | none => none
theorem mkSepsSM_eq (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : mkSepsSM u s ss = mkSepsS u s ss := by
  unfold mkSepsSM mkSepsS
  congr 1; funext q
  rw [show sameM u q = same u q from funext (sameM_eq u q)]
def kbit (kk : Bool × Bool) : Nat := bif kk.1 then (bif kk.2 then 8 else 2) else (bif kk.2 then 4 else 1)
def bitOK (m : Nat) (kk : Bool × Bool) : Bool := Nat.beq (Nat.land m (kbit kk)) (kbit kk)
def code4 (qa qb : Bool) : Nat := bif qa then (bif qb then 15 else 3) else (bif qb then 5 else 1)
theorem code4_lt (qa qb : Bool) : code4 qa qb < 16 := by cases qa <;> cases qb <;> decide
set_option maxRecDepth 100000 in
theorem bitOK_lor : ∀ a c : Fin 16, ∀ k1 k2 : Bool,
    bitOK (Nat.lor a.val c.val) (k1, k2) = (bitOK a.val (k1, k2) || bitOK c.val (k1, k2)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem bitOK_clear : ∀ n m : Fin 16, ∀ k1 k2 : Bool,
    bitOK (Nat.land n.val (Nat.xor 15 m.val)) (k1, k2) = (bitOK n.val (k1, k2) && !bitOK m.val (k1, k2)) := by decide +kernel
theorem bitOK_code4 : ∀ qa qb k1 k2 : Bool, bitOK (code4 qa qb) (k1, k2) = ((!k1 || qa) && (!k2 || qb)) := by decide
set_option maxRecDepth 100000 in
theorem zero16 : ∀ n : Fin 16, Nat.beq n.val 0 =
    (!bitOK n.val (true, true) && !bitOK n.val (true, false) && !bitOK n.val (false, true) && !bitOK n.val (false, false)) := by decide +kernel
theorem lor_lt16 {a c : Nat} (ha : a < 16) (hc : c < 16) : Nat.lor a c < 16 :=
  Nat.or_lt_two_pow (n := 4) ha hc
theorem land_lt16 {a : Nat} (c : Nat) (ha : a < 16) : Nat.land a c < 16 :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha
def relCode (a b : Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 15
    (fun x _ ih => Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 (Nat.land ih 3) (Nat.beq x b))
      (Bool.rec (motive := fun _ => Nat) (Nat.land ih 5) (Nat.land ih 1) (Nat.beq x b)) (Nat.beq x a))
theorem relCode_spec (a b : Nat) : ∀ bs : List Nat,
    relCode a b bs = bif allIn2 a b bs then code4 (!(mem1 a bs)) (!(mem1 b bs)) else 0
  | [] => rfl
  | x :: xs => by
    have e1 : relCode a b (x :: xs) = Bool.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat) 0 (Nat.land (relCode a b xs) 3) (Nat.beq x b))
        (Bool.rec (motive := fun _ => Nat) (Nat.land (relCode a b xs) 5) (Nat.land (relCode a b xs) 1) (Nat.beq x b))
        (Nat.beq x a) := rfl
    have e2 : allIn2 a b (x :: xs) = ((Nat.beq x a || Nat.beq x b) && allIn2 a b xs) := rfl
    have e3 : mem1 a (x :: xs) = (Nat.beq x a || mem1 a xs) := rfl
    have e4 : mem1 b (x :: xs) = (Nat.beq x b || mem1 b xs) := rfl
    rw [e1, e2, e3, e4, relCode_spec a b xs]
    cases Nat.beq x a <;> cases Nat.beq x b <;> cases allIn2 a b xs <;> cases mem1 a xs <;> cases mem1 b xs <;> rfl
def mkSepsPM (a b : Nat) (sepsS : List SepS) : List ((Nat × Nat) × Nat) :=
  sepsS.filterMap fun q => stK (relCode a b q.2) fun c =>
    Bool.rec (motive := fun _ => Option ((Nat × Nat) × Nat)) (some (q.1, c)) none (Nat.beq c 0)
theorem mkSepsPM_eq (a b : Nat) (sepsS : List SepS) :
    mkSepsPM a b sepsS = (mkSepsP a b sepsS).map (fun e => (e.1, code4 e.2.1 e.2.2)) := by
  unfold mkSepsPM mkSepsP
  rw [List.map_filterMap]
  congr 1; funext q
  rw [stK_eq, relCode_spec]
  cases allIn2 a b q.2 <;> cases mem1 a q.2 <;> cases mem1 b q.2 <;> rfl
def mkCutsPM (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      stK (relCode a b bs) fun rc =>
        Bool.rec (motive := fun _ => Option CutP0)
          (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, Nat.beq (Nat.land rc 2) 2, Nat.beq (Nat.land rc 4) 4))
          none (Nat.beq rc 0)
theorem mkCutsPM_eq (k a b : Nat) (cutsS : List CutS) : mkCutsPM k a b cutsS = mkCutsPF k a b cutsS := by
  unfold mkCutsPM mkCutsPF
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  dsimp only
  rw [stK_eq, relCode_spec]
  cases allIn2 a b bs <;> cases mem1 a bs <;> cases mem1 b bs <;> rfl
def maskZ (u : Bool) (z : Nat) (sepsP : List ((Nat × Nat) × Nat)) : Nat :=
  sepsP.foldl (fun acc q => bif sameM u q.1 z then Nat.lor acc q.2 else acc) 0
def orCodes : List (Bool × Bool) → Nat → Nat
  | [], acc => acc
  | q :: l, acc => orCodes l (Nat.lor acc (code4 q.1 q.2))
theorem maskZ_aux (u : Bool) (z : Nat) : ∀ (sepsP : List SepP) (acc : Nat),
    (sepsP.map (fun e => (e.1, code4 e.2.1 e.2.2))).foldl (fun acc q => bif sameM u q.1 z then Nat.lor acc q.2 else acc) acc =
      orCodes (mkSepsZ u z sepsP) acc
  | [], _ => rfl
  | q :: l, acc => by
    have e : mkSepsZ u z (q :: l) = (bif same u q.1 z then q.2 :: mkSepsZ u z l else mkSepsZ u z l) := by
      unfold mkSepsZ
      rw [List.filterMap_cons]
      cases same u q.1 z <;> rfl
    rw [e, List.map_cons, List.foldl_cons, sameM_eq]
    cases same u q.1 z
    · exact maskZ_aux u z l acc
    · exact maskZ_aux u z l _
theorem maskZ_eq (u : Bool) (z : Nat) (sepsP : List SepP) :
    maskZ u z (sepsP.map (fun e => (e.1, code4 e.2.1 e.2.2))) = orCodes (mkSepsZ u z sepsP) 0 :=
  maskZ_aux u z sepsP 0
theorem orCodes_lt : ∀ (l : List (Bool × Bool)) (acc : Nat), acc < 16 → orCodes l acc < 16
  | [], _, h => h
  | q :: l, acc, h => orCodes_lt l _ (lor_lt16 h (code4_lt q.1 q.2))
theorem orCodes_bit (kk : Bool × Bool) : ∀ (l : List (Bool × Bool)) (acc : Nat), acc < 16 →
    bitOK (orCodes l acc) kk = (bitOK acc kk || l.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
  | [], acc, _ => by simp [orCodes]
  | q :: l, acc, h => by
    have hc := code4_lt q.1 q.2
    have e : orCodes (q :: l) acc = orCodes l (Nat.lor acc (code4 q.1 q.2)) := rfl
    rw [e, orCodes_bit kk l _ (lor_lt16 h hc)]
    have b1 := bitOK_lor ⟨acc, h⟩ ⟨code4 q.1 q.2, hc⟩ kk.1 kk.2
    have b2 := bitOK_code4 q.1 q.2 kk.1 kk.2
    rw [show ((kk.1, kk.2) : Bool × Bool) = kk from rfl] at b1 b2
    dsimp only at b1
    rw [b1, b2, List.any_cons, Bool.or_assoc]
def needBit (k rl m nk bit : Nat) : Nat :=
  bif Nat.blt k (Nat.add rl nk) || Nat.beq (Nat.land m bit) bit then 0 else bit
def needMask (k rl m : Nat) : Nat :=
  Nat.lor (needBit k rl m 2 8) (Nat.lor (needBit k rl m 1 2) (Nat.lor (needBit k rl m 1 4) (needBit k rl m 0 1)))
theorem needMask_bit (k rl m : Nat) (ka kb : Bool) :
    bitOK (needMask k rl m) (ka, kb) = !(Nat.blt k (Nat.add rl (Nat.add (bl ka) (bl kb))) || bitOK m (ka, kb)) := by
  unfold needMask needBit
  generalize h1 : (Nat.blt k (Nat.add rl 2) || Nat.beq (Nat.land m 8) 8) = c1
  generalize h2 : (Nat.blt k (Nat.add rl 1) || Nat.beq (Nat.land m 2) 2) = c2
  generalize h3 : (Nat.blt k (Nat.add rl 1) || Nat.beq (Nat.land m 4) 4) = c3
  generalize h4 : (Nat.blt k (Nat.add rl 0) || Nat.beq (Nat.land m 1) 1) = c4
  cases ka <;> cases kb
  · have e : (Nat.blt k (Nat.add rl (Nat.add (bl false) (bl false))) || bitOK m (false, false)) = c4 := h4
    rw [e]; cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
  · have e : (Nat.blt k (Nat.add rl (Nat.add (bl false) (bl true))) || bitOK m (false, true)) = c3 := h3
    rw [e]; cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
  · have e : (Nat.blt k (Nat.add rl (Nat.add (bl true) (bl false))) || bitOK m (true, false)) = c2 := h2
    rw [e]; cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
  · have e : (Nat.blt k (Nat.add rl (Nat.add (bl true) (bl true))) || bitOK m (true, true)) = c1 := h1
    rw [e]; cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
theorem needMask_lt (k rl m : Nat) : needMask k rl m < 16 := by
  unfold needMask needBit
  generalize (Nat.blt k (Nat.add rl 2) || Nat.beq (Nat.land m 8) 8) = c1
  generalize (Nat.blt k (Nat.add rl 1) || Nat.beq (Nat.land m 2) 2) = c2
  generalize (Nat.blt k (Nat.add rl 1) || Nat.beq (Nat.land m 4) 4) = c3
  generalize (Nat.blt k (Nat.add rl 0) || Nat.beq (Nat.land m 1) 1) = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide
def ckill (kk : Bool × Bool) (c : Nat × Nat × Nat × Nat × Bool × Bool × Bool) : Bool :=
  match c with
  | (kp, ltz, ca, cb, ava, avb, avz) =>
    (!kk.1 || ava) && (!kk.2 || avb) &&
    Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
      (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz
def bits4 (c : Nat × Nat × Nat × Nat × Bool × Bool × Bool) : Nat :=
  Nat.lor (bif ckill (true, true) c then 8 else 0) (Nat.lor (bif ckill (true, false) c then 2 else 0)
    (Nat.lor (bif ckill (false, true) c then 4 else 0) (bif ckill (false, false) c then 1 else 0)))
theorem bits4_bit (c : Nat × Nat × Nat × Nat × Bool × Bool × Bool) (kk : Bool × Bool) : bitOK (bits4 c) kk = ckill kk c := by
  unfold bits4
  rcases kk with ⟨ka, kb⟩
  cases ka <;> cases kb <;>
    generalize ckill (true, true) c = c1 <;> generalize ckill (true, false) c = c2 <;>
    generalize ckill (false, true) c = c3 <;> generalize ckill (false, false) c = c4 <;>
    cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
theorem bits4_lt (c : Nat × Nat × Nat × Nat × Bool × Bool × Bool) : bits4 c < 16 := by
  unfold bits4
  generalize ckill (true, true) c = c1; generalize ckill (true, false) c = c2
  generalize ckill (false, true) c = c3; generalize ckill (false, false) c = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide
def cutOne (u : Bool) (z : Nat) (c : CutP0) : Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  match c with
  | (d, kp, lt, P, ca, cb, ava, avb) =>
    stK (Nat.add lt (cnF d z)) fun ltz =>
      Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
        (let avz := avF u d P z
         Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
           (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
        (Nat.blt kp ltz)
theorem mkCutsZF_def (u : Bool) (z : Nat) (cutsP : List CutP0) : mkCutsZF u z cutsP = cutsP.filterMap (cutOne u z) := by
  unfold mkCutsZF
  congr 1
theorem mkCutsZF_cons (u : Bool) (z : Nat) (c : CutP0) (cs : List CutP0) :
    mkCutsZF u z (c :: cs) = (match cutOne u z c with | some e => e :: mkCutsZF u z cs | none => mkCutsZF u z cs) := by
  rw [mkCutsZF_def, mkCutsZF_def, List.filterMap_cons]
  cases cutOne u z c <;> rfl
def cutMask (u : Bool) (z : Nat) (c : CutP0) : Nat :=
  match cutOne u z c with
  | some e => bits4 e
  | none => 0
theorem cutMask_lt (u : Bool) (z : Nat) (c : CutP0) : cutMask u z c < 16 := by
  unfold cutMask
  cases cutOne u z c with
  | none => decide
  | some e => exact bits4_lt e
def cutMaskF (u : Bool) (z : Nat) (c : CutP0) : Nat :=
  match c with
  | (d, kp, lt, P, ca, cb, ava, avb) =>
    stK (Nat.add lt (cnF d z)) fun ltz =>
      Bool.rec (motive := fun _ => Nat) 0
        (let avz := avF u d P z
         Bool.rec (motive := fun _ => Nat) 0
           (Nat.lor (bif ((!true || ava) && (!true || avb) && Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1) (Nat.add (bif true then 0 else ca) (bif true then 0 else cb))) ltz) then 8 else 0)
             (Nat.lor (bif ((!true || ava) && (!false || avb) && Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1) (Nat.add (bif true then 0 else ca) (bif false then 0 else cb))) ltz) then 2 else 0)
               (Nat.lor (bif ((!false || ava) && (!true || avb) && Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1) (Nat.add (bif false then 0 else ca) (bif true then 0 else cb))) ltz) then 4 else 0)
                 (bif ((!false || ava) && (!false || avb) && Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1) (Nat.add (bif false then 0 else ca) (bif false then 0 else cb))) ltz) then 1 else 0))))
           (avz || (ava && avb)))
        (Nat.blt kp ltz)
theorem cutMaskF_eq (u : Bool) (z : Nat) (c : CutP0) : cutMaskF u z c = cutMask u z c := by
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  unfold cutMaskF cutMask cutOne
  simp only [stK_eq]
  cases Nat.blt kp (Nat.add lt (cnF d z))
  · rfl
  · cases h : (avF u d P z || (ava && avb))
    · simp only [h]
    · simp only [h]; rfl
def cutLoop (u : Bool) (z : Nat) (cuts : List CutP0) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun need => need)
    (fun c _ ih need => Bool.rec (motive := fun _ => Nat)
      (stK (Nat.land need (Nat.xor 15 (cutMaskF u z c))) fun need2 => ih need2) 0 (Nat.beq need 0)) cuts
theorem bitOK_zero (kk : Bool × Bool) : bitOK 0 kk = false := by
  rcases kk with ⟨ka, kb⟩; cases ka <;> cases kb <;> rfl
theorem cutLoop_spec (u : Bool) (z : Nat) (kk : Bool × Bool) : ∀ (cuts : List CutP0) (need : Nat), need < 16 →
    bitOK (cutLoop u z cuts need) kk = (bitOK need kk && !((mkCutsZF u z cuts).any (ckill kk)))
  | [], need, _ => by
    have e : cutLoop u z [] need = need := rfl
    have e2 : mkCutsZF u z [] = [] := rfl
    rw [e, e2]; simp
  | c :: cs, need, h => by
    have e : cutLoop u z (c :: cs) need = Bool.rec (motive := fun _ => Nat)
        (stK (Nat.land need (Nat.xor 15 (cutMaskF u z c))) fun need2 => cutLoop u z cs need2) 0 (Nat.beq need 0) := rfl
    rw [e, cutMaskF_eq]
    cases h0 : Nat.beq need 0
    · have hl : Nat.land need (Nat.xor 15 (cutMask u z c)) < 16 := land_lt16 _ h
      show bitOK (stK (Nat.land need (Nat.xor 15 (cutMask u z c))) fun need2 => cutLoop u z cs need2) kk = _
      rw [stK_eq, cutLoop_spec u z kk cs _ hl]
      have b := bitOK_clear ⟨need, h⟩ ⟨cutMask u z c, cutMask_lt u z c⟩ kk.1 kk.2
      rw [show ((kk.1, kk.2) : Bool × Bool) = kk from rfl] at b
      dsimp only at b
      rw [b, mkCutsZF_cons]
      unfold cutMask
      cases cutOne u z c with
      | none => simp [bitOK_zero]
      | some e2 => simp [bits4_bit, Bool.and_assoc]
    · have hz : need = 0 := Nat.eq_of_beq_eq_true h0
      subst hz
      show bitOK 0 kk = _
      rw [bitOK_zero]; rfl
def linkOK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (kws : List KwD) (rest : List Nat) (a b z : Nat)
    (kk : Bool × Bool) : Bool :=
  let kid := kidN rest a b z kk.1 kk.2
  (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
  (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def pairOKM (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  (opsOf u).all fun o =>
    stK (nb o p.1 p.2.1) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        stK (maskZ u z (mkSepsPM p.1 p.2.1 sepsS)) fun m =>
          stK (needMask k p.2.2.length m) fun need0 =>
            Nat.beq need0 0 ||
              stK (cutLoop u z (mkCutsPM k p.1 p.2.1 cutsS) need0) fun rem =>
                keeps.all fun kk => !(bitOK rem kk) || linkOK u k next un kws p.2.2 p.1 p.2.1 z kk
theorem empty_or_all {α : Type} (q : α → Bool) : ∀ l : List α, (l.isEmpty || l.all q) = l.all q
  | [] => rfl
  | _ :: _ => rfl
theorem filter_all {α : Type} (p q : α → Bool) : ∀ l : List α, (l.filter p).all q = l.all (fun x => !p x || q x)
  | [] => rfl
  | x :: l => by
    rw [List.filter_cons]
    cases hp : p x <;> simp [hp, filter_all p q l]
theorem any_imp {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) : ∀ l : List α, l.any p = true → l.any q = true
  | [], h0 => by cases h0
  | x :: l, h0 => by
    rw [List.any_cons, Bool.or_eq_true] at h0 ⊢
    rcases h0 with h1 | h1
    · exact Or.inl (h x h1)
    · exact Or.inr (any_imp h l h1)
theorem keeps_all (f : Bool × Bool → Bool) :
    keeps.all f = (f (true, true) && f (true, false) && f (false, true) && f (false, false)) := by
  simp [keeps, Bool.and_assoc]
theorem fh : ∀ s a c l : Bool, (!(!(s || a) && !c) || l) = (!(!(s || a)) || (c || l)) := by decide
set_option maxRecDepth 100000 in
theorem big : ∀ s1 s2 s3 s4 a1 a2 a3 a4 r1 r2 r3 r4 : Bool, (a1 = true → a2 = true ∧ a3 = true ∧ a4 = true) →
    ((!(!(s1 || a1)) && !(!(s2 || a2)) && !(!(s3 || a3)) && !(!(s4 || a4))) ||
      ((!(!(s1 || a1)) || r1) && (!(!(s2 || a2)) || r2) && (!(!(s3 || a3)) || r3) && (!(!(s4 || a4)) || r4))) =
    (a1 || ((!(!(s1 || a1)) || r1) && (!(!(s2 || a2)) || r2) && (!(!(s3 || a3)) || r3) && (!(!(s4 || a4)) || r4))) := by
  decide +kernel
theorem assemble (S A C L : Bool × Bool → Bool) (need0 rem : Nat) (hlt : need0 < 16)
    (himp : A (true, true) = true → ∀ kk, A kk = true)
    (hn : ∀ kk, bitOK need0 kk = !(S kk || A kk))
    (hr : ∀ kk, bitOK rem kk = (bitOK need0 kk && !C kk)) :
    (Nat.beq need0 0 || keeps.all (fun kk => !(bitOK rem kk) || L kk)) =
    (A (true, true) || ((keeps.filter (fun kk => !(S kk || A kk))).isEmpty ||
      (keeps.filter (fun kk => !(S kk || A kk))).all (fun kk => C kk || L kk))) := by
  rw [empty_or_all, filter_all, keeps_all, keeps_all]
  have hz := zero16 ⟨need0, hlt⟩
  dsimp only at hz
  rw [hz]
  simp only [hr, hn, fh]
  exact big (S (true, true)) (S (true, false)) (S (false, true)) (S (false, false))
    (A (true, true)) (A (true, false)) (A (false, true)) (A (false, false))
    (C (true, true) || L (true, true)) (C (true, false) || L (true, false))
    (C (false, true) || L (false, true)) (C (false, false) || L (false, false))
    (fun h => ⟨himp h _, himp h _, himp h _⟩)
theorem pairOKM_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKM u k next un sepsS cutsS kws s p = pairOKK u k next un sepsS cutsS kws s p := by
  unfold pairOKM pairOKK
  dsimp only
  congr 1; funext o
  simp only [stK_eq]
  congr 1
  rw [mkSepsPM_eq, maskZ_eq, mkCutsPM_eq]
  have hm : orCodes (mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 sepsS)) 0 < 16 := orCodes_lt _ _ (by decide)
  have hlt := needMask_lt k p.2.2.length (orCodes (mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 sepsS)) 0)
  exact assemble
    (fun kk => Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))))
    (fun kk => (mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 sepsS)).any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
    (fun kk => (mkCutsZF u (nb o p.1 p.2.1) (mkCutsPF k p.1 p.2.1 cutsS)).any (ckill kk))
    (fun kk => linkOK u k next un kws p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk)
    _ _ hlt
    (fun h kk => any_imp (fun q hq => by
      rcases kk with ⟨ka, kb⟩
      revert hq; cases q.1 <;> cases q.2 <;> cases ka <;> cases kb <;> simp) _ h)
    (fun kk => by
      rcases kk with ⟨ka, kb⟩
      rw [needMask_bit, orCodes_bit (ka, kb) _ _ (by decide), bitOK_zero, Bool.false_or])
    (fun kk => cutLoop_spec u _ kk _ _ hlt)
def stOKM (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKM u k next sh.1 (mkSepsSM u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKM_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKM u T t k next st = stOKK u T t k next st := by
  unfold stOKM stOKK
  simp only [mkSepsSM_eq]
  congr 1; congr 1; funext p
  exact pairOKM_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKM u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  have hM : stOKM u T t k next p = true := List.all_eq_true.mp h p hp
  rw [stOKM_eq, stOKK_eq] at hM
  exact stStep hB ht hI (stOKF_sound hM)
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨63, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit

theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega

theorem levelAppend {u T k} {l r : List StP}
    (hl : LevelNT u T k (.leaf l)) (hr : LevelNT u T k (.leaf r)) :
    LevelNT u T k (.leaf (l ++ r)) := by
  intro b p hp
  change p ∈ l ++ r at hp
  rcases List.mem_append.mp hp with h | h
  · exact hl b p h
  · exact hr b p h
abbrev LA {u T k l r} := @levelAppend u T k l r

def w0 : Nat := 0xffff0000ffff0000
def w1 : Nat := 0xf0f0f0f0f0f0f0f0
def w2 : Nat := 0xffffffff00000000
def w3 : Nat := 0xaaaaaaaaaaaaaaaa
def w4 : Nat := 0xcccccccccccccccc
def w5 : Nat := 0xff00ff00ff00ff00
def w6 : Nat := 0xfff0fff0fff0fff0
def w7 : Nat := 0xffffffffcccccccc
def w8 : Nat := 0xffffaaaaffffaaaa
def w9 : Nat := 0xfff0fff0ccc0ccc0
def w10 : Nat := 0xfffffffff0f0f0f0
def w11 : Nat := 0x5550555055505550
def w12 : Nat := 0xffff000000000000
def w13 : Nat := 0xf0f00000f0f0000
def w14 : Nat := 0xaaaa0000aaaa0000
def w15 : Nat := 0x8888888888888888
def w16 : Nat := 0xff000000ff0000
def w17 : Nat := 0xaaaa0000aaaa
def w18 : Nat := 0xffff0000
def w19 : Nat := 0xfcfcfcfcfcfcfcfc
def w20 : Nat := 0xfff00000fff00000
def w21 : Nat := 0xafafaaaaafafaaaa
def w22 : Nat := 0x3330333033303330
def w23 : Nat := 0xff00ff00cc00cc
def w24 : Nat := 0xffaaffaaffaaffaa
def w25 : Nat := 0xf0f0ffffc0c0cccc
def w26 : Nat := 0xcfcfcccccfcfcccc
def w27 : Nat := 0xfffff0f0f0f0f0f0
def w28 : Nat := 0xfff0fff000000000
def w29 : Nat := 0xffff5550ffff5550
def w30 : Nat := 0xffffcccccccccccc
def w31 : Nat := 0xfff00000fff0
def w32 : Nat := 0xffff0000cccc0000
def w33 : Nat := 0xf0f00000ffff0000
def w34 : Nat := 0xf0f0f0f00000000
def w35 : Nat := 0x555000005550
def w36 : Nat := 0xff00ff00ffffff00
def w37 : Nat := 0xfff0fff00000fff0
def w38 : Nat := 0xfffcfffccccccccc
def w39 : Nat := 0xaaa0aaa0aaa0aaa0
def w40 : Nat := 0xffffaaaaeeeeaaaa
def w41 : Nat := 0xa0a0aaaaa0a0aaaa
def w42 : Nat := 0xfff0aaa0fff0aaa0
def w43 : Nat := 0xffffaaaa00000000
def w44 : Nat := 0xfffaaaaafffaaaaa
def w45 : Nat := 0xffff0000f0f00000
def w46 : Nat := 0x88ff888888ff8888
def w47 : Nat := 0xfff0fff0fcf0fcf0
def w48 : Nat := 0xfff05550fff05550
def w49 : Nat := 0xffffaaaa
def w50 : Nat := 0xf0000ffff0000
def w51 : Nat := 0xffaaff00ffaaff00
def w52 : Nat := 0xfcfc0000fcfc0000
def w53 : Nat := 0xf8f8f8f8f8f8f8f8
def w54 : Nat := 0xa8a8a8a8a8a8a8a8
def w55 : Nat := 0xcccc0000cccc
def w56 : Nat := 0x33303330
def w57 : Nat := 0xf000f000f0f0f00
def w58 : Nat := 0xffff0000cccc
def w59 : Nat := 0xfff0ff00ffffff00
def w60 : Nat := 0xf0fff0fff0fcf0fc
def w61 : Nat := 0xf0f0f0f0c0c0c0c
def w62 : Nat := 0xffff00000000
def w63 : Nat := 0x2222222222222222
def w64 : Nat := 0xa0a00000a0a0000
def w65 : Nat := 0xcccc0000cccc0000
def w66 : Nat := 0xfffffafaf0f0f0f0
def w67 : Nat := 0xffffeeeecccccccc
def w68 : Nat := 0xfafaaaaaffffaaaa
def w69 : Nat := 0xffffffff33303330
def w70 : Nat := 0xf000f000c000c
def w71 : Nat := 0xcccccccc
def w72 : Nat := 0xf000f000f000f00
def w73 : Nat := 0xcfcfcfcfcccccccc
def w74 : Nat := 0xffffaaaaaaaaaaaa
def w75 : Nat := 0xaaaaaaaaffffaaaa
def w76 : Nat := 0xf5f50000f5f50000
def w77 : Nat := 0xf0000333f0000
def w78 : Nat := 0xffffaaaacccc8888
def w79 : Nat := 0xffff555055505550
def w80 : Nat := 0x55505550ffff5550
def w81 : Nat := 0xfff05550ccc04440
def w82 : Nat := 0xfff0ccc0ccc0ccc0
def w83 : Nat := 0xffffffff55505550
def w84 : Nat := 0xf0f0f0f0fffff0f0
def w85 : Nat := 0xff00ff00cc00cc00
def w86 : Nat := 0xcfcfcececfcfcece
def w87 : Nat := 0xcfcfcccc
def w88 : Nat := 0xf0f0ffff00000000
def w89 : Nat := 0xffffffffffff0000
def w90 : Nat := 0xffff8888ffff8888
def w91 : Nat := 0xff88ff88ff88ff88
def w92 : Nat := 0xffaa0000ffaa0000
def w93 : Nat := 0xa0a0a0a0a0a0a0a
def w94 : Nat := 0xfff0fffaccc0eeea
def w95 : Nat := 0xaaafaaaf00000000
def w96 : Nat := 0xfffff0f0ccccc0c0
def w97 : Nat := 0xffffffffcfcfcccc
def w98 : Nat := 0xccccffffcccccccc
def w99 : Nat := 0xfcfcffffcccccccc
def w100 : Nat := 0xf0f0a0a0f0f0a0a
def w101 : Nat := 0xfff0fff0
def w102 : Nat := 0xfffff0f0fffff0f0
def w103 : Nat := 0xffffffff0f0f0000
def w104 : Nat := 0x3333000033330000
def w105 : Nat := 0xaaaa2222aaaa2222
def w106 : Nat := 0x7777000077770000
def s0_T : Nat := 0x6666666666666666
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,4,s0_C.map (mkCut true s0_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w3,w4],[1,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := by decide +kernel
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x2828282828282828
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0xaaaaaaaaaaaaaaaa,3,[1,2]) := mkSlice (w := 1) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 4 := lowProjected (k := 3) s1_B s1_slice (by decide)
def s2_T : Nat := 0x6a6a6a6a6a6a6a6a
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0xcccccccccccccccc,3,[0,2]) := mkSlice (w := 2) s2_B s0_B s0_L rfl
theorem s2_L : LowN true s2_R s2_T 4 := lowProjected (k := 3) s2_B s2_slice (by decide)
def s3_T : Nat := 0x1e1e1e1e1e1e1e1e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_slice : SliceN true s3_R s3_T (0x5555555555555555,3,[1,2]) := mkSlice (w := 0) s3_B s0_B s0_L rfl
theorem s3_L : LowN true s3_R s3_T 4 := lowProjected (k := 3) s3_B s3_slice (by decide)
def s4_T : Nat := 0x1aea1aea1aea1aea
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := [(0x5555555555555555,4,[2,1,3]),(0x3333333333333333,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0,4,[0,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_Y : ∀ q ∈ s4_Z, SliceN true s4_R s4_T q := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s4_B s1_B s1_L rfl,mkSlice (w := 0) s4_B s2_B s2_L rfl,mkSlice (w := 4) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s4_t : Tabs := (3,8,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (3,2)) (RL (6,14))) (RN (RL (6,2)) (RL (12,13)))) (RN (RN (RL (5,13)) (RL (9,13))) (RN (RL (6,4)) (RL (12,14))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s4_D4 : BTree StP := BL []
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := levelEmpty
noncomputable def s4_G5x0 : List StP := [([w3,w4,w1,w5],[1,2,3,4,5,6,7,8,9,10,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G5x0_ok : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := by decide +kernel
noncomputable def s4_D5 : BTree StP := (BL s4_G5x0)
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_G5x0_ok)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 0 rfl
def s5_T : Nat := 0x1a1a1a1a1a1a1a1a
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x3333333333333333,3,[0,2]) := mkSlice (w := 0) s5_B s0_B s0_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0xacacacacacacacac
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_Y : ∀ q ∈ s6_Z, SliceN true s6_R s6_T q := by
  intro q h; cases h
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,4,s6_C.map (mkCut true s6_Z),(RN (RN (RL (2,0)) (RL (3,1))) (RN (RL (2,6)) (RL (5,1)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0 : List StP := [([w3,w4,w1],[1,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G2x0_ok : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := by decide +kernel
noncomputable def s6_D2 : BTree StP := (BL s6_G2x0)
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_G2x0_ok)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 0 rfl
def s7_T : Nat := 0x1ab01ab01ab01ab0
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := [(0x3333333333333333,4,[2,0,3]),(0xcccccccccccccccc,4,[0,2,3]),(0xff00ff00ff00ff00,4,[0,1,2]),(0xf0f0f0f0f0f0f0f0,3,[3,1,0]),(0x2222222222222222,3,[2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s7_B s2_B s2_L rfl,mkSlice (w := 2) s7_B s1_B s1_L rfl,mkSlice (w := 8) s7_B s5_B s5_L rfl,phaseSlice (w := 4) (flip := true) s6_B s6_L rfl,mkSlice (w := 1) s7_B s0_B s0_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s7_t : Tabs := (5,8,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (4,6)) (RL (9,8))) (RN (RL (7,3)) (RL (12,8)))) (RN (RN (RL (5,13)) (RL (11,3))) (RN (RL (7,6)) (RL (12,14))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D4 : BTree StP := BL []
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := levelEmpty
noncomputable def s7_G5x0 : List StP := [([w3,w4,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G5x0_ok : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := by decide +kernel
noncomputable def s7_D5 : BTree StP := (BL s7_G5x0)
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_G5x0_ok)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 0 rfl
def s8_T : Nat := 0x288028802880288
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3]) := mkSlice (w := 1) s8_B s5_B s5_L rfl
theorem s8_L : LowN true s8_R s8_T 5 := lowProjected (k := 4) s8_B s8_slice (by decide)
def s9_T : Nat := 0x256025602560256
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0x3333333333333333,4,[0,3,2]) := mkSlice (w := 0) s9_B s5_B s5_L rfl
theorem s9_L : LowN true s9_R s9_T 5 := lowProjected (k := 4) s9_B s9_slice (by decide)
def s10_T : Nat := 0x2e2e2e2e2e2e2e2e
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_Y : ∀ q ∈ s10_Z, SliceN true s10_R s10_T q := by
  intro q h; cases h
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,4,s10_C.map (mkCut true s10_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s10_D1 : BTree StP := BL []
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := levelEmpty
noncomputable def s10_G2x0 : List StP := [([w3,w4,w1],[1,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G2x0_ok : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := by decide +kernel
noncomputable def s10_D2 : BTree StP := (BL s10_G2x0)
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_G2x0_ok)
theorem s10_L : LowN true s10_R s10_T 3 := lowSearchT s10_B s10_I2 0 rfl
def s11_T : Nat := 0x38a038a038a038a
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[3,2,1]),(0xf0f0f0f0f0f0f0f,3,[0,3,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_Y : ∀ q ∈ s11_Z, SliceN true s11_R s11_T q := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s6_B s6_L rfl,mkSlice (w := 0) s11_B s10_B s10_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s11_t : Tabs := (2,11,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RL (8,10)) (RL (3,11))) (RL (8,0))) (RN (RN (RL (1,5)) (RL (7,15))) (RL (3,2)))) (RN (RN (RN (RL (1,0)) (RL (7,6))) (RL (8,12))) (RN (RL (7,5)) (RL (3,10))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0 : List StP := [([0xaa00aa00aa00aa,w4,w1,w5],[1,3,4,6,8]),([w3,w4,w19,w5],[1,2,5,7,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G3x0_ok : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := by decide +kernel
noncomputable def s11_D3 : BTree StP := (BL s11_G3x0)
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_G3x0_ok)
noncomputable def s11_G4x0 : List StP := [([w3,w4,w1,w5],[1,2,3,4,5,6,10,11,12,13,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G4x0_ok : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := by decide +kernel
noncomputable def s11_D4 : BTree StP := (BL s11_G4x0)
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_G4x0_ok)
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchT s11_B s11_I4 0 rfl
def s12_T : Nat := 0x25688cc025688cc
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,16,20),(3,2,10),(4,1,17)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := [(0xff00ff00ff00ff,6,[1,2,4,0]),(0xf0f0f0f0f0f0f0f,6,[0,3,1,4]),(0x3333333333333333,5,[4,0,3,2]),(0xff00ff00ff00ff00,5,[0,1,2,4]),(0xffff0000ffff0000,5,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0,5,[1,0,3,4]),(0xaa00aa00aa00aa,4,[1,2,4]),(0xc0c0c0c0c0c0c0c,3,[4,3,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_Y : ∀ q ∈ s12_Z, SliceN true s12_R s12_T q := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s12_B s4_B s4_L rfl,mkSlice (w := 0) s12_B s7_B s7_L rfl,mkSlice (w := 0) s12_B s8_B s8_L rfl,mkSlice (w := 8) s12_B s8_B s8_L rfl,mkSlice (w := 16) s12_B s9_B s9_L rfl,mkSlice (w := 4) s12_B s11_B s11_L rfl,mkSlice (w := 1) s12_B s5_B s5_L rfl,phaseSlice (w := 2) (flip := true) s6_B s6_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (2,[(0,0,3)]))) (RL (2,[(2,0,3)]))) (RN (RL (1,[(1,0,1)])) (RL (0,[(0,2,3),(1,0,1)])))) (RN (RN (RN (RL (7,[])) (RL (6,[(3,1,2)]))) (RL (0,[(0,1,2),(1,0,4)]))) (RN (RL (5,[(1,1,2)])) (RL (0,[(3,0,2)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (4,[(1,0,3)]))) (RL (4,[(1,1,2),(1,0,3)]))) (RN (RL (0,[(1,0,1)])) (RL (0,[(3,0,2),(0,2,3)])))) (RN (RN (RL (6,[])) (RL (0,[(0,2,3),(0,1,2)]))) (RN (RL (1,[(0,0,3)])) (RL (1,[(0,2,3)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (3,[(3,2,3)]))) (RL (3,[(1,1,2)]))) (RN (RL (0,[(3,1,2)])) (RL (0,[(0,2,3),(1,0,1),(0,2,5)])))) (RN (RN (RL (4,[])) (RL (0,[(0,1,2)]))) (RN (RL (0,[(0,2,3),(0,1,2),(1,0,5)])) (RL (0,[(3,1,2),(1,0,4)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (6,[(1,0,1)]))) (RL (0,[(3,0,1)]))) (RN (RL (4,[(1,1,2)])) (RL (0,[(1,0,1),(0,2,4)])))) (RN (RN (RL (3,[])) (RL (0,[(0,2,3)]))) (RN (RL (2,[(1,1,2)])) (RL (2,[(0,0,1)])))))))
def s12_t : Tabs := (37,38,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RN (RL (2,10)) (RL (18,0))) (RL (25,9))) (RN (RL (17,19)) (RL (15,31)))) (RN (RN (RN (RL (3,19)) (RL (20,5))) (RL (20,21))) (RN (RL (18,16)) (RL (3,0))))) (RN (RN (RN (RN (RL (11,10)) (RL (25,24))) (RL (17,16))) (RN (RL (7,5)) (RL (2,4)))) (RN (RN (RL (18,19)) (RL (11,27))) (RN (RL (11,9)) (RL (7,14)))))) (RN (RN (RN (RN (RN (RL (20,16)) (RL (22,23))) (RL (6,4))) (RN (RL (25,29)) (RL (20,0)))) (RN (RN (RN (RL (2,0)) (RL (25,27))) (RL (11,26))) (RN (RL (17,1)) (RL (3,23))))) (RN (RN (RN (RN (RL (20,28)) (RL (15,14))) (RL (18,26))) (RN (RL (17,21)) (RL (2,16)))) (RN (RN (RL (20,4)) (RL (15,13))) (RN (RL (17,24)) (RL (17,8))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0 : List StP := [([w14,w3,0xfcfcccccfcfccccc,w51],[1,3,5,6,9,32,52])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G3x0_ok : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := by decide +kernel
noncomputable def s12_D3 : BTree StP := (BL s12_G3x0)
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_G3x0_ok)
noncomputable def s12_G4x0 : List StP := [([w13,w3,w4,0xdddd0000dddd0000,w5],[1,2,3,7,13,14,15,20]),([w3,w4,w52,w24,w0],[1,2,3,4,5,6,7,12,14,16,28,59]),([w3,w4,w26,w24,w0],[2,5,6,7,9,12,13,26]),([w14,w3,w4,0xf0f00000f0f00000,w51],[1,2,3,5,6,9,12,32,61,0]),([w14,w3,w4,w52,w5],[1,2,3,6,7,12,14,15,17,20,43,52,64])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G4x0_ok : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := by decide +kernel
noncomputable def s12_D4 : BTree StP := (BL s12_G4x0)
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_G4x0_ok)
noncomputable def s12_G5x0 : List StP := [([w3,w4,0xdddd0000dddd0000,w1,w5,w0],[1,2,3,4,5,10,11,13,14,34,0]),([w13,w63,w3,w4,w5,w0],[1,2,3,4,5,6,7,9,10,13,19,26,29,44,48,72,0]),([w3,w4,w19,w24,w0],[1,2,3,4,5,6,7,8,11,12,14,16,27,47,49,51,54,56,57,58,0]),([w104,w3,w4,w1,w24,w0],[1,2,4,5,6,7,9,11,14,16,30,31,33,47,51]),([w13,w3,w4,w24,w0],[1,2,3,4,5,7,11,12,13,16,20,26,30,47,48,51,60,0]),([w14,w3,w4,w1,w51,w0],[1,2,3,4,8,9,12,16,17,18,22,41,45,0]),([w14,w3,w4,w19,w5,w0],[1,2,3,4,5,6,7,8,10,11,22,27,42,43,49,50,56,63,0]),([w104,w14,w3,w4,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,25,37,42,53,65]),([w3,w4,w52,w5,w0],[1,2,3,4,5,6,7,10,14,15,17,19,28,39,40,43,50,57,66,69,71,0]),([0x8888aaaa8888aaaa,w3,w4,w1,w5,w0],[1,2,3,4,6,8,21,23,24,35,39,40,41,46]),([w3,w4,w26,w5,w0],[1,2,3,4,6,8,10,13,21,23,38,39,40,43,55,68,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x0_ok : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := by decide +kernel
noncomputable def s12_D5 : BTree StP := (BL s12_G5x0)
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LL s12_B s12_W s12_I4 s12_G5x0_ok)
noncomputable def s12_G6x0 : List StP := [([w63,w3,w4,w1,w5,w0],[1,2,3,4,5,8,9,10,13,17,18,19,29,34,39,40,41,42,43,44,45,46,0]),([w3,w4,w1,w24,w0],[1,2,4,5,6,7,8,9,11,12,16,31,41,45,46,47,54,73,0]),([w14,w3,w4,w1,w5,w0],[1,2,3,4,5,7,8,9,10,15,18,22,36,39,40,41,42,43,44,45,46,53,62,70,0]),([w3,w4,w19,w5,w0],[1,2,3,4,5,6,8,10,17,18,19,24,39,40,42,49,50,74,0]),([w104,w3,w4,w1,w5,w0],[1,2,3,4,5,6,8,9,10,21,24,25,33,39,40,41,42,43,44,45,46,67,0]),([w13,w3,w4,w5,w0],[1,2,3,4,5,6,7,8,9,10,15,20,25,35,39,40,44,48,55,75,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G6x0_ok : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := by decide +kernel
noncomputable def s12_D6 : BTree StP := (BL s12_G6x0)
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LL s12_B s12_W s12_I5 s12_G6x0_ok)
noncomputable def s12_G7x0 : List StP := [([w3,w4,w1,w5,w0],[1,2,3,4,8,10,11,13,15,21,23,39,41,42,44,45,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G7x0_ok : K true s12_T s12_t 6 s12_D6 s12_G7x0 = true := by decide +kernel
noncomputable def s12_D7 : BTree StP := (BL s12_G7x0)
theorem s12_I7 : LevelNT true s12_T 7 s12_D7 := (LL s12_B s12_W s12_I6 s12_G7x0_ok)
theorem s12_L : LowN true s12_R s12_T 8 := lowSearchT s12_B s12_I7 0 rfl
def s13_T : Nat := 0x2c2c2c2c2c2c2c2c
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_slice : SliceN true s13_R s13_T (0xaaaaaaaaaaaaaaaa,3,[1,2]) := mkSlice (w := 1) s13_B s0_B s0_L rfl
theorem s13_L : LowN true s13_R s13_T 4 := lowProjected (k := 3) s13_B s13_slice (by decide)
def s14_T : Nat := 0xae00ae00ae00ae0
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := [(0x3333333333333333,4,[0,2,3]),(0xcccccccccccccccc,4,[0,2,3]),(0x2222222222222222,3,[2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_Y : ∀ q ∈ s14_Z, SliceN true s14_R s14_T q := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s14_B s1_B s1_L rfl,mkSlice (w := 2) s14_B s13_B s13_L rfl,mkSlice (w := 1) s14_B s0_B s0_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s14_t : Tabs := (3,12,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RL (5,4)) (RL (5,13))) (RL (9,1))) (RN (RN (RL (11,10)) (RL (11,3))) (RL (6,4)))) (RN (RN (RN (RL (6,2)) (RL (6,10))) (RL (9,13))) (RN (RN (RL (6,14)) (RL (9,15))) (RL (5,1))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
noncomputable def s14_G3x0 : List StP := [([0xaaa0aaa0aaa0aaa,w4,w1,w5],[1,2,3,4,5,8]),([w39,w4,w1,w5],[1,2,3,4,6,9]),([0xf000f000f000f0,w72,w3,w4],[1,2,3,5,8,10,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G3x0_ok : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := by decide +kernel
noncomputable def s14_D3 : BTree StP := (BL s14_G3x0)
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_G3x0_ok)
noncomputable def s14_G4x0 : List StP := [([w3,w4,0xf000f000f000f000,w1,w5],[1,2,3,4,5,6,7,8,10,11,13,14,15,0]),([w3,w4,w1,w5,w6],[1,2,3,4,5,6,7,9,10,12,13,14,15,0]),([0xf000f000f000f0,w3,w4,w1,w5],[1,2,3,4,5,6,7,11,12,13,14,0]),([w72,w3,w4,w1,w5],[1,2,3,4,5,6,7,8,9,13,14,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G4x0_ok : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := by decide +kernel
noncomputable def s14_D4 : BTree StP := (BL s14_G4x0)
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_G4x0_ok)
noncomputable def s14_G5x0 : List StP := [([w3,w4,w1,w5],[1,2,3,4,5,6,7,13,14,15,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x0_ok : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := by decide +kernel
noncomputable def s14_D5 : BTree StP := (BL s14_G5x0)
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_G5x0_ok)
theorem s14_L : LowN true s14_R s14_T 6 := lowSearchT s14_B s14_I5 0 rfl
def s15_T : Nat := 0x1af01af01af01af0
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := [(0x3333333333333333,4,[2,0,3]),(0xcccccccccccccccc,4,[0,2,3]),(0xff00ff00ff00ff00,4,[0,1,2]),(0x2222222222222222,3,[2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_Y : ∀ q ∈ s15_Z, SliceN true s15_R s15_T q := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s15_B s2_B s2_L rfl,mkSlice (w := 2) s15_B s13_B s13_L rfl,mkSlice (w := 8) s15_B s5_B s5_L rfl,mkSlice (w := 1) s15_B s0_B s0_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s15_t : Tabs := (4,7,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RL (6,2)) (RL (11,10))) (RN (RL (9,1)) (RL (12,14)))) (RN (RN (RL (6,14)) (RL (12,13))) (RL (9,13)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s15_D4 : BTree StP := BL []
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := levelEmpty
noncomputable def s15_G5x0 : List StP := [([w3,w4,w1,w5],[1,2,3,4,5,6,7,8,9,10,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G5x0_ok : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := by decide +kernel
noncomputable def s15_D5 : BTree StP := (BL s15_G5x0)
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_G5x0_ok)
theorem s15_L : LowN true s15_R s15_T 6 := lowSearchT s15_B s15_I5 0 rfl
def s16_T : Nat := 0x2fc02fc02fc02fc
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3]) := mkSlice (w := 1) s16_B s3_B s3_L rfl
theorem s16_L : LowN true s16_R s16_T 5 := lowProjected (k := 4) s16_B s16_slice (by decide)
def s17_T : Nat := 0x246024602460246
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0xf0f0f0f0f0f0f0f,4,[0,3,1]) := mkSlice (w := 0) s17_B s5_B s5_L rfl
theorem s17_L : LowN true s17_R s17_T 5 := lowProjected (k := 4) s17_B s17_slice (by decide)
def s18_T : Nat := 0xaea0aea0aea0aea
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0xcccccccccccccccc,3,[0,2,3]) := mkSlice (w := 2) s18_B s10_B s10_L rfl
theorem s18_L : LowN true s18_R s18_T 4 := lowProjected (k := 3) s18_B s18_slice (by decide)
def s19_T : Nat := 0x2fe02fe02fe02fe
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x3333333333333333,3,[0,2,3]) := mkSlice (w := 0) s19_B s10_B s10_L rfl
theorem s19_L : LowN true s19_R s19_T 4 := lowProjected (k := 3) s19_B s19_slice (by decide)
def s20_T : Nat := 0x246fcec0246fcec
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := [(0x3333333333333333,6,[0,3,2,4]),(0xff00ff00ff00ff,6,[1,2,0,4]),(0xf0f0f0f0f0f0f0f,6,[0,3,1,4]),(0xff00ff00ff00ff00,5,[0,1,2,4]),(0xffff0000ffff0000,5,[0,1,2,3]),(0x5555555555555555,4,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0,4,[1,0,3,4]),(0xaa00aa00aa00aa,4,[1,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_Y : ∀ q ∈ s20_Z, SliceN true s20_R s20_T q := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s20_B s14_B s14_L rfl,mkSlice (w := 0) s20_B s4_B s4_L rfl,mkSlice (w := 0) s20_B s15_B s15_L rfl,mkSlice (w := 8) s20_B s16_B s16_L rfl,mkSlice (w := 16) s20_B s17_B s17_L rfl,mkSlice (w := 0) s20_B s18_B s18_L rfl,mkSlice (w := 4) s20_B s19_B s19_L rfl,mkSlice (w := 1) s20_B s3_B s3_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (7,[])) (RL (0,[(1,0,1),(0,0,3)]))) (RN (RL (2,[])) (RL (6,[])))) (RN (RN (RL (5,[])) (RL (2,[(1,0,1)]))) (RL (4,[])))) (RN (RN (RN (RL (1,[])) (RL (0,[(0,0,3)]))) (RL (3,[]))) (RN (RN (RL (0,[])) (RL (2,[(1,0,1),(0,0,3)]))) (RL (0,[(1,0,1)])))))
def s20_t : Tabs := (13,20,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RN (RL (5,4)) (RL (5,28))) (RL (5,21))) (RN (RL (10,26)) (RL (25,27)))) (RN (RN (RN (RL (17,21)) (RL (18,19))) (RL (17,19))) (RN (RL (12,8)) (RL (5,1))))) (RN (RN (RN (RN (RL (6,4)) (RL (12,28))) (RL (17,16))) (RN (RL (12,4)) (RL (3,26)))) (RN (RN (RN (RL (18,26)) (RL (25,24))) (RL (17,24))) (RN (RL (3,19)) (RL (5,20)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s20_D4 : BTree StP := BL []
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := levelEmpty
noncomputable def s20_G5x0 : List StP := [([w14,w4,w1,w24,w0],[1,2,3,4,8,10,11,12,14,15,17,21,23,29,32])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G5x0_ok : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := by decide +kernel
noncomputable def s20_D5 : BTree StP := (BL s20_G5x0)
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LL s20_B s20_W s20_I4 s20_G5x0_ok)
noncomputable def s20_G6x0 : List StP := [([w3,w4,w1,w24,w0],[1,2,3,4,5,6,7,9,11,12,21,22,23,26,28,31,0]),([w14,w3,w4,w1,w5,w0],[1,2,3,4,5,6,7,8,10,13,16,18,21,22,23,24,25,26,27,30,33,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G6x0_ok : K true s20_T s20_t 5 s20_D5 s20_G6x0 = true := by decide +kernel
noncomputable def s20_D6 : BTree StP := (BL s20_G6x0)
theorem s20_I6 : LevelNT true s20_T 6 s20_D6 := (LL s20_B s20_W s20_I5 s20_G6x0_ok)
noncomputable def s20_G7x0 : List StP := [([w3,w4,w1,w5,w0],[1,2,3,4,5,6,7,9,13,19,20,21,22,24,25,27,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G7x0_ok : K true s20_T s20_t 6 s20_D6 s20_G7x0 = true := by decide +kernel
noncomputable def s20_D7 : BTree StP := (BL s20_G7x0)
theorem s20_I7 : LevelNT true s20_T 7 s20_D7 := (LL s20_B s20_W s20_I6 s20_G7x0_ok)
theorem s20_L : LowN true s20_R s20_T 8 := lowSearchT s20_B s20_I7 0 rfl
def s21_T : Nat := 0x388038803880388
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3]) := mkSlice (w := 1) s21_B s5_B s5_L rfl
theorem s21_L : LowN true s21_R s21_T 5 := lowProjected (k := 4) s21_B s21_slice (by decide)
def s22_T : Nat := 0x28a028a028a028a
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_slice : SliceN true s22_R s22_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1]) := phaseSlice (w := 1) (flip := true) s6_B s6_L rfl
theorem s22_L : LowN true s22_R s22_T 4 := lowProjected (k := 3) s22_B s22_slice (by decide)
def s23_T : Nat := 0xeee2eee2eee2eee2
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0xf0f0f0f0f0f0f0f,3,[3,0,1]) := mkSlice (w := 0) s23_B s6_B s6_L rfl
theorem s23_L : LowN true s23_R s23_T 4 := lowProjected (k := 3) s23_B s23_slice (by decide)
def s24_T : Nat := 0x257888802578888
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,16,24),(4,0,16)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := [(0xff00ff00ff00ff,6,[1,2,4,0]),(0xf0f0f0f0f0f0f0f,6,[0,3,4,1]),(0xf0f0f0f0f0f0f0f0,5,[1,0,3,4]),(0xff00ff00ff00ff00,5,[0,1,2,4]),(0x3333333333333333,4,[4,0,3,2]),(0xffff0000ffff0000,4,[3,0,1,2]),(0xaa00aa00aa00aa,4,[1,2,4]),(0xc0c0c0c0c0c0c0c,4,[0,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_Y : ∀ q ∈ s24_Z, SliceN true s24_R s24_T q := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s24_B s15_B s15_L rfl,mkSlice (w := 0) s24_B s7_B s7_L rfl,mkSlice (w := 4) s24_B s21_B s21_L rfl,mkSlice (w := 8) s24_B s8_B s8_L rfl,mkSlice (w := 0) s24_B s22_B s22_L rfl,phaseSlice (w := 16) (flip := true) s23_B s23_L rfl,mkSlice (w := 1) s24_B s5_B s5_L rfl,mkSlice (w := 2) s24_B s5_B s5_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(0,0,3),(0,0,2)]))) (RN (RL (1,[(0,0,3)])) (RL (1,[(1,0,2),(0,3,4)])))) (RN (RN (RL (7,[(3,1,2)])) (RL (0,[(2,0,2),(1,0,1),(0,3,5)]))) (RN (RL (3,[(1,1,2)])) (RL (1,[(2,0,2),(3,1,2)]))))) (RN (RN (RN (RL (4,[])) (RL (0,[(3,1,2),(3,0,3)]))) (RN (RL (2,[(1,1,2)])) (RL (1,[(1,0,1),(0,2,4)])))) (RN (RN (RL (0,[(3,1,2)])) (RL (0,[(0,0,2)]))) (RN (RL (0,[(3,1,2),(0,0,3)])) (RL (3,[(2,0,2)])))))) (RN (RN (RN (RN (RL (2,[])) (RL (1,[(3,1,2),(0,0,2)]))) (RN (RL (0,[(1,0,1),(0,3,4)])) (RL (1,[(3,1,2),(2,0,3)])))) (RN (RN (RL (1,[(3,1,2)])) (RL (0,[(2,0,2),(1,0,1)]))) (RN (RL (1,[(3,1,2),(0,0,3),(0,0,2)])) (RL (2,[(0,2,3)]))))) (RN (RN (RN (RL (3,[])) (RL (0,[(0,1,2)]))) (RN (RL (3,[(0,0,1),(0,0,3)])) (RL (1,[(0,0,2),(1,1,4)])))) (RN (RN (RL (5,[(1,2,3)])) (RL (0,[(2,0,2)]))) (RN (RL (0,[(0,1,2),(1,0,4)])) (RL (3,[(0,0,3)]))))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(3,1,2),(0,0,3)]))) (RN (RL (1,[(1,0,1)])) (RL (1,[(0,0,3),(1,1,4)])))) (RN (RN (RL (0,[(0,0,3),(1,0,1)])) (RL (0,[(1,0,1)]))) (RN (RL (7,[(1,0,1)])) (RL (2,[(3,0,1)]))))) (RN (RN (RN (RL (0,[])) (RL (0,[(3,1,3),(2,2,4)]))) (RN (RL (3,[(3,2,3)])) (RL (1,[(0,0,2)])))) (RN (RN (RL (2,[(3,2,3)])) (RL (0,[(3,0,1),(2,2,4)]))) (RN (RL (0,[(3,0,1)])) (RL (3,[(0,2,3)])))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(0,0,3),(0,1,2),(0,3,5)]))) (RN (RL (2,[(0,0,1)])) (RL (1,[(3,0,2),(0,0,3)])))) (RN (RN (RL (6,[(1,0,1)])) (RL (0,[(1,0,1),(0,2,4)]))) (RN (RL (6,[(0,1,2)])) (RL (3,[(2,0,1)]))))) (RN (RN (RN (RL (5,[])) (RL (0,[(0,1,2),(0,3,4)]))) (RN (RL (3,[(0,0,1)])) (RL (1,[(2,0,2)])))) (RN (RN (RL (6,[(3,1,2)])) (RL (0,[(3,1,2),(2,3,4)]))) (RN (RL (0,[(3,1,2),(0,3,4)])) (RL (6,[(0,1,2),(1,0,3)]))))))))
def s24_t : Tabs := (64,59,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RN (RN (RN (RL (17,21)) (RL (22,6))) (RN (RL (20,0)) (RL (20,1)))) (RN (RN (RL (3,5)) (RL (3,8))) (RN (RL (25,0)) (RL (16,8))))) (RN (RN (RN (RL (16,0)) (RL (15,10))) (RN (RL (18,2)) (RL (7,12)))) (RN (RN (RL (25,1)) (RL (11,28))) (RL (3,31))))) (RN (RN (RN (RN (RL (16,24)) (RL (25,26))) (RN (RL (11,10)) (RL (3,0)))) (RN (RN (RL (3,19)) (RL (18,0))) (RN (RL (11,13)) (RL (18,26))))) (RN (RN (RN (RL (22,30)) (RL (25,19))) (RN (RL (20,4)) (RL (7,29)))) (RN (RN (RL (18,19)) (RL (16,2))) (RL (18,21)))))) (RN (RN (RN (RN (RN (RL (25,24)) (RL (7,21))) (RN (RL (25,9)) (RL (20,19)))) (RN (RN (RL (20,21)) (RL (16,1))) (RN (RL (3,27)) (RL (17,1))))) (RN (RN (RN (RL (3,2)) (RL (15,14))) (RN (RL (7,6)) (RL (7,13)))) (RN (RN (RL (11,27)) (RL (15,12))) (RL (11,26))))) (RN (RN (RN (RN (RL (17,19)) (RL (7,14))) (RN (RL (7,23)) (RL (3,10)))) (RN (RN (RL (11,9)) (RL (11,23))) (RL (25,27)))) (RN (RN (RN (RL (25,29)) (RL (3,4))) (RN (RL (15,31)) (RL (15,28)))) (RN (RN (RL (7,5)) (RL (17,0))) (RL (22,23))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s24_D1 : BTree StP := BL []
theorem s24_I1 : LevelNT true s24_T 1 s24_D1 := levelEmpty
noncomputable def s24_G2x0 : List StP := [([w46,w14,w19],[5,6,11,25]),([w46,w14,w53],[5,11,25,40])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G2x0_ok : K true s24_T s24_t 1 s24_D1 s24_G2x0 = true := by decide +kernel
noncomputable def s24_D2 : BTree StP := (BL s24_G2x0)
theorem s24_I2 : LevelNT true s24_T 2 s24_D2 := (LL s24_B s24_W s24_I1 s24_G2x0_ok)
noncomputable def s24_G3x0 : List StP := [([w16,w15,w14,w19],[5,6,21,25,26,31,51,0]),([w46,w14,w4,w1],[1,4,5,20,22,25,0]),([w46,w3,w19,w0],[2,3,9,11,13,31,0]),([w3,0xf8f80000f8f80000,w5,w90],[2,5,11,12,14,17,50]),([w16,w15,w14,w53],[1,5,6,10,17,25,26,40,0]),([w46,w3,w53,w0],[1,2,3,9,11,13,50,0]),([w64,w15,w51,w0],[4,5,6,14,44,95]),([w16,w64,w15,w14],[1,4,6,8,25,29,31]),([w16,w13,w15,w14],[1,2,3,4,6,10,17]),([w15,w46,w14,w1],[1,4,6,8,10,11,25,0]),([0xf5000000f50000,w3,0xfdfdccccfdfdcccc,w0],[1,2,4,6,9,20,31]),([w3,w19,0xffaa3322ffaa3322,w0],[2,3,5,6,9,21]),([0x202aaaa0202aaaa,w4,w24,w0],[3,4,6,13,15,21,41]),([w16,w41,w14,w4],[1,4,6,9,15,25]),([w16,w54,w14,w4],[1,5,6,9,21,25,26,78]),([w55,0x5757000057570000,w3,w5],[2,6,9,13,14,21,57]),([w54,w105,w5,w0],[2,5,6,8,9,18])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G3x0_ok : K true s24_T s24_t 2 s24_D2 s24_G3x0 = true := by decide +kernel
noncomputable def s24_D3 : BTree StP := (BL s24_G3x0)
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := (LL s24_B s24_W s24_I2 s24_G3x0_ok)
noncomputable def s24_G4x0 : List StP := [([w15,w14,w19,w5,w0],[1,2,3,4,5,6,8,11,21,30,31,52,60,0]),([w16,w15,w14,w4,w1],[1,4,6,10,21,22,23,26,86,0]),([w15,w3,w52,w5,w0],[1,2,3,5,6,8,9,11,12,18,31,74,108]),([w16,w15,w3,w19,w0],[2,3,4,5,6,9,13,26,31,59,0]),([0x8f8f88888f8f8888,w3,w4,w5,w0],[1,2,3,4,7,9,10,14,15,17]),([w46,w3,w4,w1,w0],[1,2,3,4,7,13,20,32,0]),([w15,w14,w53,w5,w0],[1,2,3,5,6,7,9,10,11,17,27,45,60,0]),([w15,w3,0xf8f80000f8f80000,w5,w0],[1,2,3,5,6,8,9,10,11,12,18,60,0]),([w16,w15,w3,w53,w0],[2,3,4,5,7,9,10,13,26,40,0]),([w15,w14,w1,w91,w0],[1,2,3,5,6,8,10,11,17,39,53,82]),([w15,w3,w1,0xff880000ff880000,w0],[1,2,6,8,10,11,16,23,39,58]),([w15,w14,w1,w51,w0],[1,2,3,4,5,7,10,14,17,22,61,0]),([w16,w15,w14,w1,w0],[1,2,3,4,5,8,10,22,25,86,0]),([w16,w15,w14,w1],[1,4,5,7,8,10,22,26,61,82,86,0]),([w15,0x8f8f88888f8f8888,w3,w5,w0],[1,2,4,8,9,10,11,14,15,17,28]),([w15,w46,w3,w1,w0],[1,2,4,8,10,12,13,15,20,0]),([w3,w76,0xfdfdccccfdfdcccc,w5,w0],[1,3,4,6,10,11,12,18,19,20,111,123,0]),([w3,w4,0xcece0a0acece0a0a,w5,w0],[1,2,5,8,10,12,14,16,37]),([0xa0acece0a0acece,w3,w4,w5,w0],[1,4,5,8,9,10,12,14,19]),([w3,w4,w52,w24,w0],[1,2,3,5,6,7,9,11,13,19,47,90,0]),([w3,w4,w19,w92,w0],[2,3,4,5,6,7,11,21]),([0xa8a80000a8a80000,w3,w4,w5,w0],[1,2,6,8,9,10,11,12,18,21,63]),([w54,w14,w4,w5,w0],[1,2,3,5,7,9,11,19,21,35,78,0]),([w16,w14,w3,w4,w19],[1,2,4,5,6,7,9,13,14,42,69,0]),([w3,w4,0xfcfc5454fcfc5454,w5,w0],[1,2,3,4,7,15,18,21,63]),([w17,w16,w3,w4,w19],[2,4,5,6,7,10,11,13,14,15]),([w54,w3,w4,0xffa8ffa8ffa8ffa8,w0],[1,2,3,5,7,8,9,11,12,19,78,85]),([0x5757000057570000,w3,w4,w5,w0],[1,2,4,5,6,8,9,11,12,14,0]),([w16,w54,w3,w4,w0],[1,2,3,4,5,6,7,8,9,13,14,68,71,0]),([0x202aaaa0202aaaa,w3,w4,w5,w0],[1,2,3,7,8,9,10,15,18,21,60,0]),([w16,w3,w4,w52,w0],[1,2,3,5,6,7,9,13,14,15,74,90]),([w16,w13,w3,w65,w4],[1,2,3,4,7,9,10,14,15,68,105])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G4x0_ok : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := by decide +kernel
noncomputable def s24_G4x1 : List StP := [([w3,w53,w5,w0,w90],[1,2,5,8,9,10,11,14,27,45,60,0]),([w15,w3,0xf0f00000f0f00000,w91,w0],[1,2,3,5,8,9,10,11,12,17,41,109]),([w13,w15,w3,w91,w0],[1,2,3,5,8,9,10,12,17,20,39,41]),([w15,w14,w1,w5,w90],[1,2,3,4,5,6,8,10,17,18,56,82]),([w106,w15,w14,w1,w5],[1,2,3,4,5,6,8,10,11,17,46,82]),([w64,w15,w14,w5,w0],[1,2,3,4,5,8,10,12,20,87,0]),([w13,w15,w14,w5,w0],[1,2,3,4,5,7,10,12,17,20,0]),([w16,w13,w15,w3,w0],[1,2,3,4,6,8,9,10,17,26,29,0]),([w16,w13,w63,w3,w0],[1,2,3,4,6,8,9,15,17,26]),([0x808cccc0808cccc,w3,w76,w5,w0],[1,4,5,6,8,10,11,12,18,19,60]),([0xf5000000f50000,w3,w4,w76,w0],[1,3,4,6,7,8,9,10,29,118,0]),([w16,w3,w4,w76,w0],[1,4,6,8,9,10,11,29,68]),([w55,w3,w19,w24,w0],[2,3,6,7,9,11,12,13,19,23,0]),([0x2222aaaa2222aaaa,w4,w1,w24,w0],[2,3,6,7,12,13,16,21,23,36]),([w3,w4,w1,0xffaa3322ffaa3322,w0],[1,2,3,4,7,11,21,22,23,0]),([w13,w3,w4,w92,w0],[2,3,4,5,6,7,9,20]),([0xf0a00000f0a0000,w3,w4,w92,w0],[2,3,4,6,9,20,121]),([w41,w14,w4,w5,w0],[1,2,3,4,5,12,15,19,20,0]),([w64,w3,w4,w51,w0],[2,4,5,6,9,14,19,44,99,0]),([w16,w64,w14,w3,w4],[1,4,5,6,8,9,10,13,29,42,91,0]),([w16,w13,w14,w3,w4],[1,2,3,4,6,7,9,13,29,49,72,0]),([w55,w54,w3,w5,w0],[1,2,3,5,6,8,9,11,12,18,27,100,0]),([w105,w3,w19,w5,w0],[1,2,3,6,8,9,12,18,19,21,27,0]),([w41,w3,w4,0xffa0ffaaffa0ffaa,w0],[1,2,4,5,9,15,19,20]),([w16,w41,w3,w4,w0],[1,2,4,5,6,8,9,13,15,29,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G4x1_ok : K true s24_T s24_t 3 s24_D3 s24_G4x1 = true := by decide +kernel
noncomputable def s24_D4 : BTree StP := (BN (BL s24_G4x0) (BL s24_G4x1))
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LN (LL s24_B s24_W s24_I3 s24_G4x0_ok) (LL s24_B s24_W s24_I3 s24_G4x1_ok))
noncomputable def s24_G5x0 : List StP := [([w15,w14,w4,w1,w5,w0],[1,2,3,4,6,7,10,11,21,23,30,35,38,60,67,92,0]),([w15,w3,w19,w5,w0],[1,2,3,4,5,6,7,8,9,10,14,27,60,64,69,71,74,76,0]),([w16,w15,w3,w4,w1,w0],[1,2,3,4,5,6,7,10,13,24,35,66,68,70,73,93,0]),([w15,w3,w53,w5,w0],[1,2,3,4,5,7,8,9,10,14,22,27,60,64,71,76,79,0]),([w15,w3,w1,w91,w0],[1,2,3,4,7,8,10,11,19,23,39,54,61,64,83,0]),([w15,w14,w1,w5,w0],[1,2,3,4,5,7,8,10,11,23,46,60,61,92,0]),([w16,w15,w3,w1,w0],[1,2,3,4,5,6,7,8,10,13,16,24,61,68,83,93,0]),([w16,w63,w3,w1,w0],[1,2,3,4,5,7,8,13,15,16,22,24,61,68,110,119,0]),([w16,w93,w3,w4,w0],[1,2,3,4,5,7,8,10,13,16,22,24,61,68,70,73,0]),([w3,w4,w19,w24,w0],[1,2,3,4,5,6,7,9,11,19,69,71,77,80,84,85,89,0]),([w3,w4,w1,w92,w0],[1,2,3,4,5,7,11,16,22,33,61,65,66,112,0]),([w14,w3,w4,w1,w51,w0],[1,2,3,4,5,6,7,12,14,16,30,33,38,61,65,114,0]),([w14,w3,w4,w19,w5,w0],[1,2,3,4,5,6,7,9,11,19,21,30,60,62,64,69,84,0]),([w16,w14,w3,w4,w1,w0],[1,2,3,4,5,6,7,13,16,22,30,61,65,66,67,70,73,94,0]),([w16,w14,w3,w4,w1],[1,2,3,4,6,7,8,13,16,22,24,42,61,65,67,94,122,0]),([w17,w3,w4,w19,w5,w0],[1,2,3,4,5,6,7,9,11,15,21,48,60,62,64,69,84,0]),([w17,w16,w3,w4,w1],[1,2,3,4,6,7,8,10,11,13,15,16,24,61,67,116,0]),([w54,w3,w4,w5,w0],[1,2,3,4,5,6,7,8,9,11,18,27,60,62,63,71,76,78,0]),([w3,w4,w52,w5,w0],[1,2,3,5,6,7,8,9,11,12,15,18,47,60,62,63,74,103,0]),([w16,w3,w4,w19,w0],[1,2,3,4,5,6,7,8,9,13,14,15,68,69,70,71,73,74,84,89,0]),([w13,w3,w65,w4,w5,w0],[1,3,4,5,7,9,10,15,17,19,20,34,60,62,63,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G5x0_ok : K true s24_T s24_t 4 s24_D4 s24_G5x0 = true := by decide +kernel
noncomputable def s24_G5x1 : List StP := [([w106,w3,w4,w1,w5,w0],[1,2,3,4,5,8,11,12,16,22,24,62,63,64,65,66]),([w13,w15,w3,w4,w5,w0],[1,2,3,4,5,6,7,10,17,20,24,35,60,62,72,81,0]),([w15,w3,w1,w5,w0,w90],[1,2,3,4,5,8,10,11,12,15,24,28,34,60,61,79,83,0]),([w106,w15,w3,w1,w5,w0],[1,2,3,4,5,6,8,10,11,12,16,24,60,61,64,79,83,0]),([w13,w15,w3,w5,w0],[1,2,3,4,5,6,7,8,10,12,17,24,60,75,79,88,0]),([w13,w63,w3,w5,w0],[1,2,3,4,5,7,8,12,15,17,19,24,60,75,88,96,117,0]),([w3,w4,w76,w5,w0],[1,3,4,5,7,8,10,11,12,18,19,60,62,63,87,97,0]),([w93,w3,w65,w4,w5,w0],[1,2,3,4,5,7,8,10,11,12,16,18,32,34,37,62,0]),([w55,w93,w3,w4,w5,w0],[1,2,3,4,5,7,8,10,11,12,18,22,37,43,60,61,62,120,0]),([w3,w65,w4,w1,w24,w0],[1,2,3,4,6,7,9,11,12,13,23,34,36,61,77,80,0]),([w55,w3,w4,w1,w24,w0],[1,2,3,4,6,7,11,12,13,23,36,43,66,77,80,0]),([w13,w3,w4,w24,w0],[1,2,3,4,5,6,7,9,17,19,20,72,75,77,80,81,85,98,0]),([w64,w14,w3,w4,w5,w0],[1,3,4,5,6,8,10,12,19,20,30,63,87,91,0]),([w13,w14,w3,w4,w5,w0],[1,2,3,4,5,6,7,9,17,19,20,49,62,63,72,81,0]),([w55,w3,w19,w5,w0],[1,2,3,6,7,8,9,11,12,18,23,27,60,64,74,102,0]),([0x2222aaaa2222aaaa,w3,w4,w1,w5,w0],[1,2,3,4,8,12,15,16,18,32,33,61,62,63,64,65,66,0]),([w16,w3,w65,w4,w1,w0],[1,3,4,5,6,7,9,10,12,13,14,15,55,70,73,0]),([w105,w3,w4,w1,w5,w0],[1,2,3,4,6,7,12,18,33,38,61,62,63,64,65,66,0]),([w41,w3,w4,w5,w0],[1,2,3,4,5,6,7,8,12,15,24,60,62,63,75,107,0]),([w16,w13,w3,w4,w0],[1,2,3,4,6,7,8,9,13,17,24,32,67,68,70,72,73,75,81,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G5x1_ok : K true s24_T s24_t 4 s24_D4 s24_G5x1 = true := by decide +kernel
noncomputable def s24_D5 : BTree StP := (BN (BL s24_G5x0) (BL s24_G5x1))
theorem s24_I5 : LevelNT true s24_T 5 s24_D5 := (LN (LL s24_B s24_W s24_I4 s24_G5x0_ok) (LL s24_B s24_W s24_I4 s24_G5x1_ok))
noncomputable def s24_G6x0 : List StP := [([w15,w3,w4,w1,w5,w0],[1,2,3,4,6,7,8,10,14,23,35,60,61,62,63,64,65,66,67,76,0]),([w15,w3,w1,w5,w0],[1,2,3,6,7,8,10,14,16,23,28,60,61,64,76,0]),([w63,w3,w1,w5,w0],[1,2,3,7,8,16,18,19,23,28,32,60,61,0]),([w93,w3,w4,w5,w0],[1,2,3,5,7,8,10,14,16,28,37,60,61,62,63,0]),([w3,w4,w1,w24,w0],[1,2,3,4,5,6,7,16,20,36,61,65,66,77,85,0]),([w14,w3,w4,w1,w5,w0],[1,2,3,5,6,7,8,11,16,28,30,33,38,60,61,62,63,64,65,66,67,113,0]),([w17,w3,w4,w1,w5,w0],[1,2,3,5,6,7,8,11,16,28,32,33,48,60,61,62,63,64,65,66,67,115,0]),([w3,w4,w19,w5,w0],[1,2,3,4,5,6,7,8,9,14,27,60,62,63,64,69,71,101,0]),([w3,w65,w4,w1,w5,w0],[1,2,3,4,7,8,11,12,15,16,18,22,23,34,60,61,62,63,64,65,66,67,104,0]),([w55,w3,w4,w1,w5,w0],[1,2,3,4,7,8,11,12,18,22,23,28,43,60,61,62,63,64,65,66,67,106,0]),([w13,w3,w4,w5,w0],[1,2,3,4,5,6,7,8,12,17,24,60,62,63,67,72,75,0]),([w16,w3,w4,w1,w0],[1,2,3,4,5,6,7,8,13,16,24,32,61,65,66,67,68,70,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G6x0_ok : K true s24_T s24_t 5 s24_D5 s24_G6x0 = true := by decide +kernel
noncomputable def s24_D6 : BTree StP := (BL s24_G6x0)
theorem s24_I6 : LevelNT true s24_T 6 s24_D6 := (LL s24_B s24_W s24_I5 s24_G6x0_ok)
noncomputable def s24_G7x0 : List StP := [([w3,w4,w1,w5,w0],[1,2,3,7,8,14,16,22,23,28,60,61,63,65,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G7x0_ok : K true s24_T s24_t 6 s24_D6 s24_G7x0 = true := by decide +kernel
noncomputable def s24_D7 : BTree StP := (BL s24_G7x0)
theorem s24_I7 : LevelNT true s24_T 7 s24_D7 := (LL s24_B s24_W s24_I6 s24_G7x0_ok)
theorem s24_L : LowN true s24_R s24_T 8 := lowSearchT s24_B s24_I7 0 rfl
def s25_T : Nat := 0xea0a0000ea0a0
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,17,25),(4,1,17)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0xff00ff00ff00ff,6,[0,1,4,2]) := mkSlice (w := 0) s25_B s14_B s14_L rfl
theorem s25_L : LowN true s25_R s25_T 7 := lowProjected (k := 6) s25_B s25_slice (by decide)
def s26_T : Nat := 0x8202800082028
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11),(4,5,21)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4]) := mkSlice (w := 1) s26_B s17_B s17_L rfl
theorem s26_L : LowN true s26_R s26_T 6 := lowProjected (k := 5) s26_B s26_slice (by decide)
def s27_T : Nat := 0x8333800083338
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4]) := mkSlice (w := 1) s27_B s9_B s9_L rfl
theorem s27_L : LowN true s27_R s27_T 6 := lowProjected (k := 5) s27_B s27_slice (by decide)
def s28_T : Nat := 0x8333a0008333a
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,1,17)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_slice : SliceN true s28_R s28_T (0xf0f0f0f0f0f0f0f,5,[0,1,4,3]) := mkSlice (w := 0) s28_B s11_B s11_L rfl
theorem s28_L : LowN true s28_R s28_T 6 := lowProjected (k := 5) s28_B s28_slice (by decide)
def s29_T : Nat := 0xea0aa000ea0aa
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,9,13),(3,1,9),(4,2,18)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0xcccccccccccccccc,5,[0,2,3,4]) := mkSlice (w := 2) s29_B s11_B s11_L rfl
theorem s29_L : LowN true s29_R s29_T 6 := lowProjected (k := 5) s29_B s29_slice (by decide)
def stop_T : Nat := 0xf555030305450
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10),(4,5,21),(5,8,40)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
def stop_Z : List SliceD := [(0x3333333333333333,8,[4,2,3,0,5]),(0x5555555555555555,8,[5,2,3,1,4]),(0xff00ff00ff00ff,8,[4,5,1,0,2]),(0xf0f0f0f0f0f0f0f,7,[5,1,4,0,3]),(0xaaaaaaaaaaaaaaaa,6,[4,2,5,1,3]),(0xcccccccccccccccc,6,[5,4,2,3,0]),(0xff00ff00ff00ff00,6,[2,4,1,5,0]),(0xffffffff,6,[2,3,4,0,1]),(0x5555000055550000,5,[2,5,1,3]),(0x3333333300000000,5,[4,2,3,0]),(0xf000f000f000f0,4,[0,4,1,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s12_B s12_L rfl,mkSlice (w := 0) stop_B s20_B s20_L rfl,mkSlice (w := 0) stop_B s24_B s24_L rfl,mkSlice (w := 0) stop_B s25_B s25_L rfl,mkSlice (w := 1) stop_B s26_B s26_L rfl,mkSlice (w := 2) stop_B s27_B s27_L rfl,mkSlice (w := 8) stop_B s28_B s28_L rfl,mkSlice (w := 0) stop_B s29_B s29_L rfl,mkSlice (w := 16) stop_B s17_B s17_L rfl,mkSlice (w := 32) stop_B s9_B s9_L rfl,phaseSlice (w := 4) (flip := true) s23_B s23_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (1,[(1,1,2),(3,3,5),(1,0,1)]))) (RL (0,[(1,0,3),(3,1,2)]))) (RN (RN (RL (1,[(1,0,3),(0,1,4)])) (RL (2,[(3,0,4),(0,0,1)]))) (RL (0,[(1,0,3),(3,0,4)])))) (RN (RN (RN (RL (7,[(1,0,1),(0,4,5)])) (RL (2,[(1,0,3),(1,1,4)]))) (RL (2,[(1,0,3),(0,4,5)]))) (RN (RN (RL (3,[(1,0,1),(3,2,5)])) (RL (3,[(3,3,4),(0,2,4)]))) (RL (0,[(1,0,4),(3,1,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (1,[(0,0,1),(0,4,5)]))) (RL (0,[(1,1,2)]))) (RN (RN (RL (0,[(1,1,2),(2,0,4)])) (RL (2,[(2,0,1),(2,1,4)]))) (RL (0,[(3,0,1),(2,4,5)])))) (RN (RN (RN (RL (7,[(1,0,1),(3,3,5)])) (RL (2,[(1,0,4),(1,1,2)]))) (RL (3,[(3,3,4),(1,0,1),(0,4,6)]))) (RN (RN (RL (1,[(1,0,1),(2,4,5)])) (RL (5,[(0,0,1),(1,1,4)]))) (RL (1,[(1,1,2),(1,0,3),(0,4,6)])))))) (RN (RN (RN (RN (RN (RL (3,[(1,2,3),(1,0,1)])) (RL (1,[(1,1,2),(0,0,4),(1,3,6)]))) (RL (0,[(0,0,4),(0,2,4),(1,1,6)]))) (RN (RN (RL (6,[(1,2,3),(1,0,3)])) (RL (2,[(1,1,4)]))) (RL (0,[(1,0,3),(3,4,5)])))) (RN (RN (RN (RL (3,[(1,0,1)])) (RL (2,[(1,1,2),(0,4,5),(1,1,4)]))) (RL (2,[(3,3,4),(0,1,4)]))) (RN (RN (RL (0,[(1,0,1)])) (RL (3,[(0,0,4)]))) (RL (1,[(1,1,2),(1,0,1),(3,0,4)]))))) (RN (RN (RN (RN (RL (7,[(1,2,3)])) (RL (1,[(3,0,4),(2,0,1)]))) (RL (1,[(1,0,3),(3,4,5),(1,1,2)]))) (RN (RN (RL (2,[(3,3,4),(1,1,2),(2,1,4)])) (RL (3,[(1,2,3),(1,1,2)]))) (RL (0,[(1,1,2),(0,0,4),(1,1,4)])))) (RN (RN (RN (RL (1,[(3,1,4),(1,3,5)])) (RL (2,[(2,0,1),(3,2,5)]))) (RL (5,[(3,0,1),(1,2,3)]))) (RN (RN (RL (2,[(1,1,4),(1,1,2),(2,4,6)])) (RL (8,[(2,1,3),(1,1,2)]))) (RL (1,[(2,0,1),(1,0,3),(0,4,6)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(1,1,2),(0,0,4),(1,3,6),(1,0,1)]))) (RL (0,[(2,0,1),(3,0,3)]))) (RN (RN (RL (3,[(1,0,1),(3,4,5)])) (RL (2,[(1,0,4)]))) (RL (0,[(1,0,3),(3,1,5)])))) (RN (RN (RN (RL (0,[(1,0,3),(1,1,4),(0,0,6)])) (RL (2,[(1,0,3),(0,1,5)]))) (RL (2,[(1,1,2),(1,1,4),(0,0,6)]))) (RN (RN (RL (0,[(1,0,3),(3,2,4)])) (RL (3,[(0,2,4),(1,3,5)]))) (RL (0,[(3,1,4),(2,0,5)]))))) (RN (RN (RN (RN (RL (10,[(1,2,3)])) (RL (1,[(1,0,1),(0,4,5)]))) (RL (1,[(1,0,1)]))) (RN (RN (RL (1,[(1,0,3),(0,0,4)])) (RL (2,[(3,0,1)]))) (RL (0,[(0,2,4),(0,0,4),(3,0,3)])))) (RN (RN (RN (RL (0,[(1,1,2),(0,0,4)])) (RL (2,[(2,1,4),(2,0,5),(1,1,2),(0,0,7)]))) (RL (3,[(2,0,2)]))) (RN (RN (RL (2,[(1,1,2),(0,0,5),(1,0,3)])) (RL (5,[(3,0,1)]))) (RL (1,[(1,0,1),(0,4,5),(1,0,3)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (1,[(2,0,4),(1,3,5),(1,1,2)]))) (RL (0,[(0,0,1),(2,4,5)]))) (RN (RN (RL (0,[(1,0,3),(2,0,4)])) (RL (2,[(2,1,4),(1,2,5)]))) (RL (0,[(0,2,4),(1,1,5),(2,0,4)])))) (RN (RN (RN (RL (2,[(1,0,3),(1,1,2),(2,0,1)])) (RL (2,[(3,0,3),(1,1,2),(0,4,6)]))) (RL (2,[(1,0,1)]))) (RN (RN (RL (0,[(1,1,2),(1,0,4)])) (RL (3,[(3,0,2),(1,4,5)]))) (RL (1,[(2,0,1),(0,0,4)]))))) (RN (RN (RN (RN (RL (4,[(1,1,4)])) (RL (2,[(1,0,3)]))) (RL (1,[(1,1,2),(1,4,5)]))) (RN (RN (RL (3,[(3,1,4),(1,2,3)])) (RL (3,[(3,0,2),(1,4,5),(1,0,1)]))) (RL (0,[(1,1,2),(3,4,5)])))) (RN (RN (RN (RL (0,[(1,1,2),(3,0,3)])) (RL (2,[(3,3,4),(0,0,1)]))) (RL (9,[(3,1,2)]))) (RN (RL (3,[(0,0,2),(1,1,5)])) (RL (1,[(0,0,4),(1,1,5),(1,0,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[(1,1,2),(1,0,3),(1,0,1)])) (RL (1,[(1,1,2),(0,0,5),(1,0,1)]))) (RL (0,[(1,0,3),(0,1,4)]))) (RN (RN (RL (2,[(1,0,3),(2,0,1)])) (RL (2,[(0,1,4)]))) (RL (0,[(1,1,2),(1,0,3),(1,1,4)])))) (RN (RN (RN (RL (5,[(1,1,4)])) (RL (2,[(2,1,4),(1,2,5),(1,0,3)]))) (RL (2,[(3,3,4),(1,1,2),(0,4,6),(1,1,4)]))) (RN (RN (RL (0,[(1,0,3),(1,1,4)])) (RL (3,[(3,1,4),(1,0,5)]))) (RL (0,[(2,0,4),(1,3,5),(3,1,2)]))))) (RN (RN (RN (RN (RL (0,[(1,0,3)])) (RL (1,[(0,0,4),(1,0,1)]))) (RL (1,[(1,1,2),(3,0,4)]))) (RN (RN (RL (0,[(0,0,4),(1,3,5)])) (RL (2,[(0,0,1)]))) (RL (0,[(3,2,4)])))) (RN (RN (RN (RL (0,[(1,1,2),(3,3,5)])) (RL (2,[(1,1,2),(2,0,4)]))) (RL (3,[(3,2,3),(1,0,1),(0,4,6)]))) (RN (RN (RL (2,[(1,0,3),(1,1,2),(1,1,4)])) (RL (5,[(1,2,3),(3,4,5)]))) (RL (1,[(1,0,3),(3,1,4)])))))) (RN (RN (RN (RN (RN (RL (6,[(1,1,4),(1,2,3)])) (RL (1,[(1,1,2),(1,0,4)]))) (RL (0,[(2,0,1)]))) (RN (RN (RL (0,[(1,0,3),(0,2,4),(1,1,6)])) (RL (2,[(0,0,1),(1,1,4)]))) (RL (0,[(3,0,3),(0,2,4),(1,1,6)])))) (RN (RN (RN (RL (0,[(2,0,1),(1,3,5)])) (RL (2,[(0,3,4),(1,1,2),(0,4,6)]))) (RL (2,[(2,0,1),(2,4,5)]))) (RN (RN (RL (0,[(3,1,4)])) (RL (3,[(3,0,2),(2,4,5)]))) (RL (1,[(1,0,1),(3,0,4)]))))) (RN (RN (RN (RN (RL (5,[(1,2,3)])) (RL (1,[(3,0,4),(1,1,5)]))) (RL (1,[(1,1,3),(1,1,2)]))) (RN (RN (RL (2,[(3,2,4),(1,1,5)])) (RL (3,[(1,0,1),(0,4,5),(3,0,2)]))) (RL (0,[(1,1,2),(0,0,5)])))) (RN (RN (RN (RL (5,[(1,2,3),(1,0,2)])) (RL (2,[(1,1,2),(0,0,5)]))) (RL (6,[(3,1,4)]))) (RN (RN (RL (2,[(1,1,2),(0,4,5)])) (RL (8,[(2,1,3)]))) (RL (1,[(1,0,3),(3,1,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[(1,0,3),(1,1,2)])) (RL (1,[(1,1,2),(0,0,5)]))) (RL (0,[(1,1,2),(2,1,4)]))) (RN (RN (RL (3,[(0,0,2)])) (RL (2,[(2,0,4),(1,2,5)]))) (RL (0,[(2,0,4),(1,2,5),(1,0,3)])))) (RN (RN (RN (RL (4,[(1,2,3)])) (RL (2,[(1,1,2)]))) (RL (2,[(2,0,1),(1,4,5),(1,1,2)]))) (RN (RN (RL (0,[(3,2,4),(1,1,5)])) (RL (3,[(3,2,4)]))) (RL (1,[(1,0,3),(3,2,5),(3,0,4)]))))) (RN (RN (RN (RN (RL (7,[(1,0,1)])) (RL (1,[(2,0,1),(2,4,5)]))) (RL (1,[(3,0,4)]))) (RN (RN (RL (1,[(0,0,4),(1,3,5)])) (RL (3,[(1,2,3),(0,4,5)]))) (RL (0,[(1,1,2),(3,3,5),(1,1,4)])))) (RN (RN (RN (RL (1,[(1,1,2),(1,0,3),(3,0,4)])) (RL (2,[(1,1,2),(3,4,5)]))) (RL (3,[(3,0,2),(1,3,5)]))) (RN (RN (RL (2,[(3,2,4),(1,0,3)])) (RL (6,[(2,0,3)]))) (RL (1,[(2,0,1),(1,0,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(1,1,2),(1,0,3)])) (RL (1,[(3,1,4),(1,0,5)]))) (RL (0,[(3,1,2),(2,4,5)]))) (RN (RN (RL (0,[(1,1,2),(1,0,3),(2,1,4)])) (RL (2,[(2,1,4),(2,0,5)]))) (RL (0,[(0,0,1)])))) (RN (RN (RN (RL (3,[(1,2,3)])) (RL (2,[(1,1,2),(0,4,5),(0,0,1),(1,4,7)]))) (RL (3,[(0,0,2),(1,2,3),(1,0,1)]))) (RN (RN (RL (1,[(1,0,3),(3,0,4)])) (RL (4,[(2,2,4),(1,2,3)]))) (RL (1,[(1,1,2),(1,0,3)]))))) (RN (RN (RN (RN (RL (6,[(1,1,4)])) (RL (2,[(1,0,3),(2,0,4)]))) (RL (2,[(1,1,4),(0,0,5),(1,0,3),(1,1,2)]))) (RN (RN (RL (3,[(3,3,4),(1,0,1)])) (RL (3,[(3,3,4),(1,2,5)]))) (RL (0,[(0,0,4),(1,3,5),(3,1,2)])))) (RN (RN (RN (RL (0,[(1,1,2),(2,4,5)])) (RL (2,[(3,2,4),(1,0,5)]))) (RL (0,[(3,2,4),(3,0,3)]))) (RN (RL (7,[(1,0,1),(3,2,5)])) (RL (1,[(1,0,3),(3,4,5)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (1,[(1,1,2),(1,0,1)]))) (RL (0,[(1,1,4),(3,0,3)]))) (RN (RN (RL (1,[(1,0,3),(2,0,1),(0,4,6)])) (RL (2,[(0,1,4),(1,2,5)]))) (RL (0,[(2,0,4),(3,0,3)])))) (RN (RN (RN (RL (0,[(1,0,3),(2,0,1)])) (RL (2,[(1,1,4),(0,0,5),(1,0,3)]))) (RL (2,[(3,3,4),(1,1,2),(1,1,4)]))) (RN (RN (RL (7,[(3,1,4)])) (RL (3,[(3,3,4),(0,0,4)]))) (RL (0,[(2,0,4),(1,3,5),(1,1,2)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (1,[(3,0,1),(0,4,5)]))) (RL (0,[(3,0,4),(3,1,2)]))) (RN (RN (RL (0,[(1,1,2),(3,0,4)])) (RL (2,[(0,0,1),(1,2,5)]))) (RL (0,[(3,2,4),(1,0,5)])))) (RN (RN (RN (RL (0,[(1,1,2),(0,4,5),(3,0,3)])) (RL (2,[(2,0,4),(1,3,5),(1,1,2)]))) (RL (3,[(0,3,4),(1,0,1),(0,4,6)]))) (RN (RN (RL (1,[(1,1,2),(0,4,5)])) (RL (5,[(3,1,4)]))) (RL (1,[(1,1,4),(1,0,3)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (1,[(1,1,2),(0,0,4),(1,1,6)]))) (RL (0,[(2,0,4),(3,1,2)]))) (RN (RN (RL (9,[(3,0,3),(1,1,2)])) (RL (2,[(0,0,1),(1,2,5),(1,1,4)]))) (RL (0,[(3,1,2)])))) (RN (RN (RN (RL (0,[(1,1,2),(0,4,5)])) (RL (2,[(0,3,4),(1,1,2)]))) (RL (2,[(0,0,4),(1,3,5)]))) (RN (RN (RL (0,[(0,0,1),(0,4,5)])) (RL (3,[(1,0,2)]))) (RL (1,[(0,1,4)]))))) (RN (RN (RN (RN (RL (1,[(1,1,2),(3,3,5)])) (RL (1,[(0,0,4),(1,1,5)]))) (RL (1,[(1,1,2)]))) (RN (RN (RL (2,[(1,1,2),(2,4,5)])) (RL (3,[(3,2,3)]))) (RL (0,[(1,1,2),(1,1,4),(2,0,4)])))) (RN (RN (RN (RL (2,[(1,0,3),(2,4,5)])) (RL (2,[(0,0,1),(1,4,5),(1,1,2)]))) (RL (5,[(3,2,3)]))) (RN (RN (RL (2,[(1,1,2),(2,1,4)])) (RL (8,[(2,0,2)]))) (RL (1,[(1,0,3),(3,4,5),(2,0,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (9,[(1,1,2)])) (RL (1,[(1,1,2),(3,4,5)]))) (RL (0,[(1,1,2),(1,1,4)]))) (RN (RN (RL (3,[(1,0,1),(3,0,2)])) (RL (2,[(2,0,4),(1,3,5)]))) (RL (0,[(1,0,3),(2,1,4)])))) (RN (RN (RN (RL (2,[(0,0,1),(1,0,3),(1,1,2)])) (RL (2,[(1,0,3),(3,1,5)]))) (RL (2,[(1,1,2),(0,0,1)]))) (RN (RN (RL (0,[(1,1,2),(0,4,5),(1,1,4)])) (RL (3,[(0,2,4)]))) (RL (0,[(0,0,4),(1,1,5)]))))) (RN (RN (RN (RN (RL (9,[(1,0,3)])) (RL (1,[(3,0,4),(2,0,1),(1,3,6)]))) (RL (1,[(2,0,1),(0,4,5)]))) (RN (RN (RL (1,[(2,0,1),(1,3,5)])) (RL (3,[(1,2,3),(3,0,1)]))) (RL (0,[(0,0,4),(2,3,5)])))) (RN (RN (RN (RL (0,[(2,0,1),(2,4,5)])) (RL (2,[(2,1,4),(1,1,2),(0,0,6)]))) (RL (3,[(0,0,2),(1,3,5)]))) (RN (RN (RL (2,[(1,0,3),(3,1,5),(1,1,2)])) (RL (6,[(2,2,3)]))) (RL (1,[(2,0,1),(2,4,5),(1,0,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(1,1,2),(1,1,4),(3,0,3)])) (RL (1,[(2,0,4),(1,1,5),(1,1,2)]))) (RL (0,[(1,0,1),(2,4,5)]))) (RN (RN (RL (0,[(0,0,4),(3,0,3)])) (RL (2,[(2,0,1),(2,1,4),(1,2,6)]))) (RL (0,[(3,0,1)])))) (RN (RN (RN (RL (2,[(3,3,4),(1,0,5)])) (RL (2,[(1,1,2),(0,4,5),(0,0,1)]))) (RL (2,[(2,0,1),(1,3,5)]))) (RN (RN (RL (1,[(1,0,3),(1,0,1),(2,4,6)])) (RL (4,[(3,2,3)]))) (RL (1,[(1,0,3)]))))) (RN (RN (RN (RN (RL (0,[(1,1,2),(0,4,5),(1,0,3)])) (RL (2,[(2,0,4),(1,2,5),(1,0,3)]))) (RL (1,[(3,1,4)]))) (RN (RN (RL (3,[(1,1,2),(3,2,3)])) (RL (3,[(1,0,1),(0,2,5)]))) (RL (0,[(1,1,2),(0,0,4),(1,3,6)])))) (RN (RN (RN (RL (0,[(1,0,3),(0,0,4)])) (RL (2,[(2,0,1),(3,3,4)]))) (RL (0,[(1,0,3),(0,2,4)]))) (RN (RL (6,[(3,1,4),(1,2,3)])) (RL (1,[(3,0,4),(1,1,5),(1,0,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(1,1,2),(0,0,4),(1,0,1)]))) (RL (0,[(2,0,4),(1,2,5),(3,0,3)]))) (RN (RN (RL (3,[(1,0,1),(0,4,5)])) (RL (2,[(3,1,4)]))) (RL (0,[(1,0,3),(0,1,4),(2,0,6)])))) (RN (RN (RN (RL (8,[(1,1,2)])) (RL (2,[(1,0,3),(2,1,4)]))) (RL (2,[(1,1,2),(1,1,4)]))) (RN (RN (RL (0,[(3,1,4),(3,0,3)])) (RL (3,[(3,1,4)]))) (RL (0,[(1,1,2),(3,0,4),(1,1,6)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (1,[(0,0,4),(1,3,5),(1,0,1)]))) (RL (1,[(1,1,2),(0,0,4)]))) (RN (RN (RL (1,[(1,0,3),(3,2,5)])) (RL (2,[(2,0,1)]))) (RL (0,[(1,0,1),(0,4,5)])))) (RN (RN (RN (RL (0,[(1,1,2),(0,4,5),(2,0,4)])) (RL (2,[(1,1,2),(2,1,4),(2,0,6)]))) (RL (3,[(1,0,1),(0,4,5),(0,0,2)]))) (RN (RN (RL (2,[(1,0,3),(1,1,2),(2,1,4)])) (RL (5,[(1,2,3),(0,0,1)]))) (RL (1,[(1,0,3),(1,0,1)])))))) (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(1,1,2),(2,0,4)]))) (RL (0,[(2,0,1),(2,3,5)]))) (RN (RN (RL (0,[(1,0,3),(3,1,4)])) (RL (2,[(1,1,4),(0,0,5)]))) (RL (0,[(0,2,4),(1,1,5)])))) (RN (RN (RN (RL (2,[(1,1,2),(0,4,5),(1,0,3)])) (RL (2,[(3,0,3),(2,4,5),(0,2,4),(1,1,7)]))) (RL (2,[(0,0,1),(1,3,5)]))) (RN (RN (RL (0,[(0,0,4)])) (RL (3,[(2,0,2),(1,1,5)]))) (RL (1,[(2,0,1),(1,3,5),(0,0,4)]))))) (RN (RN (RN (RN (RL (8,[(1,0,3)])) (RL (1,[(3,0,4),(1,2,5)]))) (RL (1,[(3,0,3),(1,1,2)]))) (RN (RN (RL (2,[(3,0,1),(1,2,5)])) (RL (3,[(1,0,1),(2,4,5)]))) (RL (0,[(1,1,2),(3,0,5)])))) (RN (RN (RN (RL (9,[(1,1,2),(3,3,4)])) (RL (2,[(1,1,2),(3,0,5)]))) (RL (9,[(1,1,2),(0,3,4)]))) (RN (RL (2,[(3,0,4)])) (RL (1,[(1,0,3),(3,2,5),(0,0,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,1,2),(3,0,5)]))) (RL (0,[(3,0,3),(0,0,4),(0,2,4),(1,1,7)]))) (RN (RN (RL (3,[(3,0,2)])) (RL (2,[(2,0,4)]))) (RL (0,[(1,0,3),(0,4,5)])))) (RN (RN (RN (RL (1,[(3,0,4),(1,2,5),(1,0,3)])) (RL (2,[(3,3,4),(1,1,2),(0,4,6)]))) (RL (2,[(1,1,2),(2,0,1)]))) (RN (RN (RL (0,[(0,0,4),(3,1,2)])) (RL (3,[(0,0,4),(1,1,5)]))) (RL (1,[(1,0,3),(0,2,5),(1,0,3),(0,4,7)]))))) (RN (RN (RN (RN (RL (6,[(1,2,3)])) (RL (1,[(2,0,1)]))) (RL (1,[(0,0,4)]))) (RN (RN (RL (2,[(0,0,1),(1,0,3)])) (RL (3,[(1,2,3),(2,4,5)]))) (RL (0,[(1,1,2),(3,3,5),(2,1,4)])))) (RN (RN (RN (RL (1,[(1,1,2),(1,0,3),(0,0,4)])) (RL (2,[(3,0,3),(1,1,2),(0,0,6)]))) (RL (3,[(1,1,2)]))) (RN (RN (RL (2,[(1,0,3),(0,0,1),(1,2,6)])) (RL (7,[(1,1,2)]))) (RL (1,[(1,0,3),(3,2,5),(2,0,1)])))))) (RN (RN (RN (RN (RN (RL (9,[(1,1,2),(1,0,3)])) (RL (1,[(3,1,4),(2,0,5)]))) (RL (0,[(3,0,4)]))) (RN (RN (RL (0,[(3,1,2),(0,4,5)])) (RL (2,[(2,1,4)]))) (RL (0,[(0,1,4)])))) (RN (RN (RN (RL (5,[(1,2,3),(1,1,4)])) (RL (2,[(2,0,1),(1,1,2),(0,4,6)]))) (RL (3,[(0,0,2),(1,2,3)]))) (RN (RN (RL (1,[(1,0,3),(0,4,5)])) (RL (4,[(2,2,4)]))) (RL (1,[(1,1,2),(0,0,4),(1,1,6),(1,0,3)]))))) (RN (RN (RN (RN (RL (3,[(1,0,1),(0,4,5),(1,2,3)])) (RL (2,[(1,0,3),(3,4,5)]))) (RL (2,[(1,0,3),(0,1,5),(1,1,2)]))) (RN (RN (RL (3,[(1,0,1),(0,0,2)])) (RL (3,[(3,3,4)]))) (RL (0,[(1,1,2),(0,0,4),(1,1,6)])))) (RN (RN (RN (RL (0,[(1,1,2),(0,4,5),(0,0,4)])) (RL (2,[(3,2,4),(2,0,5)]))) (RL (0,[(3,0,3)]))) (RN (RL (9,[(3,0,3)])) (RL (1,[(1,1,2),(1,1,2),(0,3,6)]))))))))))
def stop_t : Tabs := (379,139,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (10,8)) (RL (48,58))) (RL (51,59))) (RN (RL (50,59)) (RL (46,47)))) (RN (RN (RL (48,18)) (RL (6,0))) (RN (RL (42,43)) (RL (12,5))))) (RN (RN (RN (RN (RL (6,22)) (RL (50,53))) (RL (10,24))) (RN (RL (38,34)) (RL (4,0)))) (RN (RN (RL (49,19)) (RL (36,5))) (RN (RL (42,58)) (RL (28,56)))))) (RN (RN (RN (RN (RN (RL (4,8)) (RL (49,25))) (RL (51,55))) (RN (RL (36,52)) (RL (48,37)))) (RN (RN (RL (20,52)) (RL (10,15))) (RN (RL (46,62)) (RL (20,26))))) (RN (RN (RN (RL (48,57)) (RL (21,19))) (RN (RL (50,54)) (RL (10,3)))) (RN (RN (RL (40,56)) (RL (10,0))) (RN (RL (29,31)) (RL (42,34))))))) (RN (RN (RN (RN (RN (RN (RL (4,5)) (RL (49,16))) (RL (29,61))) (RN (RL (51,35)) (RL (48,9)))) (RN (RN (RL (20,16)) (RL (4,16))) (RN (RL (29,25)) (RL (14,56))))) (RN (RN (RN (RN (RL (40,8)) (RL (51,57))) (RL (21,16))) (RN (RL (50,34)) (RL (6,18)))) (RN (RN (RL (49,53)) (RL (51,23))) (RN (RL (48,1)) (RL (40,60)))))) (RN (RN (RN (RN (RN (RL (48,16)) (RL (50,7))) (RL (21,13))) (RN (RL (29,13)) (RL (49,11)))) (RN (RN (RL (10,26)) (RL (28,13))) (RN (RL (48,24)) (RL (21,18))))) (RN (RN (RN (RL (48,33)) (RL (50,58))) (RN (RL (28,24)) (RL (10,34)))) (RN (RN (RL (49,33)) (RL (40,0))) (RN (RL (49,1)) (RL (48,34)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (21,5)) (RL (49,5))) (RL (14,30))) (RN (RL (51,19)) (RL (48,7)))) (RN (RN (RL (49,57)) (RL (20,30))) (RN (RL (10,30)) (RL (14,2))))) (RN (RN (RN (RN (RL (10,2)) (RL (51,54))) (RL (20,1))) (RN (RL (50,22)) (RL (6,5)))) (RN (RN (RL (4,32)) (RL (48,56))) (RN (RL (21,31)) (RL (29,24)))))) (RN (RN (RN (RN (RN (RL (20,22)) (RL (49,41))) (RL (4,22))) (RN (RL (48,22)) (RL (48,41)))) (RN (RN (RL (12,8)) (RL (20,60))) (RN (RL (44,60)) (RL (20,54))))) (RN (RN (RN (RL (21,25)) (RL (48,26))) (RN (RL (21,37)) (RL (10,22)))) (RN (RN (RL (50,18)) (RL (38,39))) (RN (RL (48,52)) (RL (48,0))))))) (RN (RN (RN (RN (RN (RN (RL (40,41)) (RL (49,17))) (RL (49,56))) (RN (RL (6,2)) (RL (48,25)))) (RN (RN (RL (36,32)) (RL (6,23))) (RN (RL (49,59)) (RL (20,7))))) (RN (RN (RN (RL (21,23)) (RL (21,17))) (RN (RL (10,18)) (RL (6,30)))) (RN (RN (RL (10,11)) (RL (4,52))) (RN (RL (4,2)) (RL (42,32)))))) (RN (RN (RN (RN (RN (RL (40,32)) (RL (50,35))) (RL (50,23))) (RN (RL (36,37)) (RL (50,55)))) (RN (RN (RL (6,7)) (RL (36,0))) (RN (RL (38,54)) (RL (21,33))))) (RN (RN (RN (RL (48,32)) (RL (4,37))) (RN (RL (28,60)) (RL (10,60)))) (RN (RN (RL (21,53)) (RL (44,45))) (RN (RL (49,55)) (RL (48,54))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0 : List StP := [([w35,w9,w0,w10],[1,5,6,9,19]),([w77,w47,w8,w2],[6,7,9,15,16,19,20,80]),([w1,w94,w8,w2],[1,6,7,9,15,16,19,26]),([w9,w0,w8,w27],[1,5,6,9,19]),([0xaaaaffffaaaa,w1,w9,w0],[1,3,5,6,7,19]),([w1,w9,w0,0xffffaaaa0000aaaa],[1,6,7,9,15,24]),([w9,w0,w8,w66],[1,5,6,9,19]),([w17,w47,w78,w2],[3,6,15,16,26,88]),([w9,w0,w29,w10],[1,3,5,6,15,19,28]),([0xf000f30303030,w11,w9,w0],[3,6,9,15,24]),([w1,w20,w79,w7],[1,2,5,12,14,23]),([w80,w1,w9,w0],[1,6,7,9,15,24]),([w48,w9,w0,w10],[1,3,5,6,7,9,15,24]),([0xaaa0aaa0ffffaaa0,w1,w9,w0],[1,3,5,6,7,19]),([0xf0f05050f0f05050,w81,w0,w2],[5,6,7,8,9,15,26]),([w1,w81,w0,0xffffffff0000aaaa],[3,6,7,8,9,15]),([w17,w9,w0,w27],[1,2,3,5,6,7,28]),([0xf000030303030,w3,w9,w0],[2,3,6,9,24]),([w56,w48,w0,w10],[1,3,5,6,7,38]),([0xfaaaf000caaae,w0,w7,w10],[1,3,5,6,17,38]),([w11,w82,w0,w10],[1,5,7,9,12,15]),([w48,w38,w0,w10],[1,3,5,6,30,42])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G3x0_ok : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := by decide +kernel
noncomputable def stop_D3 : BTree StP := (BL stop_G3x0)
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_G3x0_ok)
noncomputable def stop_G4x0 : List StP := [([w1,w42,w9,w0,w2],[2,3,4,5,6,7,8,15,26]),([w35,w1,w9,w0,w2],[1,2,3,4,5,6,7,9,15,78,0]),([w57,w1,w0,w8,w7],[1,5,6,8,9,17,20,38]),([0xf000f000f0f0f0a,w1,w0,w8,w7],[1,5,6,8,9,17,20,38]),([w47,w0,w78,w8,w2],[2,3,5,6,7,15,17,24,62,155,0]),([w35,w1,0xfff0fff033303330,w0,w2],[1,2,3,4,5,6,7,9,11,15,38]),([w1,w9,w0,w29,w2],[1,3,4,5,6,7,9,15,29,78,0]),([w31,w3,w9,w0,w10],[1,3,5,9,12,14,16,26,120,0]),([w1,w9,w44,w0,w2],[1,2,3,4,5,6,7,16,26,68]),([w1,w9,w0,w40,w2],[1,2,3,4,5,8,9,12,15,17,26]),([w1,w9,0xfffaaaaaeeeaaaaa,w0,w2],[1,2,3,4,5,7,8,12,16,26]),([0xaaafaaaabbbfaaaa,w1,w9,w0,w2],[3,4,5,7,8,9,12,15,26]),([w1,w68,w59,w0,w7],[3,4,6,8,16,19,20,71,131]),([w17,w57,w1,w0,w7],[1,3,4,5,6,9,15,23]),([w1,0xfff0fff033303330,w0,w29,w2],[1,4,5,6,7,9,15,24,29,32]),([w1,w48,w0,w2,w69],[1,5,6,7,11,13,14,21,24])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := by decide +kernel
noncomputable def stop_G4x1 : List StP := [([w42,w6,w0,w7,w10],[2,3,5,15,17,26,28,38,93]),([w35,w6,w0,w7,w10],[1,2,5,6,8,9,15,17,38,0]),([w9,w6,w0,w8,w10],[1,2,3,5,6,7,9,15,26,38,0]),([w17,w1,w9,w8,w2],[1,2,3,5,6,7,8,9,15,16,26,0]),([w6,w0,w8,w66,w7],[1,5,6,8,9,17,38,0]),([w6,w38,w0,w8,w10],[1,5,6,9,26,30,42]),([w6,w0,w29,w7,w10],[1,3,5,6,9,15,17,28,38,44,142,0]),([w11,w1,w9,w0,w83],[1,2,3,5,9,12,14]),([w11,w95,w1,w9,w0],[3,4,5,6,7,9,13,15,28,302]),([w11,w20,w0,w7,w10],[1,3,5,9,12,14,15,38,44,142]),([w11,w9,w0,w10],[1,3,5,7,12,15,23,28,302,0]),([w6,w44,w0,w7,w10],[1,2,3,5,6,8,16,25,26,38]),([w11,w3,w9,w0,w10],[1,2,3,5,9,12,14]),([w17,w9,w6,w0,w10],[1,3,5,6,7,15,16,23,26,28,38,0]),([0xf000f30303030,w3,w9,w6,w0],[2,3,4,5,6,7,9,16,26,93,0]),([0xaaaaa000aaaaa,w1,w9,w0,w2],[3,4,5,6,7,8,9,26,31]),([0xaaa00000aaa0,w1,w9,w0,w2],[2,3,4,5,6,7,8,9,15,26]),([w1,w9,w0,0xffffaaa0ffffaaa0,w2],[1,2,3,4,5,6,7,8,9,19,26,99]),([w39,w1,w9,w0,0xffffffffaaa0aaa0],[1,2,3,5,6,12,14,23]),([0x555f555f00000000,w39,w1,w9,w0],[2,4,5,6,7,8,12,14,15,26]),([w1,w48,w9,w0,w2],[1,3,4,5,6,7,9,15,439,0]),([w56,w1,w48,w0,w2],[1,3,5,6,7,9,11,13,15,0]),([0xfaaaf000caaae,w1,w0,w2,w7],[1,3,5,6,9,11,13,15,17,0]),([w21,w1,w36,w0,w7],[1,3,4,7,8,14,15,16,20,71]),([w17,w6,w38,w0,w10],[1,3,5,6,7,15,26,28,42,0]),([w1,w48,w38,w0,w2],[1,3,5,6,7,9,15,17,33,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x1_ok : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := by decide +kernel
noncomputable def stop_G4x2 : List StP := [([w1,w9,w0,w43,w8],[1,2,4,5,6,7,9,15,19,78,0]),([w49,w1,w9,w0,w8],[1,2,3,5,6,15,16,19]),([w6,w0,w8,w30,w10],[1,5,6,9,17,26,38]),([w6,w0,w8,w67,w10],[1,5,6,9,17,26,38]),([w11,w6,w0,w30,w10],[1,2,3,5,9,12,13,17,26,127,0]),([w11,w1,w82,w0,w2],[3,4,5,6,7,9,13,15,0]),([w3,w82,w6,w0,w10],[1,3,7,12,14,23,26,31,38,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x2_ok : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := by decide +kernel
noncomputable def stop_G4x3 : List StP := [([w77,w1,w9,w8,w2],[1,2,3,4,5,6,7,8,15,16,26,0]),([w35,w50,w4,w1,w2],[1,5,6,9,11,19,30,42]),([w11,w1,w20,w12,w7],[1,3,5,7,8,9,12,13,15,98,0]),([w11,w1,w9,w12,w0],[2,3,4,5,6,7,13,15,23,55,160]),([w80,w1,w6,w0,w7],[1,3,6,9,13,15,17,19,0]),([w39,w1,w9,w12,w0],[2,3,4,5,6,7,15,23,68,100,160]),([0xaaaa2222aaaa,w1,w9,w0,w2],[2,3,4,5,6,7,8,16,26]),([0x555f0000777f0000,w3,w1,w9,w2],[2,3,4,5,6,7,8,16,26]),([w3,w1,w94,w0,w2],[4,5,6,7,9,16,18,24,26,0]),([w3,w1,w81,w0,w2],[3,4,5,6,7,8,9,14,25,26,31]),([w17,w1,w94,w0,w2],[1,3,4,5,6,7,8,9,16,24,26,0]),([w17,w1,w81,w0,w2],[1,3,4,5,6,7,8,9,15,16,26,0]),([w17,w1,w9,w0,0xffffffff0000aaaa],[1,3,4,5,6,7,8,9,15,16,26,40,0]),([w17,w1,w9,w0,0xffff555500000000],[1,2,3,4,5,6,7,8,9,16,26,28]),([w17,w1,w9,w12,w0],[1,2,3,4,5,6,7,13,16,19,0]),([0xaaaaa222aaaaa,w1,w9,w0,w2],[2,3,4,5,6,7,8,16,26]),([0xaaa0aaaa8880aaaa,w1,w9,w0,w2],[3,4,5,6,7,8,9,15,16,26]),([w77,w3,w47,w0,w2],[2,3,4,6,7,8,9,12,14,19,29,344,0]),([w3,w9,w0,w27],[1,2,3,4,5,12,14,23,442,0]),([w3,w1,w25,w36,w0],[3,4,8,14,18,20,37,71]),([0xa0aaaaa0000aaaa,w1,w59,w0,w7],[1,3,4,6,7,8,19,20,23,31]),([w11,w4,w1,w20,0xffff555000000000],[1,2,5,9,11,12,14,17,32]),([w11,w4,w20,w12,w10],[1,2,3,7,12,21,23,28,135]),([w80,w4,w1,w28,w0],[1,6,7,9,21,24,29,33])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x3_ok : K true stop_T stop_t 3 stop_D3 stop_G4x3 = true := by decide +kernel
noncomputable def stop_G4x4 : List StP := [([w1,w9,w8,0xfffffff0ffffccc0,w2],[1,2,3,4,5,6,7,15,26,102]),([w1,w9,w12,w0,w8],[1,5,6,7,9,15,19,78,0]),([w18,w1,w9,w0,w8],[1,2,5,6,16,19,0]),([w6,w0,w8,w27,w7],[1,5,6,8,9,17,38,0]),([w50,w4,w6,w8,w10],[1,5,6,9,26,30,42]),([w18,w11,w1,w9,w0],[1,3,5,6,7,8,9,14,15,29,0]),([w1,w6,w0,w79,w7],[1,3,6,9,17,23,38,55,78,0]),([w3,w1,w20,w9,w12],[1,2,3,4,5,6,7,15,23,55,103,130]),([w31,w3,w1,w9,w12],[2,5,6,7,14,18,23,25,29,160]),([w18,w39,w1,w9,w0],[1,3,4,5,6,7,9,15,19,99,0]),([w17,w1,w9,w32,w2],[1,3,4,5,9,13,15,16,17,26,275]),([w17,w58,w1,w9,w2],[3,4,5,6,7,8,9,16,213]),([w3,w9,w0,w27,w7],[2,3,4,6,8,14,17,18,23]),([w3,w1,w9,0xffffaaa0ffff8880,w2],[2,5,6,7,14,18,25,26,29]),([w3,0xf0f0fafaf0f0fafa,w9,w0,w2],[2,3,5,6,7,8,14,16,26,40]),([w17,0xf0f0fafaf0f0fafa,w9,w0,w2],[1,2,3,4,5,6,7,8,9,16,26,40]),([w18,w17,w1,w9,w0],[1,3,4,5,6,9,15,19,0]),([w3,0xfff00000ccc00000,w47,w0,w2],[2,6,7,8,9,12,14,16,18,25,214]),([w3,w1,w9,0xfff0fff0ffffccc0,w0],[1,3,4,5,6,9,14,15,16,155]),([w3,w47,w0,w96,w2],[2,3,5,6,7,17,18,37,40]),([w3,w33,w1,0xfff0ff00cccccc00,w0],[1,2,3,4,5,7,12,16,19,31,132]),([w47,w32,w0,w40,w2],[2,3,4,5,6,12,13,15,17,100,155,275]),([w4,w1,w20,w79,w2],[1,2,3,11,12,15,21,23,0]),([w4,w1,w37,0xffffaaa0ffffaaa0,w2],[1,2,5,6,10,11,19,30,42]),([w4,w1,0xfff0555000005550,w0,w2],[1,2,5,6,11,19,29,30,42])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x4_ok : K true stop_T stop_t 3 stop_D3 stop_G4x4 = true := by decide +kernel
noncomputable def stop_D4 : BTree StP := (BN (BN (BN (BN (BL stop_G4x0) (BL stop_G4x1)) (BL [])) (BL stop_G4x2)) (BN (BL stop_G4x3) (BL stop_G4x4)))
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LN (LN (LN (LL stop_B stop_W stop_I3 stop_G4x0_ok) (LL stop_B stop_W stop_I3 stop_G4x1_ok)) levelEmpty) (LL stop_B stop_W stop_I3 stop_G4x2_ok)) (LN (LL stop_B stop_W stop_I3 stop_G4x3_ok) (LL stop_B stop_W stop_I3 stop_G4x4_ok)))
noncomputable def stop_G5x0 : List StP := [([w1,w5,w45,w8,w7],[1,3,4,6,8,9,13,15,22,38,87,161,249,267,298,314]),([w1,w5,w0,0xffffaaaaf0f0a0a0,w8,w7],[1,3,6,8,13,15,17,22,23,38,176]),([w1,w84,w5,w0,w8,w7],[1,2,3,4,6,8,9,13,15,17,19,38,47,150]),([w1,0xf0f0f0f0fffffafa,w5,w0,w8,w7],[1,2,3,4,6,8,9,13,15,17,19,38,47,150]),([w1,w85,w0,w78,w8,w2],[1,2,3,4,5,6,7,13,15,17,62,161,371,0]),([w4,w19,w42,w6,w0,w2],[1,2,4,5,8,10,11,13,14,28,30,43]),([w71,w1,w42,w6,w0,w2],[1,2,3,4,5,6,7,8,10,13,15,17,20,21]),([w35,w4,w19,w6,w0,w2],[1,2,4,5,8,9,11,13,14,28,30,33,43]),([w35,w4,w1,w28,w0,w2],[1,2,4,5,6,7,9,11,13,17,24,33,42,43,197,0]),([w86,w1,w6,w0,w8,w2],[1,2,6,7,8,9,13,15,20,21,28,40]),([w11,w95,w1,w6,w0,w7],[1,4,5,7,9,10,12,13,14,15,17,75,228,301,0]),([0x5555555544444444,w3,w1,w9,w0,w2],[2,4,5,8,12,14,16,17,25,60,145,171]),([w58,w3,w33,w1,w5,w7],[1,3,4,8,9,12,17,18,20,22,39,48]),([w57,w3,w1,w0,w7],[1,2,3,4,5,8,12,18,23,27,105,150,219,282,306,0]),([w4,w19,w6,w0,w29,w2],[1,2,4,9,11,13,28,29,30,33,44,294]),([w71,w1,w6,w0,w29,w2],[1,2,6,7,9,13,17,19,21,28,29,40,44,295,0]),([w4,w1,w28,w0,w29,w2],[1,2,4,5,6,7,9,11,13,17,24,29,33,42,185]),([w11,0xeeefeeefcccccccc,w1,w6,w0,w2],[1,5,9,10,11,12,13,14,15,17,21,27,395]),([w11,w4,w19,w20,w0,w2],[1,4,5,9,10,11,13,15,21,30,33,43,44,294]),([w71,w11,w1,w20,w0,w2],[1,3,5,9,11,12,13,14,15,17,32,44,295]),([w4,w1,w68,w59,w0,w2],[1,3,6,8,10,11,14,20,21,31,43,65,0]),([w17,w57,w4,w1,w0,w2],[1,2,4,5,6,9,11,21,23,24,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := by decide +kernel
noncomputable def stop_G5x1 : List StP := [([w1,w5,w45,w0,w8,w7],[1,6,8,13,15,22,23,38,249]),([w1,w36,w0,w8,w7],[1,3,4,6,7,8,15,16,17,19,20,71,150,179,214,240,271,0]),([w1,0xff00ff00ffffffaa,w0,w8,w7],[1,2,4,6,7,8,15,16,17,19,20,40,113,150,179,214,240,506,0]),([w1,w6,w0,w8,w2,w69],[1,2,5,6,7,9,10,11,13,14,20,21]),([w22,w6,w0,w8,w2,w10],[1,2,4,5,6,7,8,9,10,14,15,21,28,33,155]),([w3,w1,w20,w9,w0,w2],[3,4,5,7,8,9,12,14,16,26,31,55,172,0]),([w31,w3,w1,w9,w0,w2],[1,3,4,5,7,9,12,14,16,18,31,145,172,0]),([w21,w1,w5,w0,w2,w97],[1,2,3,4,6,8,10,11,22,27,54]),([w23,w21,w1,w0,w2,w7],[2,3,5,6,8,10,11,27,37,40]),([w17,w1,w6,w0,w2,w69],[1,2,5,6,7,10,11,13,14,20,21,28,40,0]),([w4,w19,w6,w44,w0,w2],[1,4,8,11,28,30,31,43,138])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := by decide +kernel
noncomputable def stop_G5x2 : List StP := [([w6,w0,w8,w7,w10],[1,2,3,5,6,9,10,15,17,26,28,38,142,153,155,0]),([w1,w9,w0,w8,w2,w7],[2,3,4,5,6,7,9,10,13,15,17,60,155,171,214]),([w1,0xf0f0f5f5c0c0c4c4,w5,w0,w8,w2],[1,2,3,6,7,9,10,13,15,20,47,96,158]),([w71,w35,w1,w6,w0,w2],[1,2,5,6,7,8,9,11,13,14,15,17,19,21,0]),([w72,w86,w1,w0,w8,w2],[1,5,6,7,8,9,11,13,20,21,128]),([w57,w4,w1,w0,w8,w2],[1,5,6,8,9,11,20,21,33,45,0]),([0xf000f000f0f0f0a,w4,w1,w0,w8,w2],[1,5,6,8,9,11,20,21,33,45,0]),([w11,w1,w6,w0,w83,w7],[1,2,3,5,8,9,12,13,14,15,17,75,228,0]),([w11,w6,w0,w7,w10],[1,2,3,5,8,12,13,15,17,23,28,142,199,212,301,0]),([w11,w1,w9,w0,w2,w7],[2,3,4,5,6,7,13,17,29,119,199,228,316]),([w39,w1,w9,w0,w2,w7],[2,3,4,5,6,7,10,15,17,60,68,317,327,437]),([w17,w1,w9,w0,w2,w7],[2,3,4,5,6,7,8,9,10,16,17,60,213,318,342,0]),([w71,w1,w6,w44,w0,w2],[1,2,3,4,5,6,7,10,16,17,18,20,21])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := by decide +kernel
noncomputable def stop_G5x3 : List StP := [([w35,w1,w6,w0,w2,w7],[1,2,3,4,5,6,7,8,9,13,15,17,19,150,0]),([0xf0f0a0a0ffffaaaa,w1,w5,w0,w8,w7],[1,2,3,6,8,13,15,16,17,19,22,150]),([w23,w34,w1,w0,w8,w7],[2,3,4,5,6,9,10,11,13,15,36,38]),([w1,w60,w0,w8,w2,w7],[1,2,3,4,5,6,9,10,11,13,15,20,36]),([w1,w5,w0,w8,w66,w7],[1,2,3,6,8,9,13,15,17,19,28,38,176,0]),([w35,w4,w6,w0,w2,w10],[1,2,4,5,6,7,8,9,13,14,21,28,33,42,43,197,0]),([w4,w6,w0,w8,w66,w2],[1,5,6,8,9,10,11,13,14,21,0]),([w3,w20,w6,w0,w7,w10],[1,3,5,9,10,12,14,16,17,26,31,38,44,142,0]),([w1,w6,w44,w0,w2,w7],[1,2,3,4,5,6,7,10,16,17,18,20,0]),([0xaaaaaaaa88888888,w3,w1,w9,w0,w2],[4,5,6,7,9,14,18,25,26,31,77,171]),([w17,w70,w1,w0,w2,w7],[1,2,3,4,5,6,9,10,11,13,16,17,20,189,213,0]),([w1,w5,w45,w0,0xffffaaaafafaaaaa,w7],[1,2,3,6,8,13,17,22,23,38,176]),([w34,w1,w5,w0,w40,w7],[1,2,3,4,9,10,11,12,13,15,20,22,76]),([w3,w1,0xf0fff0ff00000000,w60,w0,w7],[1,4,5,8,12,21,23,31,36,40,62]),([0xff00ff00000000,w1,w5,w0,w40,w7],[1,2,4,8,9,12,15,20,22,32,39,40]),([w4,w6,w44,w0,w2,w10],[1,2,4,5,6,7,10,14,16,18,21,28,0]),([w21,w1,w99,w5,w0,w2],[3,4,6,7,9,10,13,22,30,37,39,137])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := by decide +kernel
noncomputable def stop_G5x4 : List StP := [([w1,w9,w6,w0,w8,w2],[1,2,3,4,5,6,7,8,9,15,19,55,150,154,0]),([w1,w9,w0,w8,w2],[1,2,3,4,5,6,7,8,9,15,19,26,150,155,169,171,183,189,0]),([w56,w1,w6,w0,w8,w2],[1,2,3,4,5,6,7,9,10,11,13,15,20,155,169]),([w70,w1,w0,w8,w2,w7],[1,2,3,4,5,6,9,10,11,13,15,17,20,155,169]),([w4,w42,w6,w0,w2,w10],[1,2,4,5,6,7,8,10,13,14,21,28,43,0]),([w4,w28,w6,w0,w8,w10],[1,3,4,5,6,8,9,11,15,21,26,30,42,0]),([w1,w6,w38,w0,w8,w2],[1,2,3,4,5,6,7,9,10,17,19,33,136,169,0]),([w11,w1,w9,w0,w2],[1,3,4,5,7,9,12,13,14,15,150,163,199,316,435,0]),([w3,w9,w6,w0,w10],[1,3,5,8,12,23,25,26,28,31,198,212,241,260,436,0]),([w39,w3,w1,w9,w0,w2],[2,3,5,7,8,12,14,16,25,26,133,172]),([w39,w1,w9,w0,w2],[2,3,4,5,7,8,12,14,26,29,150,163,317,327,438,0]),([w11,w3,w1,w9,w0,w2],[2,3,5,6,7,14,18,25,29,55,172,0]),([w17,w1,w9,w6,w0,w2],[1,2,3,4,5,6,7,8,9,16,19,55,153,265,0]),([0xaaa0aaa088808880,w3,w1,w9,w0,w2],[2,3,4,5,6,7,8,12,14,16,25,26,68,169,171,172,183,0]),([w3,w1,w9,0xfffafffaeeeaeeea,w0,w2],[2,3,4,5,6,7,9,12,14,16,18,25,26,68]),([0xa000a222a222a,w3,w1,w9,w0,w2],[2,3,4,5,6,7,8,12,13,14,16,25,26]),([0x5550555044404440,w3,w1,w9,w0,w2],[2,3,4,5,6,7,12,13,14,18,25,26,29,169,171,172,183]),([w14,w3,w1,w9,w0,w2],[2,3,5,7,8,9,12,14,15,16,25,26,189]),([w3,w1,w9,w0,w8,w2],[1,2,3,5,7,8,9,12,14,15,25,26,31,145,172,0]),([w17,w3,w1,w9,w0,w2],[2,3,5,6,7,8,9,12,14,16,25,26,84,145,171,172,0]),([w17,w1,w9,w0,w2],[1,2,3,4,5,6,7,8,9,14,16,26,169,189,213,265,318,440,0]),([0x5555000055550000,w3,w1,w9,w0,w2],[1,2,3,4,5,6,7,9,18,19,25,26,31,84,169]),([w56,w17,w1,w6,w0,w2],[1,2,3,4,5,6,7,9,10,11,13,16,20,189,213,0]),([w17,w1,w60,w0,w2,w7],[1,2,3,4,5,6,9,10,11,13,16,20,36])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := by decide +kernel
noncomputable def stop_G5x5 : List StP := [([w23,w1,0xffaaaaaaffbbaaaa,w0,w2,w7],[1,3,4,9,10,11,12,14,17,18,20,31,82]),([w11,w4,w1,w20,w29,w2],[1,2,3,5,9,12,13,14,15,21,30,43,44,141,0]),([w4,w6,w0,w29,w2,w10],[1,2,4,5,6,7,13,21,23,28,29,33,42,44,142,185,0]),([w11,0xaaaf0000aaaf0000,w4,w1,w20,w2],[1,5,9,11,12,13,14,21,30,44]),([w11,w4,w1,w28,w0,w83],[1,2,3,5,12,14,21,29,32,33]),([w11,w4,w20,w0,w2,w10],[1,3,4,5,7,9,12,13,14,15,21,44,72,142,0]),([w11,w4,w19,w28,w0,w2],[1,4,7,9,10,11,13,15,29,30,33]),([w3,w6,w38,w0,w10],[1,3,5,10,12,23,26,28,31,34,91,212,241,260,0]),([w17,w1,w6,w38,w0,w2],[1,2,3,4,5,6,7,9,10,16,17,19,33,189,0]),([0xaaa0aaa00000aaa0,w4,w1,w37,w0,w2],[1,4,5,6,8,11,13,14,15,24,30,42,56,0]),([w3,w26,w1,w36,w0,w2],[1,3,7,8,11,12,18,22,23,64,67,71,140])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x5_ok : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := by decide +kernel
noncomputable def stop_G5x6 : List StP := [([w1,w42,w6,w0,w2,w7],[1,2,3,4,5,6,7,8,10,13,15,17,20,0]),([w1,w6,w0,w29,w2,w7],[1,3,4,5,6,7,9,13,15,17,19,29,44,142,265,0]),([w11,w1,w20,w0,w2,w7],[1,3,5,7,8,9,12,13,14,15,17,44,142,188,0]),([w31,w3,w6,w0,w7,w10],[1,3,5,8,9,12,16,18,25,31,38,142,212,0]),([w1,w6,w0,w40,w2,w7],[1,2,3,4,5,9,10,11,12,13,15,17,19,155,0]),([w41,w1,w25,w5,w0,w2],[2,3,4,6,7,10,13,19,20,22,54,279]),([w72,w1,w0,w40,w2,w7],[1,2,3,4,5,9,10,11,12,13,15,19,20]),([w87,w21,w1,w5,w0,w2],[1,7,9,10,12,13,15,22,27,28,40]),([w21,w4,w1,w36,w0,w2],[1,3,10,11,13,14,15,41,66,94,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x6_ok : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := by decide +kernel
noncomputable def stop_G5x7 : List StP := [([w18,w13,w1,w5,w8,w7],[1,2,3,4,6,8,9,13,15,16,17,19,20,22,59,87]),([w18,w3,w1,w25,w5,w0],[1,3,4,7,8,9,12,18,19,22,25,37,63,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x7_ok : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := by decide +kernel
noncomputable def stop_G5x8 : List StP := [([w1,w6,w0,w43,w8,w7],[1,2,4,5,6,7,8,9,13,14,15,17,19,0]),([w23,w1,w0,w43,w8,w7],[2,3,4,5,6,8,9,13,15,28,62,86]),([w4,w6,w0,w43,w8,w10],[1,2,4,5,6,7,9,10,13,14,15,21,0]),([w1,w6,w0,w8,w30,w2],[1,5,6,8,9,11,13,14,17,19,0]),([w1,w5,w0,w8,w30,w10],[1,6,8,9,11,13,17,19,26,38,0]),([w3,w1,w25,w5,w12,w0],[1,2,7,8,12,18,22,25,37,66,77,121,151]),([w11,w1,w6,w0,w30,w2],[1,5,8,9,11,12,13,14,17,27,43,0]),([0xffff3330,w22,w3,w1,w6,w0],[2,4,5,6,7,8,10,16,24,32,36,52,324]),([w22,0xeeefaaaaeeefaaaa,w1,w6,w0,w2],[1,2,3,4,7,8,10,12,21,29,33,36]),([w22,w75,w1,w6,w0,w2],[1,2,3,4,6,8,10,16,25,32,36,52]),([w3,w6,w0,w30,w10],[1,2,3,5,8,10,12,14,17,18,23,28,35,198,400,0]),([w3,w1,w82,w6,w0,w2],[1,2,3,4,5,8,10,11,12,16,19,25,153,0]),([w21,w1,w5,w0,w30,w2],[1,2,10,11,12,13,17,22,27,66])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x8_ok : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := by decide +kernel
noncomputable def stop_G5x9 : List StP := [([w49,w1,w6,w0,w8,w7],[1,2,3,5,6,8,13,14,15,16,17,19,150,0]),([0x5555cccccccc,w1,w5,w0,w8,w7],[2,3,6,7,8,9,13,15,17,20,28,47,86,158]),([w1,w6,w0,w8,w67,w2],[1,5,6,8,9,11,13,14,17,19,0]),([w4,w1,0xfff0fff000005550,w0,w8,w2],[1,5,6,8,11,16,19,30,33,42]),([w1,w5,w0,w8,w67,w10],[1,6,8,9,11,13,17,19,26,38,0]),([w49,w73,w1,w5,w0,w8],[1,2,3,6,8,13,15,16,17,19,22,48]),([w72,w1,w0,w8,w67,w2],[1,5,6,8,9,11,13,17,19,41]),([w3,w33,w1,w5,w32,w7],[1,2,3,4,6,8,16,17,18,20,22,31,39,115,448]),([w11,w98,w1,w6,w0,w2],[1,3,4,8,9,12,13,21,27,30,33,43]),([w22,w1,w6,w0,w74,w2],[1,3,4,8,9,10,12,15,25,32,33,36]),([w4,w1,0xfff0aaa0aaa0aaa0,w6,w0,w2],[1,2,3,4,8,10,12,13,19,30,32,43]),([0xaaa0aaa0fff0aaa0,w4,w1,w6,w0,w2],[1,2,3,4,5,6,8,13,15,20,30,32,79]),([w3,0xccc0fff0ccc0ccc0,w1,w6,w0,w2],[1,2,3,4,8,12,16,18,19,21,25,90,153]),([w26,w1,w5,w0,w74,w2],[1,2,8,11,12,13,22,23,25,45]),([w75,w26,w1,w5,w0,w2],[1,2,6,10,11,18,22,25,43,64])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x9_ok : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := by decide +kernel
noncomputable def stop_G5x10 : List StP := [([w1,w25,w5,w0,w8,w2],[1,2,3,4,6,7,9,10,13,20,47,59,158]),([w3,w1,w9,w32,w0,w2],[1,2,3,4,5,7,9,14,17,18,26,77,145,171,203,276,0]),([w3,w6,w0,0xfffff0f0fcfcf0f0,w2,w7],[1,2,3,4,5,10,11,12,14,17,18,37,77,218]),([w3,0xf0f0fffff0f0fcfc,w6,w0,w2,w7],[1,2,3,4,5,6,7,10,14,17,18,37,60,153]),([w23,w3,w1,w25,w0,w2],[1,2,3,4,10,14,17,18,20,37,140]),([0xff00ff00000000,w3,w1,w25,w5,w0],[1,2,3,4,6,7,8,10,20,37,40,51,54,160]),([w3,w33,w1,w59,w0,w7],[1,3,8,12,14,16,17,18,20,23,31,0]),([w22,w3,w1,w6,w0,0xffff333000000000],[1,2,3,4,7,10,12,18,29,32,36,52,129]),([0x5550555000005550,w4,w1,w37,w0,w2],[1,5,6,8,11,14,15,30,42,56]),([w87,w3,w1,w88,w5,w0],[1,4,6,9,10,20,21,22,24,54,63,67,160]),([w87,w41,w1,w5,w0,w2],[1,6,7,8,9,10,16,22,28,39,40,62])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x10_ok : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := by decide +kernel
noncomputable def stop_G5x11 : List StP := [([w18,w1,w6,w0,w8,w7],[1,2,5,6,8,13,14,16,17,19,150,195,0]),([w23,w1,w12,w0,w8,w7],[1,5,6,8,9,13,15,62,82,86,370]),([w50,w4,w1,w6,w8,w2],[1,2,3,5,6,8,9,10,11,14,15,19,30,0]),([w4,w1,w37,w0,w8,w2],[1,5,6,8,11,16,19,30,33,42]),([w18,w73,w1,w5,w0,w8],[1,2,6,8,13,16,17,19,22,48,375]),([w18,w11,w1,w6,w0,w7],[1,3,5,8,9,12,13,14,15,17,29,75,150,0]),([w11,w4,w1,w6,w0,0xffff555000000000],[1,2,5,9,10,11,12,13,14,21,27,30,33,0]),([w62,w11,w4,w1,w20,w2],[1,3,4,5,9,11,12,13,15,21,29,30,43,141]),([w50,w11,w4,w1,w0,w2],[1,3,5,9,11,12,13,14,29,30,68,72,0]),([w50,w3,w4,w6,w0,w10],[1,3,5,8,9,12,21,29,32,34,42,91,0]),([0xfff0fff0fff0,w3,w4,w6,w0,w10],[1,2,7,8,12,14,16,18,21,23,32,45,198])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x11_ok : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := by decide +kernel
noncomputable def stop_G5x12 : List StP := [([w1,w6,w12,w0,w8,w7],[1,5,6,7,8,9,13,14,15,17,19,194,0]),([w4,w6,w12,w0,w8,w10],[1,5,6,7,9,10,13,14,15,21,372,0]),([w3,w1,w20,w6,w12,w7],[1,2,3,5,7,8,9,12,14,17,18,20,31,103,160,304,0]),([w31,w3,w1,w6,w12,w7],[1,2,5,7,8,9,12,14,17,18,19,29,31,90,150,160,0]),([w3,w1,w9,w6,w12,w0],[1,2,3,5,7,8,9,12,14,16,19,25,55,150,160,0]),([w18,w3,w1,w9,w6,w0],[1,3,5,7,8,9,12,14,16,19,25,29,31,55,150,0]),([w3,w1,w9,w12,w0],[1,2,3,4,5,6,7,14,16,18,23,25,150,163,172,191,319,441,0]),([w56,w3,w1,w6,w12,w0],[1,2,5,7,8,9,12,14,16,18,20,21,25,160,203]),([w18,w21,w1,w5,w0,w7],[1,3,8,9,12,13,15,16,17,22,75,205,0]),([w11,w4,w1,w20,w12,w2],[1,3,4,5,7,9,11,12,13,15,43,101,0]),([w18,w11,w4,w1,w28,w0],[1,3,5,7,9,11,12,14,15,21,29,33,457,0]),([w3,w4,w20,w6,w12,w10],[1,2,3,5,7,8,9,10,12,14,16,18,21,35,0]),([w31,w3,w4,w6,w12,w10],[1,2,5,7,8,9,12,14,18,28,29,32,43,45,460]),([w18,w3,w1,w6,w38,w0],[1,5,7,9,10,12,14,16,26,31,34,139,150,191])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x12_ok : K true stop_T stop_t 4 stop_D4 stop_G5x12 = true := by decide +kernel
noncomputable def stop_G5x13 : List StP := [([w3,w1,w9,w0,0xfffffff0ffffccc0,w2],[1,2,3,4,5,6,7,9,14,18,26,29,44,163,191,0]),([0xfff00000ccc0,w3,w1,w9,w0,w2],[1,2,3,4,5,6,7,9,16,18,26,70,169,171,172,183]),([w77,w3,w1,w9,w0,w2],[1,2,3,4,5,6,7,8,9,14,26,29,70,150,191,0]),([w21,w1,w25,w5,w0,w2],[2,3,4,6,7,10,13,20,54,122,182]),([w23,w3,w1,w0,w27,w7],[1,2,3,4,5,6,8,18,23,38,58,160]),([w1,w85,w32,w0,w40,w2],[1,2,3,4,5,6,12,13,15,17,32,62,161,352,0]),([w3,w1,w6,w0,0xffff333033303330,w2],[1,2,3,4,7,10,11,12,18,27,29,32]),([w41,w1,w99,w5,w0,w2],[1,2,3,4,6,7,10,13,22,30,43,45]),([0xf00ff000000ff00,w4,w1,w68,w0,w2],[1,2,3,6,10,11,20,22,28,34,57]),([0xa0aaaaa0000aaaa,w4,w1,w59,w0,w2],[1,4,6,7,8,11,14,20,23,24,31,65,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x13_ok : K true stop_T stop_t 4 stop_D4 stop_G5x13 = true := by decide +kernel
noncomputable def stop_G5x14 : List StP := [([w33,w1,w5,w0,w8,w7],[1,2,6,8,13,16,17,19,22,150,205]),([w1,w5,w0,w8,w27,w7],[1,2,3,4,6,8,9,13,17,19,38,98,176,0]),([w4,w6,w0,w8,w27,w2],[1,2,5,6,8,9,10,11,13,14,21,0]),([w58,w3,w1,w9,w0,w2],[2,3,4,5,7,8,9,12,14,60,126,145,169,171,203,0]),([w3,w1,0xfff00000ccc00000,w9,w0,w2],[1,2,3,4,5,6,7,8,9,16,26,44,169,171,172,183,0]),([w3,w6,w0,w27,w7],[1,2,3,4,5,8,12,18,23,25,160,379,0]),([w3,w1,w85,w0,w96,w2],[1,2,3,5,6,7,17,18,27,37,40,0]),([w41,w1,w5,w0,w2,w97],[1,2,3,4,6,8,10,11,22,29,62]),([w3,w1,w25,w85,w0,w2],[2,3,4,6,7,10,14,18,20,54,117,140]),([w17,w1,w25,w5,w0,w2],[1,2,3,4,6,7,8,9,10,20,47,54,153]),([w3,w1,w25,w5,w0,0xffffffffff00ff00],[1,2,3,4,6,10,19,20,51,54]),([w13,w3,w1,w36,w0,w7],[1,3,4,7,8,14,16,18,20,22,37,71,110,140,179,0]),([w33,w1,w68,w5,w0,w7],[1,2,6,8,16,17,18,19,22,25,31,0]),([w23,w3,w33,w1,w0,w7],[1,6,8,9,14,16,17,18,20,25,31,58,150]),([w17,w61,w1,w5,w32,w2],[1,3,4,5,8,10,11,15,16,17,19,20,66,267,451]),([0x3330ffff33303330,w3,w1,w6,w0,w2],[1,2,3,4,7,8,10,12,20,29,32,52])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x14_ok : K true stop_T stop_t 4 stop_D4 stop_G5x14 = true := by decide +kernel
noncomputable def stop_G5x15 : List StP := [([w11,w1,w6,w12,w0,w7],[1,2,3,5,7,8,9,12,13,14,15,17,75,150,160,0]),([w3,w1,w9,w12,w0,w7],[2,3,4,5,6,7,8,16,17,18,23,25,26,276,319,0]),([w18,w3,w1,w9,w0],[1,3,4,5,6,7,9,14,18,25,31,37,145,172,191,203,443,486,0]),([w70,w3,w1,w12,w0,w7],[1,2,3,4,5,6,8,9,14,16,17,18,20,21,25,160,203]),([w21,w1,w5,w12,w0,w7],[1,2,3,4,6,7,8,13,15,17,22,27,66,249]),([w3,w1,w60,w12,w0,w7],[1,2,5,8,9,12,16,17,18,20,21,25,27]),([0x3333111033331110,w11,w1,w6,w0,w2],[1,5,9,10,12,13,14,21,27,30,33,43]),([0xffff5550,w11,w4,w1,w6,w0],[1,4,8,9,11,12,13,15,21,27,30,33,40]),([w11,w4,w6,w12,w0,w10],[1,2,5,7,8,9,12,13,14,15,21,32,33,72,456,0]),([w4,w1,w6,w0,w79,w2],[1,2,3,4,11,12,13,21,23,27,33,55,142,0]),([w11,w4,w1,0xfff0fff0fff00000,w0,w2],[1,3,4,5,7,12,13,14,15,17,21,29,46]),([w80,w4,w1,w6,w0,w2],[1,4,6,8,9,11,13,15,19,21,24,33,0]),([w11,w4,w1,w37,w0,w2],[1,3,5,8,11,12,13,14,15,30,56,72]),([w11,w4,w1,0xfff00000fff0fff0,w0,w2],[1,3,4,5,9,12,13,15,21,27,30,33]),([w22,w3,w6,w12,w0,w10],[1,2,5,7,8,9,10,12,14,16,21,28,32,52,198]),([w22,w3,w1,w37,w0,w2],[1,5,10,11,12,14,16,25,31,38,52]),([w31,w50,w3,w4,w1,w2],[1,3,5,8,9,11,12,14,16,34,35,42,0]),([w39,w4,w1,w37,w0,w2],[1,3,4,5,8,9,11,12,13,14,15,30,42,0]),([w17,w4,w1,w37,w0,w2],[1,4,5,6,11,13,14,15,16,24,30,42,56,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x15_ok : K true stop_T stop_t 4 stop_D4 stop_G5x15 = true := by decide +kernel
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G5x0) (BN (BL stop_G5x1) (BL stop_G5x2))) (BN (BL stop_G5x3) (BN (BL (stop_G5x4 ++ stop_G5x5)) (BL stop_G5x6)))) (BL stop_G5x7)) (BN (BL stop_G5x8) (BL stop_G5x9))) (BN (BN (BL stop_G5x10) (BN (BL stop_G5x11) (BL stop_G5x12))) (BN (BN (BL stop_G5x13) (BL stop_G5x14)) (BL stop_G5x15))))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x1_ok) (LL stop_B stop_W stop_I4 stop_G5x2_ok))) (LN (LL stop_B stop_W stop_I4 stop_G5x3_ok) (LN (LA (LL stop_B stop_W stop_I4 stop_G5x4_ok) (LL stop_B stop_W stop_I4 stop_G5x5_ok)) (LL stop_B stop_W stop_I4 stop_G5x6_ok)))) (LL stop_B stop_W stop_I4 stop_G5x7_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x8_ok) (LL stop_B stop_W stop_I4 stop_G5x9_ok))) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x10_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x11_ok) (LL stop_B stop_W stop_I4 stop_G5x12_ok))) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x13_ok) (LL stop_B stop_W stop_I4 stop_G5x14_ok)) (LL stop_B stop_W stop_I4 stop_G5x15_ok))))
noncomputable def stop_G6x0 : List StP := [([w4,w1,w20,w6,w0,w8,w2],[1,2,3,5,6,8,10,11,13,14,15,16,20,21,30,102,167,326]),([w4,w1,w42,w6,w0,w2],[1,2,4,5,6,8,10,11,13,14,20,21,24,30,43,142,165,167,168,170,197,300,482,0]),([w35,w4,w1,w6,w0,w2],[1,2,4,5,6,8,9,11,13,14,19,21,24,30,33,43,167,168,170,185,197,300,483,0]),([w3,w1,w5,w45,w0,w7],[1,2,3,4,8,12,17,18,22,23,25,27,140,143,235,298,304,384,0]),([w3,w1,w36,w0,w7],[1,3,4,7,8,12,14,16,18,20,39,140,150,163,179,184,307,488,516,0]),([w11,w4,w1,w6,w0,w29,w2],[1,2,3,5,9,11,12,13,14,21,27,30,33,68,84,141,144,165,168,190,0]),([w4,w1,w6,w0,w29,w2],[1,2,4,5,6,11,13,14,19,21,23,24,30,33,37,44,142,165,167,168,185,197,296,326,490,0]),([w11,0xaaaf0000aaaf0000,w4,w1,w6,w0,w2],[1,2,3,5,8,9,11,12,13,14,21,27,30,33,87,142,144,296,0]),([w11,w4,w1,w20,w0,w2],[1,2,4,5,11,12,13,14,15,21,24,30,33,43,44,141,142,144,165,167,188,253,492,0]),([w22,w3,0xcccfcccf00000000,w1,w6,w0,w2],[1,2,3,5,7,10,11,12,16,32,36,49,52,141,154,166,202,230]),([w31,w3,w4,w1,w28,w0,w2],[1,2,3,5,7,10,11,12,14,16,18,34,35,42,79,111,263,266,310,0]),([w3,w26,w1,w5,w0,w2,w103],[1,2,3,7,8,10,11,22,45,49,53,140,149,151])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := by decide +kernel
noncomputable def stop_G6x1 : List StP := [([w86,w1,w5,w0,w8,w2],[1,3,6,7,8,9,10,11,13,15,21,22,39,45,49,161,174,196,0]),([w4,w1,w5,w45,w8,w2],[1,3,6,9,10,11,13,21,22,35,39,45,49,161,176,252,267,315,429,0]),([w4,w1,w5,w0,0xffffaaaaf0f0a0a0,w8,w2],[1,2,3,6,8,11,13,21,22,23,27,159,176,0]),([w4,w1,w84,w5,w0,w8,w2],[1,2,3,4,6,8,9,11,13,14,19,20,21,35,146,170,0]),([w4,w1,0xf0f0f0f0fffffafa,w5,w0,w8,w2],[1,2,3,4,6,8,9,11,13,14,19,20,21,35,146,170,0]),([w70,w61,w3,w1,w0,w2,w7],[1,2,3,4,5,6,10,16,17,18,21,81,145,187,202,207,208,219,325]),([w23,w3,w1,w60,w0,w2,w7],[1,4,5,6,8,11,17,23,24,27,31,36,58,114,140,146,163,242]),([w21,w4,w1,w5,w0,w2,w103],[1,2,3,7,8,10,11,17,22,49,53,104,182,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := by decide +kernel
noncomputable def stop_G6x2 : List StP := [([w4,w6,w0,w8,w2,w10],[1,2,4,5,6,7,9,10,13,14,21,28,35,142,146,148,153,155,218,334,0]),([w4,w1,w42,w6,w0,w8,w2],[1,2,3,5,6,8,10,11,13,14,15,16,20,21,30,109,168]),([w3,w1,w84,w5,w0,w7],[1,2,3,4,8,12,17,18,19,20,25,29,51,140,143,160,163,209,306,393,0]),([w11,w4,w1,w6,w0,w2,w83],[1,2,3,4,5,7,8,9,11,12,13,14,15,21,27,33,80,144,165,0]),([w11,w95,w4,w1,w6,w0,w2],[1,4,5,7,9,10,11,12,13,14,15,21,27,28,33,89,141,142,144,165,188,190,0]),([w11,w4,w6,w0,w2,w10],[1,4,5,7,8,12,13,14,15,21,23,28,32,33,72,141,142,185,188,199,354,355,0]),([w22,w3,w1,w6,w0,w2,w69],[1,2,3,5,7,8,9,10,11,14,28,32,36,52,118,141,154,166,230]),([w3,w1,w6,w0,w2,w69],[1,5,7,9,10,11,12,14,18,20,28,31,32,40,145,153,154,155,166,229,230,494,513,0]),([w22,w3,w6,w0,w2,w10],[1,2,4,5,7,8,10,12,14,21,23,28,31,32,52,141,145,153,155,198,258,274,396,0]),([w4,w1,w6,w44,w0,w2],[1,2,4,5,6,10,11,14,16,18,20,21,24,34,35,153,154,170,197,253,309,496,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := by decide +kernel
noncomputable def stop_G6x3 : List StP := [([w1,w6,w0,w8,w2,w7],[1,2,3,4,5,6,7,9,10,13,14,15,17,19,142,146,148,150,154,155,187,200,268,0]),([w1,w5,w0,w8,w7,w10],[1,3,6,9,10,13,15,17,19,20,28,38,39,142,148,158,161,164,215,254,269,0]),([w34,w1,w5,w0,w8,w7],[1,3,4,6,7,9,10,13,15,17,20,36,39,47,148,164,205,238,239,255,270,481,0]),([w26,w1,w5,w0,w8,w2],[1,4,6,7,8,9,10,11,13,21,22,24,35,39,45,161,174,196,272,425,484]),([w4,w1,w5,w45,w0,w8,w2],[1,2,6,8,11,13,21,22,23,27,252,0]),([w73,w1,w5,w0,w8,w2],[1,3,4,6,9,10,13,15,17,22,39,45,48,148,158,164,174,225,239,430,0]),([w4,w1,w36,w0,w8,w2],[1,4,6,10,11,13,14,16,20,24,35,36,39,48,161,170,179,184,206,271,338,0]),([w4,w1,0xff00ff00ffffffaa,w0,w8,w2],[1,2,6,10,11,13,14,16,20,28,35,36,40,48,161,170,179,257,507,0]),([w11,w1,w6,w0,w2,w7],[1,2,3,4,5,7,8,9,12,13,14,15,17,27,142,150,163,188,190,199,228,234,510,0]),([w3,w6,w0,w7,w10],[1,2,3,5,10,12,16,18,23,25,26,28,142,145,148,153,155,198,212,254,273,303,0]),([w3,w1,w9,w6,w0,w2,w7],[1,2,3,4,5,7,8,9,16,17,19,145,146,154,163,166,207,261,274,0]),([w3,w1,w9,w0,w2,w7],[1,2,3,4,5,7,10,14,17,18,25,29,60,145,155,163,166,169,171,181,187,202,207,219,262,343,0]),([w23,w3,w1,w0,0xffff00ffffff00cc,w2,w7],[1,2,4,5,6,8,9,11,17,18,20,24,31,58,108,140,146,349]),([w57,w3,w4,w1,w0,w2],[1,2,4,5,10,11,12,16,18,23,24,27,32,36,144,328,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := by decide +kernel
noncomputable def stop_G6x4 : List StP := [([w61,w1,w5,w0,w8,w2,w7],[1,2,3,4,5,6,9,10,13,15,17,19,20,21,81,82,146,158,161,215,0]),([w100,w86,w1,w5,w0,w8,w2],[1,2,3,7,8,9,11,13,15,22,28,41,45,85,97,158]),([w4,0xf0f0a0a0ffffaaaa,w1,w5,w0,w8,w2],[1,2,3,6,8,11,13,16,20,21,35,47,146,170,0]),([w4,w1,w5,w0,w8,w66,w2],[1,2,3,6,8,9,11,13,15,19,21,27,28,152,176,0]),([w3,w1,w20,w6,w0,w2,w7],[1,3,4,5,7,8,9,10,12,14,16,17,18,20,31,44,142,145,162,0]),([w31,w3,w1,w6,w0,w2,w7],[1,3,4,5,7,8,9,12,14,16,17,18,19,31,90,142,145,162,163,0]),([w21,w1,w5,w0,w2,w7],[1,2,3,4,7,10,12,13,15,17,22,27,54,148,158,178,182,200,445,0]),([w23,w34,w3,w1,w0,w7],[1,2,3,4,6,10,11,14,16,17,18,20,24,25,36,58,140,150,208,237,255,261,387,0]),([w23,w3,w1,0xff000000ff330000,w0,w2,w7],[1,2,4,8,9,10,11,14,17,18,20,24,31,44,58,140,146,223,452,0]),([w3,w4,w20,w6,w0,w2,w10],[1,2,3,4,5,7,8,10,12,14,16,18,21,35,44,142,155,162,0]),([w31,w3,w4,w6,w0,w2,w10],[1,2,3,4,5,7,8,12,14,16,18,21,35,42,45,141,142,155,162,263,0]),([w4,w1,w20,w6,w44,w0,w2],[1,2,3,5,6,8,10,11,14,16,18,20,21,34,35,44,142,167]),([w4,w1,w5,w45,w0,0xffffaaaafafaaaaa,w2],[1,2,3,6,8,11,13,21,22,23,27,159,176,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := by decide +kernel
noncomputable def stop_G6x5 : List StP := [([w100,w1,w5,w0,w8,w2,w7],[1,2,3,4,6,7,9,10,13,15,17,19,20,22,85,96,161,164,174,0]),([w23,w1,w0,w8,w2,w7],[1,2,3,4,6,9,10,11,13,14,15,17,20,40,82,146,161,223,240,329,330,0]),([w1,w5,w0,w78,w8,w2,w7],[1,2,3,4,6,10,11,13,15,17,20,27,47,106,158,161,224,251,0]),([w22,w1,w6,w0,w8,w2],[1,2,4,5,6,7,8,9,10,11,14,15,21,24,33,36,154,165,170,200,232,258,0]),([w4,w1,w28,w6,w0,w8,w2],[1,2,3,5,6,7,8,9,10,11,15,17,19,49,55,146,154,167,169,218,0]),([w101,w4,w1,w6,w0,w8,w2],[1,2,3,5,6,7,8,9,10,11,15,17,20,33,49,95,146,154,155,218,0]),([w3,w1,w9,w6,w0,w2],[1,2,3,4,5,7,8,9,12,14,16,19,25,55,145,150,153,154,163,166,181,183,207,229,262,0]),([w3,w1,w9,w0,w2],[1,2,3,4,5,7,8,12,14,25,26,29,145,163,169,171,172,181,183,207,262,0]),([w56,w3,w1,w6,w0,w2],[1,2,3,4,5,7,10,11,12,14,16,18,20,25,145,150,155,163,166,181,229,230,260,487,0]),([w70,w3,w1,w0,w2,w7],[1,2,3,4,5,10,11,12,14,16,17,18,20,25,145,155,163,181,187,202,208,242,0]),([w3,w1,w60,w0,w2,w7],[1,2,3,4,5,10,11,12,17,18,25,27,29,36,163,202,208,219,242,282,325,328,0]),([w1,w5,w0,w40,w2,w7],[1,3,4,9,10,11,12,13,15,17,22,27,39,158,161,174,178,200,222,251,0]),([w11,w4,w1,w28,w0,w2],[1,2,4,5,7,11,12,13,14,24,30,33,57,72,141,142,144,165,185,188,308,493,0]),([w3,w4,w28,w6,w0,w10],[1,4,5,8,10,11,12,21,23,26,28,29,31,32,34,91,141,162,241,398,514,0]),([w3,w1,w6,w38,w0,w2],[1,2,3,4,5,7,9,10,12,14,16,19,34,65,150,153,154,162,163,169,181,187,229,461,499,0]),([w21,w26,w1,w5,w0,w2],[1,2,4,7,8,10,11,12,13,22,24,32,35,53,64,141,173,272,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := by decide +kernel
noncomputable def stop_G6x6 : List StP := [([w18,w13,w4,w1,w5,w8,w2],[1,2,3,4,6,7,9,10,11,13,15,16,19,22,35,39,41,59,74,335,0]),([w18,w13,w3,w1,w5,w0,w7],[1,2,3,4,8,12,16,17,18,19,20,22,25,37,112,140,143,160,194,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := by decide +kernel
noncomputable def stop_G6x7 : List StP := [([w1,w5,w0,w43,w8,w7],[1,3,4,6,7,8,9,13,15,17,22,27,28,39,164,195,201,216,250,299,505,0]),([w49,w1,w5,w0,w8,w7],[1,3,4,6,8,13,15,16,17,19,20,22,39,40,150,158,161,164,178,194,201,216,224,257,0]),([w4,w1,w6,w0,w43,w8,w2],[1,2,3,4,5,6,7,9,10,11,13,15,19,28,89,148,154,0]),([w49,w4,w1,w6,w0,w8,w2],[1,2,3,4,5,6,7,10,11,13,14,15,16,19,80,155,170,0]),([w4,w1,w5,w0,w43,w8,w10],[1,3,4,6,7,9,10,11,13,15,19,20,21,27,28,39,152,0]),([w49,w34,w4,w1,w5,w0,w8],[1,2,3,4,6,7,10,11,13,16,19,20,21,22,35,48,94,0]),([w1,w5,w0,w8,w30,w2],[1,4,6,8,9,10,11,13,17,22,24,27,35,39,158,164,217,226,259,0]),([w1,w5,w0,w8,w67,w2],[1,3,6,8,9,10,11,13,15,17,22,27,39,49,158,164,226,0]),([w13,w3,w1,w25,w5,w0,w2],[1,2,3,4,7,10,18,19,20,22,37,50,149,160,173,236,0]),([w13,w3,w1,w5,w12,w0,w7],[1,2,3,4,6,7,8,9,17,18,19,20,22,23,25,37,50,140,143,160,195,0]),([w4,w1,w6,w0,w74,w2],[1,4,5,9,10,11,12,13,14,15,19,24,32,34,153,154,162,168,311,321,361,362,0]),([w3,w1,w6,w0,w30,w2],[1,2,4,5,8,10,11,12,14,18,19,24,25,43,153,154,162,166,187,243,259,264,404,0]),([w75,w4,w1,w6,w0,w2],[1,2,4,5,6,10,11,14,16,18,19,24,32,34,56,145,153,154,155,168,313,322,365,366,0]),([w3,w98,w1,w6,w0,w2],[1,2,3,4,5,10,12,14,18,19,30,32,43,153,154,162,166,167,187,231,285,408,503,0]),([w3,w1,w5,w0,w30,w10],[1,2,3,8,10,11,12,18,19,20,23,25,27,28,143,264,415,469,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := by decide +kernel
noncomputable def stop_G6x8 : List StP := [([w13,w1,w5,w0,w8,w2,w7],[1,2,3,4,6,7,9,10,13,15,17,19,20,22,74,161,164,174,204,0]),([w13,w26,w1,w5,w0,w8,w2],[1,2,3,4,6,7,8,9,11,13,22,35,41,45,74,158,233]),([w34,w3,w1,w5,w32,w0,w7],[1,2,3,4,6,9,10,11,17,18,20,36,46,51,143,148,160,205,245,388,449,0]),([w61,w3,w1,w5,w32,w0,w2],[1,2,3,4,6,9,10,11,17,18,20,21,22,61,73,76,140,148,256,348,0]),([w1,w5,w32,w0,w40,w2,w7],[1,2,3,4,10,11,12,13,15,17,22,27,73,161,217,222,353,0]),([w13,w3,w1,w99,w5,w0,w2],[1,2,3,4,7,10,18,19,20,22,23,34,37,50,143,149,160,193,0]),([w13,w3,w4,w1,w36,w0,w2],[1,4,7,8,11,14,16,22,24,39,41,50,56,65,140,179,515,0]),([w3,w4,w33,w1,w59,w0,w2],[1,3,10,11,12,14,16,18,20,23,31,32,156,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := by decide +kernel
noncomputable def stop_G6x9 : List StP := [([w1,w5,w32,w0,w8,w2,w7],[1,2,3,4,6,10,11,13,15,17,20,27,47,116,158,161,201,217,256,509]),([w58,w3,w1,w6,w0,w2,w7],[1,2,3,4,5,6,7,9,10,14,17,18,19,70,145,148,154,192,236,292,0]),([w23,w3,w1,w0,w102,w2,w7],[1,2,3,4,5,6,10,11,14,16,17,18,37,45,58,83,140,237]),([w3,w1,w5,w0,w96,w2,w7],[1,2,3,6,10,11,17,18,19,22,27,37,40,143,151,0]),([w13,w21,w1,w5,w0,w2,w7],[1,2,3,4,6,7,10,13,15,17,20,22,27,50,54,160,279,0]),([0xf0f00000c0c0000,w3,w1,w5,w0,w2,w7],[1,2,3,4,6,10,11,16,17,18,20,22,27,37,51,142,143,151,178,193]),([w13,w3,w1,w5,w0,w2,w97],[1,2,3,4,6,7,10,11,16,18,20,22,27,37,50,140,160,193,0]),([w3,w1,w25,w5,w0,w2,w7],[1,2,3,4,7,10,17,18,20,37,51,143,151,0]),([w3,w33,w1,w5,w0,w7],[1,2,3,4,8,12,17,18,20,25,29,31,51,140,143,163,209,245,280,385,447,0]),([w58,w34,w3,w1,w5,w0,w7],[1,2,3,4,6,7,9,10,17,18,20,36,48,51,70,143,280,389,0]),([w3,w1,w5,w0,0xfffff0f0fcfcf0f0,w2,w7],[1,2,3,4,10,11,12,16,17,18,19,27,37,107,140,143,149,160,0]),([w3,w1,0xf0f0fffff0f0fcfc,w5,w0,w2,w7],[1,2,3,4,6,7,10,16,17,18,19,20,36,37,50,60,61,140,142,143,149,178,193,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := by decide +kernel
noncomputable def stop_G6x10 : List StP := [([w1,w5,w12,w0,w8,w7],[1,2,3,4,6,7,8,9,13,15,17,20,27,39,47,164,177,195,216,217,250,314,332,508,0]),([w18,w1,w5,w0,w8,w7],[1,2,3,4,6,8,13,15,16,17,19,20,22,158,161,164,175,184,194,201,224,333,0]),([w4,w1,w6,w12,w0,w8,w2],[1,2,3,5,6,7,9,10,11,13,14,15,19,46,49,148,154,286,0]),([w4,w1,w5,w12,w0,w8,w10],[1,2,3,6,7,9,10,11,13,15,19,20,21,27,28,152,374,0]),([w18,w3,w1,w6,w0,w7],[1,2,3,4,5,8,12,14,17,18,19,25,31,37,145,150,153,154,162,163,184,192,194,209,277,324,0]),([w22,w3,w1,w6,w0,0xffff3330ffff3330,w2],[1,2,3,5,6,7,9,10,18,21,29,36,49,52,70,141,154,458,0]),([w3,w4,w1,w20,w6,w12,w2],[1,2,3,4,5,7,8,10,11,12,16,18,20,23,35,46,134,141,144,0]),([w31,w3,w4,w1,w6,w12,w2],[1,2,3,4,5,7,8,11,12,16,18,19,23,29,35,46,79,141,144,266,0]),([w101,w3,w4,w1,w6,w12,w0],[1,2,3,4,5,7,8,10,11,12,16,20,21,23,34,46,65,141,177,0]),([w3,w4,w1,0xfff0fff0fff00000,w6,w0,w2],[1,3,4,5,7,8,10,12,14,16,21,29,34,35,36,46,145,0]),([w3,w4,w1,w37,w6,w0,w2],[1,3,5,8,11,12,14,16,19,29,34,35,142,145,168,0]),([w3,w4,w1,0xfff00000fff0fff0,w6,w0,w2],[1,2,3,5,6,7,8,10,16,20,21,34,49,125,147,153,156,166,0]),([w18,w3,w73,w1,w5,w0],[1,2,3,4,6,8,18,19,22,25,29,31,37,48,61,64,140,143,209,417,473,512,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := by decide +kernel
noncomputable def stop_G6x11 : List StP := [([w4,w33,w1,w5,w0,w8,w2],[1,2,6,8,11,13,16,20,21,47,146,170,289,0]),([w4,w1,w5,w0,w8,w27,w2],[1,2,3,4,6,8,9,11,13,15,19,21,27,101,176,0]),([w3,w1,w6,w32,w0,w2,w7],[1,2,3,4,5,6,9,10,11,14,17,18,19,73,142,145,148,153,166,192,380,0]),([w3,w1,w25,w5,w0,w2],[1,2,3,4,7,10,12,18,20,22,25,54,77,151,160,193,236,0]),([w23,w13,w3,w1,w0,w2,w7],[1,2,3,4,5,6,10,11,14,16,17,18,20,37,50,140,149,223,237,0]),([w3,0xf0f00000f3f30000,w1,w5,w0,w2,w7],[1,2,3,4,8,10,11,12,17,19,20,22,23,31,140,142,143,146,163,178]),([w3,w1,w5,w0,w27,w7],[1,2,3,4,8,12,17,18,19,23,25,27,38,140,143,160,235,281,351,392,453,0]),([w3,w4,w6,w0,w27,w2],[1,2,4,5,10,11,12,14,18,23,24,32,37,141,147,156,162,363,405,0]),([w3,w4,0xf0f0fffff0f0f0f0,w6,w0,w2],[1,2,4,5,8,10,12,14,18,23,28,30,32,37,141,147,156,162,167,367,409]),([w21,w4,w1,w88,w5,w0,w2],[1,2,3,6,7,8,10,11,17,20,49,51,53,182,0]),([w3,w26,w1,w88,w5,w0,w2],[1,2,3,7,8,10,11,22,23,41,49,53,149,173,0]),([w87,w13,w3,w1,w5,w0,w2],[1,2,3,4,7,8,9,11,12,16,18,20,21,22,27,50,140,151,173,0]),([w13,w4,w1,w5,w0,w74,w2],[1,2,3,4,8,9,11,12,13,15,19,20,22,34,50,157,222,412,0]),([w13,w75,w4,w1,w5,w0,w2],[1,2,4,8,11,16,19,22,24,34,41,56,65,74,140,157,413,0]),([w4,w33,w1,w68,w5,w0,w2],[1,2,6,8,11,18,20,21,29,31,47,159,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := by decide +kernel
noncomputable def stop_G6x12 : List StP := [([w61,w3,w1,w5,w12,w0,w7],[1,2,3,4,6,8,16,17,18,19,20,21,23,25,51,61,81,143,160,177,281,0]),([w23,w3,w1,w12,w0,w7],[1,2,3,4,5,6,8,9,16,17,18,23,24,25,27,48,58,140,150,177,237,305,391,0]),([w62,w11,w4,w1,w6,w0,w2],[1,2,3,5,6,8,11,13,15,21,23,27,30,33,49,59,141,144,190,234,0]),([w62,w22,w3,w1,w6,w0,w2],[1,2,3,5,6,7,8,11,16,23,32,36,49,52,63,124,141,166,232,0]),([w18,w3,w4,w1,w28,w6,w0],[1,2,3,4,5,7,8,10,11,12,14,16,19,21,29,34,35,144,191,206,0]),([w3,w4,w1,w6,0xffff0000000f0000,w0,w2],[1,2,3,4,5,8,11,12,16,20,23,34,65,141,142,145,147,153,166,168]),([w3,w4,w1,w37,w0,w2],[1,4,5,10,11,12,14,18,24,31,34,42,56,145,155,156,266,502,0]),([w21,w4,w1,w5,w12,w0,w2],[1,2,3,6,7,10,11,13,15,22,27,46,49,66,157,182,252,0]),([w18,w21,w4,w1,w5,w0,w2],[1,2,3,4,7,10,11,12,13,15,16,20,51,59,141,157,289,0]),([w3,w26,w1,w5,w12,w0,w2],[1,2,3,4,7,10,11,12,18,22,23,37,46,64,140,149,196,0]),([w18,w3,w26,w1,w5,w0,w2],[1,2,3,4,7,10,11,12,18,22,35,37,64,92,140,141,196,233,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := by decide +kernel
noncomputable def stop_G6x13 : List StP := [([w18,w4,w1,w6,w0,w8,w2],[1,2,3,4,5,6,7,10,11,13,14,15,16,19,59,155,170,287,0]),([w18,w34,w4,w1,w5,w0,w8],[1,2,3,4,6,7,10,11,13,15,16,19,20,21,22,48,59,376,0]),([w3,w1,w6,w12,w0,w7],[1,2,3,4,5,7,8,12,14,16,17,18,19,23,25,150,162,177,195,220,221,235,243,511,0]),([w11,w4,w1,w6,w12,w0,w2],[1,2,3,4,5,7,8,11,12,13,15,23,27,33,46,141,144,168,188,190,234,0]),([w11,w4,w1,w6,w0,w2,w89],[1,2,3,4,5,8,11,12,13,14,15,21,27,29,30,33,46,144,0]),([w18,w11,w4,w1,w6,w0,w2],[1,2,3,4,5,7,8,11,12,13,14,15,27,29,33,59,144,168,199,0]),([w22,w3,0xcccf0000cccf0000,w1,w6,w0,w2],[1,2,4,5,6,7,8,9,10,24,29,32,36,52,73,141,154,165,459,0]),([w22,w3,w1,w6,w12,w0,w2],[1,2,3,4,5,7,8,10,11,12,16,23,36,46,52,141,165,166,232,0]),([w22,w3,w1,w6,w0,w2,w89],[1,2,3,4,5,7,8,10,11,12,14,16,21,31,36,46,52]),([w18,w22,w3,w1,w6,w0,w2],[1,2,3,4,5,7,8,10,11,12,14,16,31,36,52,63,144,145,165,0]),([w3,w4,w6,w12,w0,w10],[1,2,3,5,7,10,12,14,16,18,21,23,28,32,162,177,227,320,356,357,399,0]),([w62,w3,w4,w1,w20,w6,w2],[1,2,3,4,5,8,10,11,12,16,18,20,21,23,29,34,35,141,0]),([w50,w3,w4,w1,w6,w0,w2],[1,2,3,5,8,10,11,12,14,18,19,29,34,142,168,310,0]),([0xfff0fff0fff0,w3,w4,w1,w6,w0,w2],[1,2,3,4,5,8,11,12,16,18,27,34,79,142,147,153,156,166,168,0]),([w13,w3,w1,w5,w0,w30,w2],[1,2,4,8,9,11,18,19,22,23,24,25,41,50,149,226,245,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := by decide +kernel
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BL stop_G6x4) (BL stop_G6x5))) (BL stop_G6x6)) (BL stop_G6x7)) (BN (BN (BN (BL stop_G6x8) (BL stop_G6x9)) (BL stop_G6x10)) (BN (BL stop_G6x11) (BN (BL stop_G6x12) (BL stop_G6x13)))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x2_ok) (LL stop_B stop_W stop_I5 stop_G6x3_ok))) (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok))) (LL stop_B stop_W stop_I5 stop_G6x6_ok)) (LL stop_B stop_W stop_I5 stop_G6x7_ok)) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x8_ok) (LL stop_B stop_W stop_I5 stop_G6x9_ok)) (LL stop_B stop_W stop_I5 stop_G6x10_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x11_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x12_ok) (LL stop_B stop_W stop_I5 stop_G6x13_ok)))))
noncomputable def stop_G7x0 : List StP := [([w1,w5,w0,w8,w2,w7],[1,3,4,6,7,9,10,13,15,17,22,27,39,146,148,158,161,164,174,175,178,204,331,0]),([w100,w4,w1,w5,w0,w8,w2],[1,3,4,6,9,10,11,13,19,21,22,30,35,39,41,85,97,146,148,152,157,158,159,161,164,170,174,186,336,427,0]),([w4,w1,w5,w0,w8,w2,w10],[1,6,7,9,10,13,19,20,21,26,28,35,39,40,45,48,146,148,152,157,158,161,164,186,215,238,269,288,337,428,0]),([w34,w4,w1,w5,w0,w8,w2],[1,4,6,7,9,10,13,20,21,24,35,36,39,47,48,88,146,148,152,157,158,164,186,215,225,238,239,270,431,0]),([w3,w1,w6,w0,w2,w7],[1,2,3,4,5,7,10,12,14,16,17,18,19,25,142,145,146,148,154,162,163,166,180,341,378,0]),([w3,w1,w5,w0,w7,w10],[1,2,3,10,12,17,18,19,20,23,25,27,28,140,142,143,148,151,180,254,303,383,0]),([w34,w3,w1,w5,w0,w7],[1,2,3,4,7,10,12,17,18,20,25,29,36,51,140,143,148,180,205,246,255,261,347,386,0]),([w3,w4,w6,w0,w2,w10],[1,4,5,7,10,12,14,18,21,23,28,31,32,141,142,145,147,153,155,156,162,273,397,0]),([w3,w4,w1,w20,w6,w0,w2],[1,2,4,5,8,10,11,12,14,16,18,20,21,24,34,35,44,141,142,144,145,147,153,156,162,165,167,253,309,358,497,0]),([w31,w3,w4,w1,w6,w0,w2],[1,2,4,5,8,11,12,14,16,18,19,21,24,34,35,79,141,142,144,145,147,153,156,162,165,166,167,263,359,401,498,0]),([w21,w4,w1,w5,w0,w2],[1,2,4,10,11,12,13,15,22,24,30,32,53,104,141,148,152,157,159,182,186,465,0]),([w3,w26,w1,w5,w0,w2],[1,2,4,7,8,10,11,12,18,22,24,32,57,64,140,141,149,196,233,323,466,517,0]),([w3,w4,w1,w5,w45,w0,w2],[1,2,4,10,11,12,18,22,23,24,32,69,140,141,143,144,147,149,151,156,157,159,210,416,471,0]),([w3,w73,w1,w5,w0,w2],[1,2,3,4,10,12,18,22,25,29,48,64,141,143,148,149,151,180,225,472,0]),([w3,w4,w1,w84,w5,w0,w2],[1,2,4,10,11,12,18,19,20,24,32,51,57,140,141,143,144,147,149,151,152,156,157,159,211,422,0]),([w3,w4,w1,w36,w0,w2],[1,4,10,11,12,14,18,20,24,31,36,66,67,140,144,179,423,504,518,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := by decide +kernel
noncomputable def stop_G7x1 : List StP := [([w4,w1,w6,w0,w8,w2],[1,2,4,5,6,9,10,11,13,14,19,21,24,30,35,146,148,154,165,167,168,170,186,200,268,0]),([w61,w3,w1,w5,w0,w2,w7],[1,2,3,4,6,10,17,18,20,21,22,25,29,61,76,81,140,142,143,146,148,149,151,175,178,180,246,390,450,0]),([w23,w3,w1,w0,w2,w7],[1,2,3,4,5,6,10,11,16,17,18,25,27,40,58,140,146,149,163,208,223,350,0]),([w11,w4,w1,w6,w0,w2],[1,4,5,8,9,11,12,13,14,15,21,24,27,30,33,141,144,165,168,185,190,234,293,491,0]),([w22,w3,w1,w6,w0,w2],[1,2,4,5,7,8,10,11,12,14,16,24,32,36,52,141,144,154,165,166,232,258,284,495,0]),([w3,w4,w1,w28,w6,w0,w2],[1,2,4,5,7,8,10,11,12,14,16,19,24,34,55,56,141,142,144,147,153,154,156,162,167,168,169,181,308,402,462,500,0]),([w101,w3,w4,w1,w6,w0,w2],[1,2,4,5,7,8,9,10,11,12,14,16,20,24,34,65,95,141,142,144,145,147,153,154,155,156,162,167,168,360,403,463,0]),([w13,w3,w4,w1,w88,w5,w0,w2],[1,2,3,7,8,10,11,18,19,22,23,34,41,49,50,53,140,141,143,173,193,411,0]),([0xf0f0f0f0f0f0000,w3,w4,w1,w5,w0,w2],[1,2,4,10,12,18,19,22,24,34,36,48,57,140,141,143,144,147,149,151,152,156,157,159])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := by decide +kernel
noncomputable def stop_G7x2 : List StP := [([w13,w3,w4,w1,w5,w12,w0,w2],[1,4,7,9,10,11,18,19,22,23,24,37,39,41,46,50,140,141,143,147,152,173,0]),([w18,w13,w3,w4,w1,w5,w0,w2],[1,2,3,4,7,10,11,12,16,18,19,20,22,37,92,123,140,141,143,147,152,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := by decide +kernel
noncomputable def stop_G7x3 : List StP := [([w4,w1,w5,w0,w43,w8,w2],[1,3,4,6,7,9,10,11,13,22,28,35,39,45,89,146,148,152,157,158,159,164,174,299,339,432,0]),([w49,w4,w1,w5,w0,w8,w2],[1,3,6,7,10,11,13,16,19,22,35,39,40,45,49,80,146,148,152,157,158,159,161,164,170,174,257,340,433,0]),([w4,w1,w5,w0,w74,w2],[1,4,9,10,11,12,13,15,22,24,32,34,39,45,143,152,157,159,222,311,321,0]),([w3,w1,w5,w0,w30,w2],[1,2,4,8,10,11,12,18,22,24,25,27,57,143,149,151,175,226,259,264,477,0]),([w75,w4,w1,w5,w0,w2],[1,2,4,6,10,11,18,20,24,32,34,36,47,57,140,152,157,159,313,322,0]),([w3,w98,w1,w5,w0,w2],[1,2,3,4,10,12,18,22,34,48,57,69,143,149,151,152,231,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := by decide +kernel
noncomputable def stop_G7x4 : List StP := [([w13,w4,w1,w5,w0,w8,w2],[1,2,4,6,9,10,11,13,15,19,21,22,24,30,39,41,74,146,148,152,158,161,164,173,186,373,426,485,0]),([w4,w1,w5,w12,w0,w8,w2],[1,2,4,6,7,9,10,11,13,15,24,27,39,41,46,47,146,148,152,158,164,177,201,227,290,315,0]),([w3,w1,w5,w0,w102,w2,w7],[1,2,3,4,7,10,12,16,17,18,20,25,27,47,54,83,140,142,143,146,148,149,175,180,244,278,345,381,444,0]),([w13,w3,w1,w5,w0,w2,w7],[1,2,3,4,7,10,12,16,17,18,19,20,22,25,50,54,140,142,143,146,148,149,160,173,175,180,204,244,346,382,446,0]),([w18,w3,w1,w5,w0,w7],[1,2,3,4,6,8,17,18,20,22,25,31,54,61,76,140,143,151,175,184,194,209,250,307,0]),([w58,w3,w1,w5,w0,w2,w7],[1,2,3,4,6,7,9,10,17,18,20,22,25,27,39,61,70,140,142,143,146,148,149,151,163,175,178,236,292,394,455,0]),([w13,w21,w4,w1,w5,w0,w2],[1,2,4,10,11,12,13,15,22,24,27,30,32,41,50,53,141,148,152,159,182,297,0]),([w13,w3,w26,w1,w5,w0,w2],[1,2,4,7,8,10,11,12,18,22,23,24,32,41,45,50,53,141,151,173,196,233,323,0]),([w3,w4,w33,w1,w5,w0,w2],[1,2,4,10,11,12,18,24,29,32,35,41,51,140,141,143,144,147,149,151,156,157,159,211,368,418,474,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := by decide +kernel
noncomputable def stop_G7x5 : List StP := [([w18,w4,w1,w5,w0,w8,w2],[1,2,4,6,7,10,11,13,15,16,24,35,41,47,59,146,148,152,158,161,164,184,206,216,291,0]),([w3,w1,w5,w12,w0,w7],[1,2,3,4,6,7,8,16,17,18,22,23,25,27,61,140,143,175,177,195,224,235,247,283,305,0]),([w3,w1,w5,w32,w0,w2,w7],[1,2,3,4,6,9,10,11,17,18,22,25,27,39,73,140,142,143,146,148,149,151,175,204,247,251,256,454,489,0]),([w3,w4,w1,w6,w12,w0,w2],[1,2,4,5,7,10,11,12,14,16,18,19,23,24,46,141,142,144,147,153,154,162,165,167,192,210,220,221,227,243,287,0]),([w3,w4,w1,w6,w0,w2,w89],[1,2,4,5,10,11,12,14,18,19,24,30,31,32,46,56,141,142,144,145,147,153,155,162,167,220,221,248,312,364,406,501,0]),([w18,w3,w4,w1,w6,w0,w2],[1,2,4,5,7,10,11,12,14,18,19,24,31,56,63,141,142,144,145,147,153,155,162,165,167,192,206,211,220,248,277,286,0]),([w62,w3,w4,w1,w6,w0,w2],[1,2,4,5,8,10,11,12,14,16,18,19,23,24,30,32,63,141,142,144,147,153,154,162,167,192,221,231,248,285,320,407,0]),([w13,w3,w4,w1,w5,w0,w2,w103],[1,2,3,7,10,11,16,18,22,27,34,41,49,50,53,140,141,143,173,410,0]),([w3,w4,w1,w5,w12,w0,w10],[1,2,3,7,10,11,12,16,18,19,21,23,27,28,41,67,140,143,147,152,177,210,414,470,0]),([w18,w34,w3,w4,w1,w5,w0],[1,2,4,7,10,11,12,18,20,21,24,31,36,51,53,67,140,143,147,152,184,211,420,476,0]),([w3,w4,w1,w5,w0,w27,w2],[1,2,4,10,11,12,18,19,23,24,27,32,37,45,140,141,143,144,147,149,151,156,157,159,210,369,421,0]),([w3,w4,w1,0xf0f0fffff0f0f0f0,w5,w0,w2],[1,2,8,10,12,18,19,20,23,28,34,37,40,41,48,141,143,144,147,149,151,152,156,157,159,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := by decide +kernel
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BL stop_G7x2)) (BL stop_G7x3)) (BN (BL stop_G7x4) (BL stop_G7x5)))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LL stop_B stop_W stop_I6 stop_G7x2_ok)) (LL stop_B stop_W stop_I6 stop_G7x3_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LL stop_B stop_W stop_I6 stop_G7x5_ok)))
noncomputable def stop_G8x0 : List StP := [([w4,w1,w5,w0,w8,w2],[1,4,6,9,10,11,13,21,22,24,30,35,39,45,146,152,157,158,159,186,424,0]),([w3,w1,w5,w0,w2,w7],[1,2,3,4,7,10,12,17,18,22,25,27,29,140,143,146,149,151,180,204,377,434,0]),([w3,w4,w1,w6,w0,w2],[1,2,4,5,9,10,11,12,14,16,18,19,21,24,34,144,147,154,156,165,284,293,0]),([w3,w4,w1,w5,w0,w102,w2],[1,2,4,10,11,12,16,18,20,21,24,34,47,53,69,83,140,141,143,144,147,149,151,152,156,157,159,244,464,0]),([w13,w3,w4,w1,w5,w0,w2],[1,2,4,10,11,12,16,18,19,21,22,24,34,41,50,53,140,141,143,144,147,149,151,152,156,157,159,173,278,297,467,0]),([w3,w4,w1,w5,w0,w2,w10],[1,2,7,10,12,18,19,20,21,23,26,28,31,40,67,69,140,141,143,144,147,149,151,152,156,157,159,288,468,0]),([w34,w3,w4,w1,w5,w0,w2],[1,2,4,7,10,12,18,20,21,24,36,51,57,67,88,140,141,143,144,147,149,151,152,156,157,159,225,246,419,475,0]),([w3,w4,w1,w5,w12,w0,w2],[1,2,4,7,10,11,12,16,18,22,23,24,46,69,140,143,144,147,149,151,152,156,157,159,210,227,247,291,478,0]),([w3,w4,w1,w5,w0,w2,w89],[1,2,4,10,11,12,18,22,24,31,34,46,48,53,69,140,143,144,147,149,151,152,156,157,159,312,0]),([w18,w3,w4,w1,w5,w0,w2],[1,2,4,7,10,11,12,18,22,24,31,41,53,63,76,140,143,144,147,149,151,152,156,157,159,206,211,290,479,0]),([w62,w3,w4,w1,w5,w0,w2],[1,2,4,8,10,11,12,16,18,20,23,24,34,36,48,51,63,140,143,144,147,149,151,152,156,157,159,231,283,480,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := by decide +kernel
noncomputable def stop_D8 : BTree StP := (BL stop_G8x0)
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LL stop_B stop_W stop_I7 stop_G8x0_ok)
noncomputable def stop_G9x0 : List StP := [([w3,w4,w1,w5,w0,w2],[1,2,4,10,11,12,18,21,22,24,34,57,69,147,151,156,159,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := by decide +kernel
noncomputable def stop_D9 : BTree StP := (BL stop_G9x0)
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_G9x0_ok)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (4315927544878160 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xf555030305450
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨4, by decide⟩
    let r1 : Row := ⟨5, by decide⟩
    let r2 : Row := ⟨21, by decide⟩
    let r3 : Row := ⟨23, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  omega

def witness : Circuit := ⟨[⟨.or, [0,4]⟩,⟨.or, [1,5]⟩,⟨.or, [2,3]⟩,⟨.or, [2,5]⟩,⟨.and, [8,7]⟩,⟨.or, [2,10]⟩,⟨.not, [10]⟩,⟨.and, [4,12]⟩,⟨.and, [13,9]⟩,⟨.not, [6]⟩,⟨.and, [11,15]⟩,⟨.or, [16,14]⟩], 17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_132873__k12

theorem PEqualNP.Outside.V_meta_132873__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4315927544878160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4315927544878160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132873__k12.LB.upper, PEqualNP.Outside.V_meta_132873__k12.LB.lower⟩

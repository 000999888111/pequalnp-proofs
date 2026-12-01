import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_108334__k10_aux
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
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

def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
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

abbrev Row := Fin 128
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

def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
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
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (o : Nat) : ∃ e, e < 4 ∧ ∀ a b, bin o a b = bin e a b := by
  by_cases h : o < 4
  · exact ⟨o,h,fun _ _ => rfl⟩
  · refine ⟨3,by omega,fun a b => ?_⟩
    have h0 : o ≠ 0 := by omega
    have h1 : o ≠ 1 := by omega
    have h2 : o ≠ 2 := by omega
    simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (R : List Nat) (T L : Nat) : Prop := Lower true (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice true (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

structure BaseP (T : Nat) (R : List Nat) : Prop where
  lt : T < 2^128
  plain : plainWord (W T) = true
  nodup : (rootsW R).Nodup
  plainR : (rootsW R).all plainWord = true
  ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a
  prop : proper (W T)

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

theorem lowOf {T R E K} (hB : baseOK T R E = true) (h : Impossible true (W T) K (rootsW R).toFinset) :
    LowN R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN R T (K+1) := by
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
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN R T (d,L,vs) := by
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

def av (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool (P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available true bank (RF f v)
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
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS f bank P)
    (h : av d P v = true) : Available true bank (RF f v) := by
  simp only [av,Bool.or_eq_true,List.any_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | h⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [←Nat.eq_of_beq_eq_true h]
    exact hP x hx
  · have e := hP x hx
    rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv rfl e
    rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {f : Row → Row} {roots bank p P} (o a b : Nat) (hr : Reach true roots p bank) (hP : PS f bank P)
    (ha : Available true bank (RF f a)) (hb : Available true bank (RF f b)) :
    ∃ next, Reach true roots (p+1) next ∧ PS f next P ∧ Available true next (RF f (nb o a b)) ∧
      ∀ v, Available true bank v → Available true next v := by
  obtain ⟨e,he,heq⟩ := bin_four o
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) (Or.inr ⟨rfl,he⟩) ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {f : Row → Row} {bank P} (hP : PS f bank P) (i : Nat) : Available true bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach true roots p bank)
    (hP : PS f bank P) : ∃ next, Reach true roots (p+cs.length) next ∧ PS f next (mkPool P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
    have : PS f next (P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact h2 v hv
      · rw [List.mem_singleton.mp hv]
        exact h3
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩

abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av c.1 c.2.2.2) && keepB c.1 c.2.2.2 ka a && keepB c.1 c.2.2.2 kb b &&
  (bif av c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av c.1 c.2.2.2 a && av c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def sepEval (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  let e := fun v => (Nat.testBit v p.1 == Nat.testBit v p.2)
  e z && (!ka || e a) && (!kb || e b) && rest.all e
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && (T.testBit p.1 != T.testBit p.2)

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
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]

def CutP (R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach true (roots.map observe) c.2.2.1 bank ∧ PS f bank c.2.2.2 ∧
    ∀ p bank, Reach true (roots.map observe) p bank → Available true bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {R T c k rest a b o ka kb} (hc : CutP R T c)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval k rest a b (nb o a b) ka kb c = true) :
    Impossible true (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach true (roots.map observe) q bank' ∧ PS f bank' c.2.2.2 ∧ Available true bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply true bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available true bank' v := by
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
  omega

theorem sep_sound {T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval rest a b (nb o a b) ka kb p = true) :
    Impossible true (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,bne_iff_ne] at hT
  obtain ⟨⟨p1,p2⟩,hd⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  intro k' _ run
  obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W]; exact hd)
  apply hne
  rw [List.mem_toFinset] at hv
  rcases List.mem_cons.mp hv with rfl | hv
  · rw [bit_W,bit_W]; exact h1
  rcases mem_kept hv with rfl | hv'
  · cases ka
    · cases kb
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        rw [←e,bit_W,bit_W]; exact h4 x hx
      · rcases List.mem_cons.mp hv with e | hv
        · rw [e,bit_W,bit_W]; exact h3.resolve_left (by simp)
        · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
          rw [←e,bit_W,bit_W]; exact h4 x hx
    · rw [bit_W,bit_W]; exact h2.resolve_left (by simp)
  · cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv'
      rw [←e,bit_W,bit_W]; exact h4 x hx
    · rcases List.mem_cons.mp hv' with e | hv
      · rw [e,bit_W,bit_W]; exact h3.resolve_left (by simp)
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        rw [←e,bit_W,bit_W]; exact h4 x hx

abbrev StD := List Nat × List Nat × List Nat × List (List Nat)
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
    · simp only [cond_false,List.mem_cons,ih]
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
def mkCut (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool (initPool s.1 s.2.2) c.2)
def hintOK (k : Nat) (cuts : List CutV) (seps : List (Nat × Nat)) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 100 then (match cuts[i]? with
    | some c => cutEval k rest a b z ka kb c
    | none => false)
  else (match seps[i-100]? with
    | some q => sepEval rest a b z ka kb q
    | none => false)
def kidOK (k : Nat) (next : List (List Nat)) (cuts : List CutV) (seps : List (Nat × Nat)) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK k cuts seps rest a b z kk.1 kk.2) ||
  next.any (beqL (kidN rest a b z kk.1 kk.2))
def pairOK (k : Nat) (next : List (List Nat)) (cuts : List CutV) (seps : List (Nat × Nat)) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  [0,1,2,3].all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK k next cuts seps p.2.2 hints p.1 p.2.1 z)
def allZip (f : Nat × Nat × List Nat → List Nat → Bool) : List (Nat × Nat × List Nat) → List (List Nat) → Bool
  | [],_ => true
  | p::ps,[] => f p [] && allZip f ps []
  | p::ps,h::hs => f p h && allZip f ps hs
theorem allZip_ok {f ps hs} (h : allZip f ps hs = true) : ∀ p ∈ ps, ∃ x, f p x = true := by
  induction ps generalizing hs with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    cases hs with
    | nil =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
    | cons x hs =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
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
def stOK (T : Nat) (K : List CutV) (P : List (Nat × Nat)) (k : Nat) (next : List (List Nat)) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK k next (st.2.1.filterMap fun i => K[i]?) (st.2.2.1.filterMap fun i => P[i]?) st.1) (pairs st.1) st.2.2.2
def levelOK (T : Nat) (K : List CutV) (P : List (Nat × Nat)) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  D.all (stOK T K P k next)
def LevelN (R : List Nat) (T k : Nat) (D : List StD) : Prop :=
  ∀ st ∈ D, Impossible true (W T) k (st.1.map W).toFinset
theorem cutsGood {R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceN R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut Z), CutP R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=true) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1

theorem stStep {R T E K P k next st} (hB : baseOK T R E = true) (hK : ∀ c ∈ K, CutP R T c) (hP : P.all (sepOK T) = true)
    (hn : ∀ s ∈ next, Impossible true (W T) k (s.map W).toFinset)
    (h : stOK T K P k next st = true) : Impossible true (W T) (k+1) (st.1.map W).toFinset := by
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
  have good : ∀ c ∈ st.2.1.filterMap (fun i => K[i]?), CutP R T c := by
    intro c hc
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hc
    exact hK c (List.mem_of_getElem? hi)
  have hs : ∀ q ∈ st.2.2.1.filterMap (fun i => P[i]?), sepOK T q = true := by
    intro q hq
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hq
    exact List.all_eq_true.mp hP q (List.mem_of_getElem? hi)
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have hd4 : d < 4 := by
    rcases hd with h | ⟨_,h⟩ <;> omega
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x,hx⟩ := allZip_ok hz p hp

  have core : ∀ (o : Nat) (ja jb : Bool), o < 4 → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible true (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (by
      have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
      simpa using this)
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
        · simp only [kept,if_true,List.mem_cons,not_or]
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
    rcases hk with (hk | hk) | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      cases hb : Nat.blt i 100
      · rw [hb,cond_false] at hi
        cases hg : (st.2.2.1.filterMap (fun i => P[i]?))[i-100]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact sep_sound (hs q (List.mem_of_getElem? hg)) hi
      · rw [hb,cond_true] at hi
        cases hg : (st.2.1.filterMap (fun i => K[i]?))[i]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact cut_sound (good q (List.mem_of_getElem? hg)) nk hi
    · obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hk
      rw [←kid_fin]
      rw [beqL_ok e]
      exact hn s hs'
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
  · have r := core d ka kb hd4 (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have f4 : flipOp d < 4 := by
      rcases hfl.1 with h | ⟨_,h⟩ <;> omega
    have r := core (flipOp d) kb ka f4 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

theorem levelStep {R T E K P k D' D} (hB : baseOK T R E = true) (hK : ∀ c ∈ K, CutP R T c) (hP : P.all (sepOK T) = true)
    (hI : LevelN R T k D') (h : levelOK T K P k (D'.map Prod.fst) D = true) : LevelN R T (k+1) D := by
  intro st hst
  refine stStep hB hK hP ?_ (List.all_eq_true.mp h st hst)
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact hI q hq
theorem chunks {T : Nat} {K : List CutV} {P : List (Nat × Nat)} {k : Nat} {next : List (List Nat)} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
    (hl : Nat.ble D.length (n*c) = true)
    (h : ∀ i, i < n → levelOK T K P k next ((D.drop (i*c)).take c) = true) : levelOK T K P k next D = true := by
  rw [levelOK,List.all_eq_true]
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have hl' := Nat.le_of_ble_eq_true hl
  have hi : j / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]
    omega
  refine List.all_eq_true.mp (h _ hi) _ ?_
  have hm : j / c * c + j % c = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j c
  have hmod := Nat.mod_lt j hc
  refine List.mem_of_getElem? (i := j % c) ?_
  rw [List.getElem?_take_of_lt hmod,List.getElem?_drop,hm]
  exact List.getElem?_eq_getElem hj
theorem lowSearch {R T E K D} (hB : baseOK T R E = true) (hI : LevelN R T K D)
    (h : (D.map Prod.fst).contains (R.map xN) = true) : LowN R T (K+1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  have := hI q hq
  rw [e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this

def target (x : Fin 7 → Bool) : Bool := (340282365732495473438626958178898673664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def wit : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [1, 3]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [7, 6]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [14, 15]⟩], 16⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def decNat (b : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | f+1, n, acc => bif Nat.beq n 0 then acc.reverse else decNat b f (n / b) ((n % b - 1) :: acc)
def dL (n : Nat) : List Nat := decNat 4096 200 n []
def dS (n : Nat) : List Nat := decNat 256 200 n []
def decH : Nat → Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, cur, acc => (cur.reverse :: acc).reverse
  | f+1, n, cur, acc =>
    bif Nat.beq n 0 then (cur.reverse :: acc).reverse
    else bif Nat.beq (n % 256) 255 then decH f (n / 256) [] (cur.reverse :: acc)
    else decH f (n / 256) ((n % 256 - 1) :: cur) acc
def dH (n : Nat) : List (List Nat) := decH 4096 n [] []
def trip : List Nat → List (Nat × Nat × Nat)
  | a :: b :: c :: r => (a, b, c) :: trip r
  | _ => []
def aH (nc ns : Nat) : List (List Nat) := List.replicate 64 ((List.range ns).map (· + 100) ++ List.range nc)
def pH (n nc ns : Nat) : List (List Nat) := (decNat 16 64 n []).map (fun c => (List.range ns).map (· + 100) ++ c :: List.range nc)
def qH (pal ix : Nat) : List (List Nat) := (decNat 16 64 ix []).map (fun i => (dH pal).getD i [])
def bF (n off w : Nat) : Nat := (n >>> off) % (2 ^ w)
def tL : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | c+1, n, off, w => bF n off w :: tL c n (off + w) w
def pHs (nc ns wc ws n : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => []
  | p+1, off =>
    ((bif Nat.beq (bF n off wc) 0 then [] else [bF n off wc - 1]) ++
      (bif Nat.beq (bF n (off + wc) ws) 0 then [] else [bF n (off + wc) ws + 99]) ++
      List.range nc ++ (List.range ns).map (· + 100)) :: pHs nc ns wc ws n p (off + wc + ws)
def mkSt (ws : List Nat) (n : Nat) : StD :=
  (ws, tL (bF n 0 7) n 22 12, tL (bF n 7 8) n (22 + 12 * bF n 0 7) 8,
    pHs (bF n 0 7) (bF n 7 8) (bF n 15 3) (bF n 18 4) n 64 (22 + 12 * bF n 0 7 + 8 * bF n 7 8))
def iW (m : Nat) (ws : List Nat) : List Nat :=
  (List.range 6).foldr (fun i acc => bif Nat.testBit m i then ins (xN i) acc else acc) ws
def mkSt2 (m : Nat) (ws : List Nat) (n : Nat) : StD := mkSt (iW m ws) n
def dC (n : Nat) : Nat × List (Nat × Nat × Nat) :=
  match decNat 256 200 n [] with
  | s :: ds => (s, trip ds)
  | [] => (0, [])
def dw (n : Nat) : Nat := n * 18446744073709551617
def w0 : Nat := dw 0xf0f0f0f0f0f0f0f0
def w1 : Nat := dw 0xff00ff00ff00ff00
def w2 : Nat := dw 0xcccccccccccccccc
def w3 : Nat := dw 0xaaaaaaaaaaaaaaaa
def w4 : Nat := dw 0xffff0000ffff0000
def w5 : Nat := dw 0xf0f00000f0f00000
def w6 : Nat := dw 0xf0f00000f0f0000
def w7 : Nat := dw 0xccccc0c0ccccc0c0
def w8 : Nat := dw 0xc0ccccc0c0ccccc
def w9 : Nat := dw 0xfffff0f0fffff0f0
def w10 : Nat := dw 0xaaaaa0a0aaaaa0a0
def w11 : Nat := dw 0xff00f000ff00f000
def w12 : Nat := dw 0xa0a0a0a0a0a0a0a0
def w13 : Nat := dw 0xa0a0a0a0a0a0a0a
def w14 : Nat := dw 0xf000f000f000f00
def w15 : Nat := dw 0xf000f000f000f000
def w16 : Nat := dw 0xa0aaaaa0a0aaaaa
def w17 : Nat := dw 0xf0f00000f0f0
def w18 : Nat := dw 0xf00ff000f00ff00
def w19 : Nat := dw 0xff000000ff00
def w20 : Nat := dw 0xaaaa0000aaaa0000
def w21 : Nat := dw 0xf500f500f500f500
def w22 : Nat := dw 0xff000000ff000000
def w23 : Nat := dw 0xa0aaa0aaa0aaa0aa
def w24 : Nat := dw 0xeeeeeeeeeeeeeeee
def w25 : Nat := dw 0xaaaa0000aaaa
def w26 : Nat := dw 0xfafaaaaafafaaaaa
def w27 : Nat := dw 0xfff0ff00fff0ff00
def w28 : Nat := dw 0x5555505055555050
def w29 : Nat := dw 0xff00f000ff00f0
def w30 : Nat := dw 0x8888888888888888
def w31 : Nat := dw 0xfafafafafafafafa
def w32 : Nat := dw 0xc0c0c0c0c0c0c0c0
def w33 : Nat := dw 0xfcfcfcfcfcfcfcfc
def w34 : Nat := dw 0x5500ff005500ff00
def w35 : Nat := dw 0xaaaaaa00aaaaaa
def w36 : Nat := dw 0x808888808088888
def w37 : Nat := dw 0xc00cc000c00cc00
def w38 : Nat := dw 0xf0ff0f00f0ff0f0
def w39 : Nat := dw 0x8888808088888080
def w40 : Nat := dw 0xcc00c000cc00c000
def w41 : Nat := dw 0xffffffff00000000
def w42 : Nat := dw 0xffffaaaaffffaaaa
def w43 : Nat := dw 0x5555000055550000
def w44 : Nat := dw 0xffffccccffffcccc
def w45 : Nat := dw 0x3333000033330000
def w46 : Nat := dw 0x3333222233332222
def w47 : Nat := dw 0xaa00ff00aa00ff00
def w48 : Nat := dw 0x5555444455554444
def w49 : Nat := dw 0xcc00ff00cc00ff00
def w50 : Nat := dw 0xf2f2f2f2f2f2f2f2
def w51 : Nat := dw 0xd0d0d0d0d0d0d0d0
def w52 : Nat := dw 0xf4f4f4f4f4f4f4f4
def w53 : Nat := dw 0xb0b0b0b0b0b0b0b0
def w54 : Nat := dw 0xcececececececece
def w55 : Nat := dw 0xc4c4c4c4c4c4c4c4
def w56 : Nat := dw 0xdcdcdcdcdcdcdcdc
def w57 : Nat := dw 0x8c8c8c8c8c8c8c8c
def w58 : Nat := dw 0xeecceecceecceecc
def w59 : Nat := dw 0x44cc44cc44cc44cc
def w60 : Nat := dw 0xfaf0faf0faf0faf0
def w61 : Nat := dw 0x50f050f050f050f0
def w62 : Nat := dw 0xcc88cc88cc88cc88
def w63 : Nat := dw 0x3322332233223322
def w64 : Nat := dw 0xf0a0f0a0f0a0f0a0
def w65 : Nat := dw 0xf0a0f0a0f0a0f0a
def w66 : Nat := dw 0xaeaeaeaeaeaeaeae
def w67 : Nat := dw 0xa2a2a2a2a2a2a2a2
def w68 : Nat := dw 0xbabababababababa
def w69 : Nat := dw 0x8a8a8a8a8a8a8a8a
def w70 : Nat := dw 0xeeaaeeaaeeaaeeaa
def w71 : Nat := dw 0x22aa22aa22aa22aa
def w72 : Nat := dw 0xfcf0fcf0fcf0fcf0
def w73 : Nat := dw 0x30f030f030f030f0
def w74 : Nat := dw 0xaa88aa88aa88aa88
def w75 : Nat := dw 0x5544554455445544
def w76 : Nat := dw 0xf0c0f0c0f0c0f0c0
def w77 : Nat := dw 0xf0c0f0c0f0c0f0c
def w78 : Nat := dw 0xfaaafaaafaaafaaa
def w79 : Nat := dw 0xaaa0aaa0aaa0aaa
def w80 : Nat := dw 0xfcccfcccfcccfccc
def w81 : Nat := dw 0xccc0ccc0ccc0ccc
def w82 : Nat := dw 0xaaa0aaa0aaa0aaa0
def w83 : Nat := dw 0x5550555055505550
def w84 : Nat := dw 0xccc0ccc0ccc0ccc0
def w85 : Nat := dw 0x3330333033303330
def w86 : Nat := dw 0x2222222222222222
def w87 : Nat := dw 0x4444444444444444
def w88 : Nat := dw 0x5050505050505050
def w89 : Nat := dw 0xaa00aa00aa00aa00
def w90 : Nat := dw 0xffaaffaaffaaffaa
def w91 : Nat := dw 0xaa00aa00aa00aa
def w92 : Nat := dw 0x5500550055005500
def w93 : Nat := dw 0xc0c0c0c0c0c0c0c
def w94 : Nat := dw 0x3030303030303030
def w95 : Nat := dw 0xcc00cc00cc00cc00
def w96 : Nat := dw 0xffccffccffccffcc
def w97 : Nat := dw 0xcc00cc00cc00cc
def w98 : Nat := dw 0x3300330033003300
def w99 : Nat := dw 0xfff0fff0fff0fff0
def w100 : Nat := dw 0xf000f000f000f0
def w101 : Nat := dw 0xa0a00000a0a00000
def w102 : Nat := dw 0xffffa0a0ffffa0a0
def w103 : Nat := dw 0xa0a00000a0a0
def w104 : Nat := dw 0x5f5f00005f5f0000
def w105 : Nat := dw 0xa0a00000a0a0000
def w106 : Nat := dw 0xffff0a0affff0a0a
def w107 : Nat := dw 0xa0a00000a0a
def w108 : Nat := dw 0xf5f50000f5f50000
def w109 : Nat := dw 0xfafaf0f0fafaf0f0
def w110 : Nat := dw 0x5050f0f05050f0f0
def w111 : Nat := dw 0xf0f0fafaf0f0fafa
def w112 : Nat := dw 0xf0f05050f0f05050
def w113 : Nat := dw 0xf0000000f0000000
def w114 : Nat := dw 0xfffff000fffff000
def w115 : Nat := dw 0xf0000000f000
def w116 : Nat := dw 0xfff00000fff0000
def w117 : Nat := dw 0xf0000000f000000
def w118 : Nat := dw 0xffff0f00ffff0f00
def w119 : Nat := dw 0xf0000000f00
def w120 : Nat := dw 0xf0ff0000f0ff0000
def w121 : Nat := dw 0xaaaa0a0aaaaa0a0a
def w122 : Nat := dw 0xff000f00ff000f00
def w123 : Nat := dw 0xa0a0aaaaa0a0aaaa
def w124 : Nat := dw 0xf000ff00f000ff00
def w125 : Nat := dw 0xfff0f0f0fff0f0f0
def w126 : Nat := dw 0xf0f0f000f0f0f0
def w127 : Nat := dw 0xf0f0fff0f0f0fff0
def w128 : Nat := dw 0xf0f000f0f0f000f0
def w129 : Nat := dw 0x4c4ccccc4c4ccccc
def w130 : Nat := dw 0x5f00ff005f00ff00
def w131 : Nat := dw 0xcccc8080cccc8080
def w132 : Nat := dw 0xff00a000ff00a000
def w133 : Nat := dw 0xf500ff00f500ff00
def w134 : Nat := dw 0xccccc4c4ccccc4c4
def w135 : Nat := dw 0xff00f500ff00f500
def w136 : Nat := dw 0xc0c8c8c0c0c8c8c
def w137 : Nat := dw 0xf00af000f00af00
def w138 : Nat := dw 0xaaaaaaa0aaaaaaa
def w139 : Nat := dw 0xccccccc0ccccccc
def w140 : Nat := dw 0xaaaaa000aaaaa000
def w141 : Nat := dw 0xccccc000ccccc000
def w142 : Nat := dw 0xa0aaaaaaa0aaaaaa
def w143 : Nat := dw 0xaaaaa0aaaaaaa0aa
def w144 : Nat := dw 0xccccc0ccccccc0cc
def w145 : Nat := dw 0x404444404044444
def w146 : Nat := dw 0xc00cc000c00cc
def w147 : Nat := dw 0x4444404044444040
def w148 : Nat := dw 0xcc00c000cc00c0
def w149 : Nat := dw 0x5500f5005500f500
def w150 : Nat := dw 0xaaa0aa00aaa0aa
def w151 : Nat := dw 0xa0aaa0a0a0aaa0a
def w152 : Nat := dw 0xc0ccc0c0c0ccc0c
def w153 : Nat := 0xffffffffffffffff0000000000000000
def p4_T : Nat := 0xeec0eec0eec0eec0eec0eec0eec0eec0
def p4_R : List Nat := [0, 1, 2, 3]
def p4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem p4_B : baseOK p4_T p4_R p4_E = true := by decide +kernel
def p4_Z : List SliceD := []
theorem p4_Y : ∀ s ∈ p4_Z, SliceN p4_R p4_T s := by intro s h; cases h
noncomputable def p4_C : List (Nat × List (Nat × Nat × Nat)) := []
def p4_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(2,10),(1,9),(8,10),(5,9)]
noncomputable def p4_K : List CutV := p4_C.map (mkCut p4_Z)
theorem p4_W : ∀ c ∈ p4_K, CutP p4_R p4_T c := cutsGood p4_Y (by decide +kernel)
theorem p4_Q : p4_P.all (sepOK p4_T) = true := by decide +kernel
def p4_D2 : List StD := []
theorem p4_I2 : LevelN p4_R p4_T 2 p4_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p4_D3 : List StD := [
([w3,w2,w0,w1],dL 0x0,dS 0xa090807060504030201,dH 0x6e6b68ff6d65ff6d65ff6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p4_C3x0 : levelOK p4_T p4_K p4_P 2 (p4_D2.map Prod.fst) ((p4_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p4_I3 : LevelN p4_R p4_T 3 p4_D3 := levelStep p4_B p4_W p4_Q p4_I2 (chunks 64 p4_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p4_C3x0
  ))
theorem p4_L : LowN p4_R p4_T 4 := lowSearch p4_B p4_I3 (by decide +kernel)
def p6_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def p6_R : List Nat := [0, 1, 2]
def p6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem p6_B : baseOK p6_T p6_R p6_E = true := by decide +kernel
def p6_Z : List SliceD := []
theorem p6_Y : ∀ s ∈ p6_Z, SliceN p6_R p6_T s := by intro s h; cases h
noncomputable def p6_C : List (Nat × List (Nat × Nat × Nat)) := []
def p6_P : List (Nat × Nat) := [(4,6),(4,5),(1,3),(2,3),(2,6),(1,5)]
noncomputable def p6_K : List CutV := p6_C.map (mkCut p6_Z)
theorem p6_W : ∀ c ∈ p6_K, CutP p6_R p6_T c := cutsGood p6_Y (by decide +kernel)
theorem p6_Q : p6_P.all (sepOK p6_T) = true := by decide +kernel
def p6_D2 : List StD := []
theorem p6_I2 : LevelN p6_R p6_T 2 p6_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p6_D3 : List StD := [
([w3,w2,w0],dL 0x0,dS 0x60504030201,dH 0x6a696765ff6a696866ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p6_C3x0 : levelOK p6_T p6_K p6_P 2 (p6_D2.map Prod.fst) ((p6_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p6_I3 : LevelN p6_R p6_T 3 p6_D3 := levelStep p6_B p6_W p6_Q p6_I2 (chunks 64 p6_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p6_C3x0
  ))
theorem p6_L : LowN p6_R p6_T 4 := lowSearch p6_B p6_I3 (by decide +kernel)
def p5_T : Nat := 0xee80ee80ee80ee80ee80ee80ee80ee80
def p5_R : List Nat := [0, 1, 2, 3]
def p5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem p5_B : baseOK p5_T p5_R p5_E = true := by decide +kernel
theorem p5_S0 : SliceN p5_R p5_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) p5_B p6_B p6_L (by decide +kernel)
def p5_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3])]
theorem p5_Y : ∀ s ∈ p5_Z, SliceN p5_R p5_T s := by
  unfold p5_Z
  simp only [List.forall_mem_cons]
  exact ⟨p5_S0,by simp⟩
noncomputable def p5_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p5_P : List (Nat × Nat) := [(8,10),(8,9),(5,7),(6,7)]
noncomputable def p5_K : List CutV := p5_C.map (mkCut p5_Z)
theorem p5_W : ∀ c ∈ p5_K, CutP p5_R p5_T c := cutsGood p5_Y (by decide +kernel)
theorem p5_Q : p5_P.all (sepOK p5_T) = true := by decide +kernel
def p5_D3 : List StD := []
theorem p5_I3 : LevelN p5_R p5_T 3 p5_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p5_D4 : List StD := [
([w3,w2,w0,w1],dL 0x1,dS 0x4030201,dH 0x1ff01ff01ff01ff01ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p5_C4x0 : levelOK p5_T p5_K p5_P 3 (p5_D3.map Prod.fst) ((p5_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p5_I4 : LevelN p5_R p5_T 4 p5_D4 := levelStep p5_B p5_W p5_Q p5_I3 (chunks 64 p5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p5_C4x0
  ))
theorem p5_L : LowN p5_R p5_T 5 := lowSearch p5_B p5_I4 (by decide +kernel)
def p7_T : Nat := 0xfef8fef8fef8fef8fef8fef8fef8fef8
def p7_R : List Nat := [0, 1, 2, 3]
def p7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem p7_B : baseOK p7_T p7_R p7_E = true := by decide +kernel
theorem p7_S0 : SliceN p7_R p7_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) p7_B p6_B p6_L (by decide +kernel)
def p7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0, 1, 3])]
theorem p7_Y : ∀ s ∈ p7_Z, SliceN p7_R p7_T s := by
  unfold p7_Z
  simp only [List.forall_mem_cons]
  exact ⟨p7_S0,by simp⟩
noncomputable def p7_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p7_P : List (Nat × Nat) := [(8,10),(8,9),(1,3),(2,3),(0,4),(1,5)]
noncomputable def p7_K : List CutV := p7_C.map (mkCut p7_Z)
theorem p7_W : ∀ c ∈ p7_K, CutP p7_R p7_T c := cutsGood p7_Y (by decide +kernel)
theorem p7_Q : p7_P.all (sepOK p7_T) = true := by decide +kernel
def p7_D3 : List StD := []
theorem p7_I3 : LevelN p7_R p7_T 3 p7_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p7_D4 : List StD := [
([w3,w2,w0,w1],dL 0x1,dS 0x60504030201,dH 0x1ff01ff01ff01ff6a696601ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p7_C4x0 : levelOK p7_T p7_K p7_P 3 (p7_D3.map Prod.fst) ((p7_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p7_I4 : LevelN p7_R p7_T 4 p7_D4 := levelStep p7_B p7_W p7_Q p7_I3 (chunks 64 p7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p7_C4x0
  ))
theorem p7_L : LowN p7_R p7_T 5 := lowSearch p7_B p7_I4 (by decide +kernel)
def p3_T : Nat := 0xfefef800fefef800fefef800fefef800
def p3_R : List Nat := [0, 1, 2, 3, 4]
def p3_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,1,17)]
theorem p3_B : baseOK p3_T p3_R p3_E = true := by decide +kernel
theorem p3_S0 : SliceN p3_R p3_T (0x55555555555555555555555555555555,4,[1, 2, 3, 4]) := mkSlice (w:=0) p3_B p4_B p4_L (by decide +kernel)
theorem p3_S1 : SliceN p3_R p3_T (0x33333333333333333333333333333333,4,[0, 2, 3, 4]) := mkSlice (w:=0) p3_B p4_B p4_L (by decide +kernel)
theorem p3_S2 : SliceN p3_R p3_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) p3_B p5_B p5_L (by decide +kernel)
theorem p3_S3 : SliceN p3_R p3_T (0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) p3_B p7_B p7_L (by decide +kernel)
def p3_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1, 2, 3, 4]),(0x33333333333333333333333333333333,4,[0, 2, 3, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4])]
theorem p3_Y : ∀ s ∈ p3_Z, SliceN p3_R p3_T s := by
  unfold p3_Z
  simp only [List.forall_mem_cons]
  exact ⟨p3_S0,p3_S1,p3_S2,p3_S3,by simp⟩
noncomputable def p3_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x4010404,dC 0x4020404,dC 0x4030303]
def p3_P : List (Nat × Nat) := [(16,17),(9,11),(9,13),(3,11),(1,17),(10,14),(4,12),(3,17),(8,12),(4,20),(9,17),(10,11),(16,18),(3,18),(5,17),(16,20),(0,17),(2,18),(10,18),(0,18)]
noncomputable def p3_K : List CutV := p3_C.map (mkCut p3_Z)
theorem p3_W : ∀ c ∈ p3_K, CutP p3_R p3_T c := cutsGood p3_Y (by decide +kernel)
theorem p3_Q : p3_P.all (sepOK p3_T) = true := by decide +kernel
def p3_D3 : List StD := []
theorem p3_I3 : LevelN p3_R p3_T 3 p3_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p3_D4 : List StD := [
([w46,w3,w0,w1,w4],dL 0x0,dS 0xb050f070d04060302010c,dH 0x6f6e6aff6e6d68ff6c6a68ff6665ff6665ff696865ff6b67ff6b6a67ff696867ff6665),
([w47,w3,w2,w0,w4],dL 0x0,dS 0xa02080603050b04070c01,dH 0x6f6aff6e6d6aff6c6bff6665ff6c6b65ff6665ff6a6967ff6867ff6867ff6665),
([w48,w2,w0,w1,w4],dL 0x0,dS 0x50b100d02040703060c01,dH 0x6f6e69ff6d67ff6a69ff6c6bff6a69ff6867ff6665ff6665ff686765ff6665),
([w3,w49,w2,w0,w4],dL 0x0,dS 0x1012050b040706030c01,dH 0x6e67ff6d6cff6867ff6c6b69ff6a69ff6a69ff6665ff686765ff6665ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p3_C4x0 : levelOK p3_T p3_K p3_P 3 (p3_D3.map Prod.fst) ((p3_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p3_I4 : LevelN p3_R p3_T 4 p3_D4 := levelStep p3_B p3_W p3_Q p3_I3 (chunks 64 p3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p3_C4x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p3_D5 : List StD := [
([w3,w2,w24,w0,w1,w4],dL 0x1,dS 0xb0a090807060504030102,dH 0x6f6968ff6e6967ff6b68ff6e69ff6b68ff6d67ff6c6965ff6b68ff6a6765ff01ff6901ff6801ff6701ff66ff6501),
([w3,w2,w0,w1,w4,w42],dL 0x2,dS 0xa0b0f0c050e070406030d0201,dH 0x71ff6b6aff706d6aff6968ff6f6d68ff6b6aff6601ff6766ff6766ff696866ff6eff6d6c65ff6b6a65ff696865ff676665),
([w43,w3,w2,w0,w1,w4],dL 0x5,dS 0x611050c070a0410030d0201,dH 0x6e6a01ff6968ff6901ff6766ff6701ff706866ff6f6e6dff6c6aff6968ff6766ff6bff6a01ff6968ff6766ff65),
([w3,w2,w0,w1,w4,w44],dL 0x1,dS 0x5131002120d08040706030c01,dH 0x71ff6a69ff706d69ff6867ff6f67ff6a69ff6eff6d6c6bff6a69ff6867ff6501ff6665ff6665ff686765ff6665),
([w45,w3,w2,w0,w1,w4],dL 0x6,dS 0x1412020706050410030d010c,dH 0x6f6a01ff6968ff6901ff706f6eff6d6aff6c68ff6665ff6601ff696865ff6665ff6bff6a01ff6968ff67ff6665),
([w19,w3,w2,w0,w4],dL 0x7004,dS 0x1206050a0310020d040c0701,dH 0x6c6b02ff706d6a69ff6f6b02ff6e6d6765ff6c6b6502ff6a696765ff01ff6c6b6866ff6a696866ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p3_C5x0 : levelOK p3_T p3_K p3_P 4 (p3_D4.map Prod.fst) ((p3_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p3_I5 : LevelN p3_R p3_T 5 p3_D5 := levelStep p3_B p3_W p3_Q p3_I4 (chunks 64 p3_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p3_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p3_D6 : List StD := [
([w3,w2,w0,w1,w4],dL 0x4003002001,dS 0x1007120d050406030c0201,dH 0x6b6a04ff6f6803ff6e0403ff6d6c6602ff6c6a0402ff696803ff6b676501ff6a650401ff6968650301ff6766650201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p3_C6x0 : levelOK p3_T p3_K p3_P 5 (p3_D5.map Prod.fst) ((p3_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p3_I6 : LevelN p3_R p3_T 6 p3_D6 := levelStep p3_B p3_W p3_Q p3_I5 (chunks 64 p3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p3_C6x0
  ))
theorem p3_L : LowN p3_R p3_T 7 := lowSearch p3_B p3_I6 (by decide +kernel)
def p9_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def p9_R : List Nat := [0, 1, 2, 3]
def p9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem p9_B : baseOK p9_T p9_R p9_E = true := by decide +kernel
def p9_Z : List SliceD := []
theorem p9_Y : ∀ s ∈ p9_Z, SliceN p9_R p9_T s := by intro s h; cases h
noncomputable def p9_C : List (Nat × List (Nat × Nat × Nat)) := []
def p9_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(4,12),(1,9),(8,12),(3,9)]
noncomputable def p9_K : List CutV := p9_C.map (mkCut p9_Z)
theorem p9_W : ∀ c ∈ p9_K, CutP p9_R p9_T c := cutsGood p9_Y (by decide +kernel)
theorem p9_Q : p9_P.all (sepOK p9_T) = true := by decide +kernel
def p9_D2 : List StD := []
theorem p9_I2 : LevelN p9_R p9_T 2 p9_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p9_D3 : List StD := [
([w3,w2,w0,w1],dL 0x0,dS 0xa090807060504030201,dH 0x6d68ff6e6b65ff6d68ff6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C3x0 : levelOK p9_T p9_K p9_P 2 (p9_D2.map Prod.fst) ((p9_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p9_I3 : LevelN p9_R p9_T 3 p9_D3 := levelStep p9_B p9_W p9_Q p9_I2 (chunks 64 p9_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p9_C3x0
  ))
theorem p9_L : LowN p9_R p9_T 4 := lowSearch p9_B p9_I3 (by decide +kernel)
def p10_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def p10_R : List Nat := [0, 1, 2, 3]
def p10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem p10_B : baseOK p10_T p10_R p10_E = true := by decide +kernel
def p10_Z : List SliceD := []
theorem p10_Y : ∀ s ∈ p10_Z, SliceN p10_R p10_T s := by intro s h; cases h
noncomputable def p10_C : List (Nat × List (Nat × Nat × Nat)) := []
def p10_P : List (Nat × Nat) := [(6,7),(5,7),(8,12),(3,7),(1,9),(3,11),(4,7),(4,12),(8,10),(8,9),(2,10),(5,13),(2,7),(3,10),(0,9),(6,14),(1,7),(3,9),(0,10),(5,9),(0,12)]
noncomputable def p10_K : List CutV := p10_C.map (mkCut p10_Z)
theorem p10_W : ∀ c ∈ p10_K, CutP p10_R p10_T c := cutsGood p10_Y (by decide +kernel)
theorem p10_Q : p10_P.all (sepOK p10_T) = true := by decide +kernel
def p10_D2 : List StD := []
theorem p10_I2 : LevelN p10_R p10_T 2 p10_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p10_D3 : List StD := [
([w30,w24,w0,w1],dL 0x0,dS 0x8050601040307,dH 0x6766ff6b69ff6766ff6a6968ff6766ff65),
([w3,w2,w50,w1],dL 0x0,dS 0x8050104030209,dH 0x6867ff6665ff6665ff6b6a69ff6867ff6665),
([w3,w2,w51,w1],dL 0x0,dS 0x6050a0403070109,dH 0x6968ff6c6b65ff696865ff6a66ff696866ff676665),
([w3,w2,w52,w1],dL 0x0,dS 0x506020403010a,dH 0x6867ff6b6a69ff6867ff6665ff6665ff6665),
([w3,w53,w2,w1],dL 0x0,dS 0x50802090403,dH 0x6867ff6665ff6665ff6a69ff6867ff6665),
([w12,w2,w31,w1],dL 0x0,dS 0xb050c010d0209,dH 0x6b69ff6665ff6665ff6a6968ff67ff6665),
([w3,w54,w0,w1],dL 0x0,dS 0x8050104030209,dH 0x6867ff6665ff6665ff6b6a69ff6867ff6665),
([w3,w55,w0,w1],dL 0x0,dS 0x8050a01030209,dH 0x6b6a67ff6665ff6665ff6968ff696867ff6665),
([w3,w56,w0,w1],dL 0x0,dS 0x50804010a0209,dH 0x6b6a69ff6665ff6665ff6867ff6867ff6665),
([w57,w3,w0,w1],dL 0x0,dS 0x50804030209,dH 0x6867ff6a69ff6867ff6665ff6665ff6665),
([w3,w58,w0,w1],dL 0x0,dS 0x8060104030209,dH 0x6867ff6665ff6665ff6b6a69ff6867ff6665),
([w59,w3,w0,w1],dL 0x0,dS 0xa0104030209,dH 0x6867ff6a69ff6867ff6665ff6665ff6665),
([w3,w2,w60,w1],dL 0x0,dS 0x80c0104030209,dH 0x6867ff6665ff6665ff6b6a69ff6867ff6665),
([w61,w3,w2,w1],dL 0x0,dS 0xa0102090403,dH 0x6867ff6a69ff6867ff6665ff6665ff6665),
([w3,w62,w0,w1],dL 0x0,dS 0x50804030209,dH 0x6867ff6665ff6665ff6a69ff6867ff6665),
([w63,w3,w0,w1],dL 0x0,dS 0x90203040a01,dH 0x6867ff6665ff6665ff6a69ff6867ff6665),
([w3,w2,w64,w1],dL 0x0,dS 0x50b04030209,dH 0x6867ff6665ff6665ff6a69ff6867ff6665),
([w65,w3,w2,w1],dL 0x0,dS 0x30409020a01,dH 0x6867ff6665ff6665ff6a69ff6867ff6665),
([w3,w32,w33,w1],dL 0x0,dS 0x5100211010a,dH 0x6a69ff6a6968ff67ff6665ff6665ff6665),
([w66,w2,w0,w1],dL 0x0,dS 0x506020403010a,dH 0x6867ff6b6a69ff6867ff6665ff6665ff6665),
([w67,w2,w0,w1],dL 0x0,dS 0x8050a0401030209,dH 0x6c6b67ff6665ff6665ff6a68ff696867ff6665),
([w68,w2,w0,w1],dL 0x0,dS 0x50804010a0209,dH 0x6b6a69ff6665ff6665ff6867ff6867ff6665),
([w69,w2,w0,w1],dL 0x0,dS 0x6050a0403020109,dH 0x6968ff6c6b65ff696865ff6a66ff696866ff676665),
([w2,w70,w0,w1],dL 0x0,dS 0x506020403010a,dH 0x6867ff6665ff6665ff6b6a69ff6867ff6665),
([w71,w2,w0,w1],dL 0x0,dS 0xa0104030209,dH 0x6867ff6665ff6665ff6a69ff6867ff6665),
([w3,w2,w72,w1],dL 0x0,dS 0x510020403010a,dH 0x6867ff6b6a69ff6867ff6665ff6665ff6665),
([w73,w3,w2,w1],dL 0x0,dS 0xa0102090403,dH 0x6867ff6a69ff6867ff6665ff6665ff6665),
([w74,w2,w0,w1],dL 0x0,dS 0x6080a0403020109,dH 0x6968ff6c6b65ff696865ff6a66ff696866ff676665),
([w75,w2,w0,w1],dL 0x0,dS 0xa0103040902,dH 0x6867ff6665ff6665ff6a69ff6867ff6665),
([w3,w2,w76,w1],dL 0x0,dS 0x3060502040a0109,dH 0x6c68ff6b6a65ff696865ff6766ff6766ff676665),
([w77,w3,w2,w1],dL 0x0,dS 0x30409020a01,dH 0x6867ff6665ff6665ff6a69ff6867ff6665),
([w2,w0,w78,w1],dL 0x0,dS 0x50c04010a0209,dH 0x6867ff6b6a69ff6867ff6665ff6665ff6665),
([w79,w2,w0,w1],dL 0x0,dS 0xa0104030209,dH 0x6867ff6665ff6665ff6a69ff6867ff6665),
([w3,w0,w80,w1],dL 0x0,dS 0x510040209010a,dH 0x6867ff6b6a69ff6867ff6665ff6665ff6665),
([w81,w3,w0,w1],dL 0x0,dS 0xa0104030209,dH 0x6867ff6a69ff6867ff6665ff6665ff6665),
([w82,w2,w0,w1],dL 0x0,dS 0x80b0a0401030209,dH 0x6c6b67ff6665ff6665ff6a68ff696867ff6665),
([w83,w2,w0,w1],dL 0x0,dS 0xa0103040902,dH 0x6867ff6665ff6665ff6a69ff6867ff6665),
([w3,w84,w0,w1],dL 0x0,dS 0x8050a01030209,dH 0x6b6a67ff6665ff6665ff6968ff696867ff6665),
([w85,w3,w0,w1],dL 0x0,dS 0x90203040a01,dH 0x6867ff6665ff6665ff6a69ff6867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p10_C3x0 : levelOK p10_T p10_K p10_P 2 (p10_D2.map Prod.fst) ((p10_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p10_I3 : LevelN p10_R p10_T 3 p10_D3 := levelStep p10_B p10_W p10_Q p10_I2 (chunks 64 p10_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p10_C3x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p10_D4 : List StD := [
([w30,w3,w2,w0,w1],dL 0x0,dS 0x80a09060504030201,dH 0x6867ff6a69ff6867ff6d69ff6867ff6c6bff6a69ff6867ff66ff65),
([w3,w2,w24,w0,w1],dL 0x0,dS 0x609080504030a0201,dH 0x6968ff6b6aff6968ff6d6a66ff6968ff6cff6b6a65ff696865ff67ff6665),
([w86,w3,w2,w0,w1],dL 0x0,dS 0x804070109050603020a,dH 0x6e68ff6968ff6d67ff6e6b68ff6d6b67ff6c6b6aff6968ff67ff66ff65),
([w87,w3,w2,w0,w1],dL 0x0,dS 0x407020a0b05030901,dH 0x6d6867ff6968ff6d67ff6968ff6d67ff6c6b6aff6968ff67ff66ff65),
([w12,w3,w2,w0,w1],dL 0x0,dS 0x80a030c0504020901,dH 0x6a69ff6766ff6766ff6d69ff6c6bff6766ff6a69ff68ff6766ff65),
([w3,w2,w0,w31,w1],dL 0x0,dS 0xb0308050a04010209,dH 0x6d6aff6b6a68ff6cff6665ff6665ff6665ff6b6a67ff69ff6867ff6665),
([w13,w3,w2,w0,w1],dL 0x0,dS 0xd010309050804020a,dH 0x6968ff6a66ff6a66ff6968ff6d6c6bff6a66ff6968ff67ff66ff65),
([w88,w3,w2,w0,w1],dL 0x0,dS 0xd040a090805030201,dH 0x6968ff6a66ff6a66ff6968ff6d6c6bff6a66ff6968ff67ff66ff65),
([w89,w3,w2,w0,w1],dL 0x0,dS 0x1080e04090503020a,dH 0x6a67ff6966ff6a67ff6d6c6bff6a67ff6966ff68ff67ff66ff65),
([w3,w2,w0,w1,w90],dL 0x0,dS 0x801050a0e04030209,dH 0x6dff67ff6867ff65ff6665ff6665ff6cff6b6a69ff6867ff6665),
([w91,w3,w2,w0,w1],dL 0x0,dS 0xf0a08050403020901,dH 0x6968ff6766ff6766ff6d6c6bff6968ff6766ff6aff6968ff6766ff65),
([w92,w3,w2,w0,w1],dL 0x0,dS 0xf050108030409020a,dH 0x6968ff6766ff6766ff6d6c6bff6968ff6766ff6aff6968ff6766ff65),
([w3,w32,w2,w0,w1],dL 0x0,dS 0x90310050402010a,dH 0x6a69ff6a69ff6c6bff6a69ff68ff67ff6665ff6665ff6665ff6665),
([w3,w2,w0,w33,w1],dL 0x0,dS 0x8030506090402010a,dH 0x6b6aff6d6a68ff6cff6b6a67ff69ff6867ff6665ff6665ff6665ff6665),
([w93,w3,w2,w0,w1],dL 0x0,dS 0x81102030a0605040901,dH 0x6e6b68ff6968ff6d6c6bff6a65ff6a65ff6a65ff6968ff67ff66ff65),
([w94,w3,w2,w0,w1],dL 0x0,dS 0x611040a090805030201,dH 0x6968ff6e6a68ff6d6c6aff6b65ff6b65ff6b6a65ff6968ff67ff66ff65),
([w3,w95,w2,w0,w1],dL 0x0,dS 0x20512040603090a01,dH 0x6a68ff6d6c6bff6a68ff69ff68ff67ff6665ff6665ff6665ff65),
([w3,w2,w0,w1,w96],dL 0x0,dS 0x502061203040a0109,dH 0x6dff68ff6968ff6cff6b6a65ff696865ff66ff6766ff6766ff676665),
([w97,w3,w2,w0,w1],dL 0x0,dS 0x13090506040302010a,dH 0x6968ff6d6c6bff6968ff6665ff6665ff6665ff6aff6968ff67ff6665),
([w98,w3,w2,w0,w1],dL 0x0,dS 0x130602050304090a01,dH 0x6968ff6d6c6bff6968ff6665ff6665ff6665ff6aff6968ff67ff6665),
([w3,w2,w15,w0,w1],dL 0x0,dS 0x4051408030a010209,dH 0x6d6c6bff6aff69ff6665ff6665ff65ff6867ff6867ff67ff6665),
([w3,w2,w0,w1,w99],dL 0x0,dS 0x50408140a01030209,dH 0x6dff6cff6b6a67ff65ff6665ff6665ff68ff6968ff696867ff6665),
([w100,w3,w2,w0,w1],dL 0x0,dS 0x15030508040209010a,dH 0x6d6c6bff6867ff6867ff6665ff6665ff6665ff6aff69ff6867ff6665),
([w14,w3,w2,w0,w1],dL 0x0,dS 0x150804050309020a01,dH 0x6d6c6bff6867ff6867ff6665ff6665ff6665ff6aff69ff6867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p10_C4x0 : levelOK p10_T p10_K p10_P 3 (p10_D3.map Prod.fst) ((p10_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p10_I4 : LevelN p10_R p10_T 4 p10_D4 := levelStep p10_B p10_W p10_Q p10_I3 (chunks 64 p10_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p10_C4x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p10_D5 : List StD := [
([w3,w2,w0,w1],dL 0x0,dS 0x60508040301020a09,dH 0x6c6b6a69ff6d6b6765ff6a696765ff6c6b6866ff6a696866ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p10_C5x0 : levelOK p10_T p10_K p10_P 4 (p10_D4.map Prod.fst) ((p10_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p10_I5 : LevelN p10_R p10_T 5 p10_D5 := levelStep p10_B p10_W p10_Q p10_I4 (chunks 64 p10_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p10_C5x0
  ))
theorem p10_L : LowN p10_R p10_T 6 := lowSearch p10_B p10_I5 (by decide +kernel)
def p8_T : Nat := 0xffeef800ffeef800ffeef800ffeef800
def p8_R : List Nat := [0, 1, 2, 3, 4]
def p8_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,1,17)]
theorem p8_B : baseOK p8_T p8_R p8_E = true := by decide +kernel
theorem p8_S0 : SliceN p8_R p8_T (0x55555555555555555555555555555555,4,[1, 2, 3, 4]) := mkSlice (w:=0) p8_B p9_B p9_L (by decide +kernel)
theorem p8_S1 : SliceN p8_R p8_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) p8_B p10_B p10_L (by decide +kernel)
def p8_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1, 2, 3, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0, 1, 3, 4])]
theorem p8_Y : ∀ s ∈ p8_Z, SliceN p8_R p8_T s := by
  unfold p8_Z
  simp only [List.forall_mem_cons]
  exact ⟨p8_S0,p8_S1,by simp⟩
noncomputable def p8_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2]
def p8_P : List (Nat × Nat) := [(16,17)]
noncomputable def p8_K : List CutV := p8_C.map (mkCut p8_Z)
theorem p8_W : ∀ c ∈ p8_K, CutP p8_R p8_T c := cutsGood p8_Y (by decide +kernel)
theorem p8_Q : p8_P.all (sepOK p8_T) = true := by decide +kernel
def p8_D5 : List StD := []
theorem p8_I5 : LevelN p8_R p8_T 5 p8_D5 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p8_D6 : List StD := [
([w3,w2,w0,w1,w4],dL 0x2001,dS 0x1,dH 0x2ff02ff02ff02ff02ff02ff02ff02ff02ff650201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p8_C6x0 : levelOK p8_T p8_K p8_P 5 (p8_D5.map Prod.fst) ((p8_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p8_I6 : LevelN p8_R p8_T 6 p8_D6 := levelStep p8_B p8_W p8_Q p8_I5 (chunks 64 p8_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p8_C6x0
  ))
theorem p8_L : LowN p8_R p8_T 7 := lowSearch p8_B p8_I6 (by decide +kernel)
def p12_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def p12_R : List Nat := [0, 1, 2, 3]
def p12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem p12_B : baseOK p12_T p12_R p12_E = true := by decide +kernel
theorem p12_S0 : SliceN p12_R p12_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) p12_B p6_B p6_L (by decide +kernel)
def p12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3])]
theorem p12_Y : ∀ s ∈ p12_Z, SliceN p12_R p12_T s := by
  unfold p12_Z
  simp only [List.forall_mem_cons]
  exact ⟨p12_S0,by simp⟩
noncomputable def p12_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p12_P : List (Nat × Nat) := [(8,10)]
noncomputable def p12_K : List CutV := p12_C.map (mkCut p12_Z)
theorem p12_W : ∀ c ∈ p12_K, CutP p12_R p12_T c := cutsGood p12_Y (by decide +kernel)
theorem p12_Q : p12_P.all (sepOK p12_T) = true := by decide +kernel
def p12_D3 : List StD := []
theorem p12_I3 : LevelN p12_R p12_T 3 p12_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p12_D4 : List StD := [
([w3,w2,w0,w1],dL 0x1,dS 0x1,dH 0x1ff01ff01ff01ff01ff6501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p12_C4x0 : levelOK p12_T p12_K p12_P 3 (p12_D3.map Prod.fst) ((p12_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p12_I4 : LevelN p12_R p12_T 4 p12_D4 := levelStep p12_B p12_W p12_Q p12_I3 (chunks 64 p12_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p12_C4x0
  ))
theorem p12_L : LowN p12_R p12_T 5 := lowSearch p12_B p12_I4 (by decide +kernel)
def p11_T : Nat := 0xfcf88000fcf88000fcf88000fcf88000
def p11_R : List Nat := [0, 1, 2, 3, 4]
def p11_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,3,19)]
theorem p11_B : baseOK p11_T p11_R p11_E = true := by decide +kernel
theorem p11_S0 : SliceN p11_R p11_T (0xcccccccccccccccccccccccccccccccc,6,[0, 2, 3, 4]) := mkSlice (w:=2) p11_B p10_B p10_L (by decide +kernel)
theorem p11_S1 : SliceN p11_R p11_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) p11_B p5_B p5_L (by decide +kernel)
theorem p11_S2 : SliceN p11_R p11_T (0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1, 2, 4]) := mkSlice (w:=9) p11_B p6_B p6_L (by decide +kernel)
theorem p11_S3 : SliceN p11_R p11_T (0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) p11_B p12_B p12_L (by decide +kernel)
def p11_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,6,[0, 2, 3, 4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1, 2, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4])]
theorem p11_Y : ∀ s ∈ p11_Z, SliceN p11_R p11_T s := by
  unfold p11_Z
  simp only [List.forall_mem_cons]
  exact ⟨p11_S0,p11_S1,p11_S2,p11_S3,by simp⟩
noncomputable def p11_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x2010101,dC 0x5010304020101,dC 0x3020103,dC 0x5010104020201,dC 0x4020202,dC 0x3020203,dC 0x4020102,dC 0x2010301,dC 0x3010304,dC 0x5030302010301,dC 0x3020403,dC 0x4020302,dC 0x4020402,dC 0x4010101,dC 0x4010104,dC 0x5030304010101,dC 0x4010301,dC 0x3020101,dC 0x5040103020101,dC 0x5030304020101,dC 0x5040203020101,dC 0x5030104020201,dC 0x4030104,dC 0x3020402,dC 0x5010303020401,dC 0x3020401,dC 0x4030304,dC 0x5040403020401,dC 0x4030404,dC 0x4020101,dC 0x5010204020101,dC 0x4020104020301,dC 0x4020301,dC 0x5030204020101,dC 0x4,dC 0x4020104020401,dC 0x4020401,dC 0x4020201,dC 0x5010404020201,dC 0x4020204020301,dC 0x4020204020401,dC 0x4030204,dC 0x5030404020201,dC 0x3020303,dC 0x4030101,dC 0x4030102,dC 0x5010304030101,dC 0x4030104030301,dC 0x4030301,dC 0x5020304030301]
def p11_P : List (Nat × Nat) := [(24,26),(13,15),(17,19),(7,15),(18,19),(4,20),(2,19),(18,26),(5,20),(14,15),(3,19),(17,21),(5,21),(16,20),(7,19),(11,15),(17,20),(10,26),(18,20),(20,24),(10,15),(24,28),(1,21),(12,20),(12,28),(14,26),(3,15),(8,28),(2,26),(6,20),(18,22),(6,22)]
noncomputable def p11_K : List CutV := p11_C.map (mkCut p11_Z)
theorem p11_W : ∀ c ∈ p11_K, CutP p11_R p11_T c := cutsGood p11_Y (by decide +kernel)
theorem p11_Q : p11_P.all (sepOK p11_T) = true := by decide +kernel
def p11_D2 : List StD := []
theorem p11_I2 : LevelN p11_R p11_T 2 p11_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p11_D3 : List StD := [
([w36,w37,w0,w4],dL 0x0,dS 0x60b0a030401,dH 0x6a69ff6665ff6665ff6867ff6867ff6665),
([w39,w40,w0,w4],dL 0x0,dS 0x170f0a030401,dH 0x6a69ff6665ff6665ff6867ff6867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p11_C3x0 : levelOK p11_T p11_K p11_P 2 (p11_D2.map Prod.fst) ((p11_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p11_I3 : LevelN p11_R p11_T 3 p11_D3 := levelStep p11_B p11_W p11_Q p11_I2 (chunks 64 p11_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p11_C3x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p11_D4 : List StD := [
([w129,w3,w0,w1,w4],dL 0x0,dS 0x60b04080a05030201,dH 0x6b6aff6d6cff6b6aff6968ff6968ff6968ff6665ff6765ff6665ff6665),
([w130,w3,w2,w0,w4],dL 0x0,dS 0x60b02040801030a05,dH 0x6d6cff6b67ff6b67ff6665ff6665ff6867ff6a69ff6a69ff6867ff6665),
([w3,w131,w0,w1,w4],dL 0x0,dS 0xf030d0608040e0c050201,dH 0x6b6aff6f6c68ff6b6a68ff6665ff6e65ff6665ff6d6c67ff6b6a67ff696867ff6665),
([w3,w2,w0,w132,w4],dL 0x0,dS 0xb03070608040e0c050201,dH 0x6b6aff6f6cff6b6a68ff6665ff6e65ff6665ff6d6c67ff6b6a67ff696867ff6665),
([w3,w2,w5,w21,w4],dL 0x0,dS 0x804061603130a0e0c050201,dH 0x706fff6eff6d68ff6665ff6c65ff6b6865ff6a67ff6a67ff696867ff6665),
([w6,w3,w2,w21,w4],dL 0x0,dS 0x30b08040102050a,dH 0x6a69ff6867ff6c67ff6665ff6665ff6867ff6bff6a69ff6867ff6665),
([w3,w2,w0,w133,w4],dL 0x0,dS 0x60b0408030a050201,dH 0x6b6aff6d6cff6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w3,w134,w0,w1,w4],dL 0x0,dS 0x170f0408030a050201,dH 0x6b6aff6d6cff6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w3,w2,w0,w135,w4],dL 0x0,dS 0x60b0408030a050201,dH 0x6b6aff6d6cff6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w136,w3,w0,w1,w4],dL 0x0,dS 0xb070608040e0c05030201,dH 0x6c6bff6f6dff6c6b69ff6e6d68ff6c6b68ff6a6968ff6665ff6765ff6665ff6665),
([w137,w3,w2,w0,w4],dL 0x0,dS 0xb0207060e0c0103080405,dH 0x6f6cff6e6c68ff6e68ff6d6c65ff6b6a65ff6968ff6766ff6766ff696866ff676665),
([w138,w2,w0,w1,w4],dL 0x0,dS 0x60b0408030a050201,dH 0x6b6aff6d6cff6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w139,w3,w0,w1,w4],dL 0x0,dS 0x60b04080a05030201,dH 0x6b6aff6d6cff6b6aff6968ff6968ff6968ff6665ff6765ff6665ff6665),
([w140,w2,w0,w1,w4],dL 0x0,dS 0x6120c1408030a050201,dH 0x6e6dff6e6d6cff6c6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w3,w141,w0,w1,w4],dL 0x0,dS 0x19061a0c1408030a050201,dH 0x6f6e6aff6e6d6cff6c6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w23,w2,w5,w1,w4],dL 0x0,dS 0x804061603130a0e0c050201,dH 0x706fff6eff6d68ff6665ff6c65ff6b6865ff6a67ff6a67ff696867ff6665),
([w6,w23,w2,w1,w4],dL 0x0,dS 0x30b08040102050a,dH 0x6a69ff6867ff6c67ff6665ff6665ff6867ff6bff6a69ff6867ff6665),
([w142,w2,w0,w1,w4],dL 0x0,dS 0x60b0408030a050201,dH 0x6b6aff6d6cff6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w143,w2,w0,w1,w4],dL 0x0,dS 0x60b0408030a050201,dH 0x6b6aff6d6cff6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w3,w144,w0,w1,w4],dL 0x0,dS 0x60b0408030a050201,dH 0x6b6aff6d6cff6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w8,w0,w26,w1,w4],dL 0x0,dS 0x90b04080a05030201,dH 0x6b6aff6968ff6968ff6d6cff6b6aff6968ff6665ff6765ff6665ff6665),
([w18,w2,w0,w26,w4],dL 0x0,dS 0x90b0a050204080103,dH 0x6b6aff6d6cff6b6aff6965ff6665ff6965ff6867ff6867ff6867ff6665),
([w16,w8,w0,w1,w4],dL 0x0,dS 0x60b0408030a050201,dH 0x6b6aff6d6cff6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w16,w2,w0,w27,w4],dL 0x0,dS 0x180b0408030a050201,dH 0x6b6aff6d6cff6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w16,w18,w2,w0,w4],dL 0x0,dS 0x60b04080302010a05,dH 0x6d6cff6867ff6867ff6b6aff6b6aff6967ff6665ff6665ff686765ff6665),
([w8,w3,w0,w27,w4],dL 0x0,dS 0x180b04080a05030201,dH 0x6b6aff6d6cff6b6aff6968ff6968ff6968ff6665ff6765ff6665ff6665),
([w8,w18,w3,w0,w4],dL 0x0,dS 0x60b04080a05020103,dH 0x6d6cff6968ff6968ff6b6aff6b6aff6968ff6765ff6765ff6665ff6665),
([w36,w8,w0,w1,w4],dL 0x0,dS 0x80b06040c10010a0502,dH 0x6e6bff6a69ff6a69ff6d6c68ff6b68ff6a6968ff6766ff6766ff6766ff65),
([w145,w8,w0,w1,w4],dL 0x0,dS 0x60b040802030a0501,dH 0x6b6aff6d6cff6b6aff6968ff6968ff6968ff6766ff6766ff6766ff65),
([w37,w8,w3,w0,w4],dL 0x0,dS 0xb060c100304080a0501,dH 0x6c6bff6766ff6766ff6e6d6aff6c6b6aff6a66ff6968ff6968ff6766ff65),
([w146,w8,w3,w0,w4],dL 0x0,dS 0x60b0a050201040803,dH 0x6d6cff6b6aff6b6aff6968ff6968ff6968ff6766ff6766ff6766ff65),
([w3,w7,w5,w0,w1],dL 0x0,dS 0x408190c031e0a0609050201,dH 0x706fff6e69ff6dff6c65ff6665ff6b6965ff6a67ff6a67ff696867ff6665),
([w38,w3,w2,w0,w1],dL 0x0,dS 0x408030a050201120b06,dH 0x6e6dff6c68ff6968ff6b6aff6b6aff6968ff6765ff6665ff6665ff6665),
([w10,w2,w5,w1,w4],dL 0x0,dS 0x804061603130a0e0c050201,dH 0x706fff6eff6d68ff6665ff6c65ff6b6865ff6a67ff6a67ff696867ff6665),
([w3,w7,w5,w1,w4],dL 0x0,dS 0x804061603130a0e0c050201,dH 0x706fff6eff6d68ff6665ff6c65ff6b6865ff6a67ff6a67ff696867ff6665),
([w38,w3,w2,w1,w4],dL 0x0,dS 0x804030a050201100c0e,dH 0x6e6dff6968ff6c68ff6b6aff6b6aff6968ff6765ff6765ff6765ff6665),
([w3,w2,w5,w11,w4],dL 0x0,dS 0x804061603130a0e0c050201,dH 0x706fff6eff6d68ff6665ff6c65ff6b6865ff6a67ff6a67ff696867ff6665),
([w10,w7,w0,w1,w4],dL 0x0,dS 0x1c0f0408030a050201,dH 0x6b6aff6d6cff6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w6,w10,w2,w1,w4],dL 0x0,dS 0x30f08040102050a,dH 0x6a69ff6867ff6c67ff6665ff6665ff6867ff6bff6a69ff6867ff6665),
([w10,w2,w0,w11,w4],dL 0x0,dS 0x60c0f0408030a050201,dH 0x6b6aff6e6d6cff6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w29,w10,w2,w0,w4],dL 0x0,dS 0x1c0f020a0503010408,dH 0x6d6cff6b67ff6b67ff6a69ff6a69ff6867ff6665ff6665ff686765ff6665),
([w28,w7,w0,w1,w4],dL 0x0,dS 0x170f0408030a050102,dH 0x6b6aff6d6cff6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w28,w2,w0,w11,w4],dL 0x0,dS 0x6070408030a050102,dH 0x6b6aff6d6cff6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w6,w3,w7,w1,w4],dL 0x0,dS 0x30f08040102050a,dH 0x6a69ff6867ff6c67ff6665ff6665ff6867ff6bff6a69ff6867ff6665),
([w3,w7,w0,w11,w4],dL 0x0,dS 0x170f0408030a050201,dH 0x6b6aff6d6cff6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w29,w3,w7,w0,w4],dL 0x0,dS 0x1c0f020a0503010408,dH 0x6d6cff6b67ff6b67ff6a69ff6a69ff6867ff6665ff6665ff686765ff6665),
([w17,w3,w7,w0,w1],dL 0x0,dS 0x4080319060f02010a05,dH 0x6e6dff6c67ff6867ff6665ff6665ff6867ff6b6aff69ff6867ff6665),
([w39,w7,w0,w1,w4],dL 0x0,dS 0xf081206040c13010a0502,dH 0x6e6bff6f6c6aff6e6b6aff6d6c68ff6b68ff6a6968ff6766ff6766ff6766ff65),
([w147,w7,w0,w1,w4],dL 0x0,dS 0x170f040802030a0501,dH 0x6b6aff6d6cff6b6aff6968ff6968ff6968ff6766ff6766ff6766ff65),
([w3,w40,w7,w0,w4],dL 0x0,dS 0xf0b060c13040801030a05,dH 0x6f6d6cff6e6d67ff6c6b67ff6a69ff6a69ff68ff6665ff6665ff6765ff6665),
([w148,w3,w7,w0,w4],dL 0x0,dS 0x170f0a050201030408,dH 0x6d6cff6968ff6968ff6b6aff6b6aff6968ff6665ff6665ff67ff6665),
([w6,w3,w2,w11,w4],dL 0x0,dS 0x30b08040102050a,dH 0x6a69ff6867ff6c67ff6665ff6665ff6867ff6bff6a69ff6867ff6665),
([w149,w3,w2,w0,w4],dL 0x0,dS 0x60b02040801030a05,dH 0x6d6cff6b67ff6b67ff6665ff6665ff6867ff6a69ff6a69ff6867ff6665),
([w150,w2,w0,w1,w4],dL 0x0,dS 0x60b0408030a050201,dH 0x6b6aff6d6cff6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w151,w2,w0,w1,w4],dL 0x0,dS 0x12060e1008030a050201,dH 0x6e6d6aff6c6bff6c6b6aff6665ff6965ff6665ff6867ff6867ff6867ff6665),
([w152,w3,w0,w1,w4],dL 0x0,dS 0x12060c10080a05030201,dH 0x6e6d6aff6c6bff6c6b6aff6968ff6968ff6968ff6665ff6765ff6665ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p11_C4x0 : levelOK p11_T p11_K p11_P 3 (p11_D3.map Prod.fst) ((p11_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p11_I4 : LevelN p11_R p11_T 4 p11_D4 := levelStep p11_B p11_W p11_Q p11_I3 (chunks 64 p11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p11_C4x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p11_D5p0 : List StD := [
([w13,w12,w2,w0,w1,w4],dL 0x3002,dS 0xb0a090802070605040301,dH 0x6c67ff6f69ff6c67ff6b6965ff6602ff6b65ff6e6d69ff6c67ff01ff6b65ff6a6968ff686702ff01ff6665ff01),
([w101,w3,w2,w0,w1,w4],dL 0x6005,dS 0xb060803020a050d040c01,dH 0x6d67ff6f6e02ff6d67ff6b65ff6c02ff6b65ff6a69ff6a69ff6a6902ff6502ff68ff6702ff66ff6501ff01),
([w3,w2,w0,w1,w4,w102],dL 0x9008007,dS 0x6100f030a0d0908040e0c050201,dH 0x72ff6a03ff6b6aff7102ff706d68ff6b6a68ff6501ff6665ff6f65ff6665ff6e6701ff6d6c67ff6b6a67ff696867ff6665),
([w103,w3,w2,w0,w1,w4],dL 0x0,dS 0xb0307060e0c050d04081002010a,dH 0x6a69ff726fff6a69ff6766ff7166ff6766ff706f6cff6a69ff6e6d6cff6766ff6bff6a69ff68ff6766ff65),
([w104,w3,w2,w0,w1,w4],dL 0x0,dS 0x30608040e100c0102050a,dH 0x6d6cff6b6aff6b6aff6867ff6f67ff6867ff6665ff6665ff6665ff6867ff6eff6d6cff6b6a69ff6867ff6665),
([w12,w20,w2,w0,w1,w4],dL 0x3007,dS 0x120e1103060904080c02010a05,dH 0x6b6aff716dff6b6aff6867ff6e02ff6867ff02ff6502ff706f65ff6e6765ff6d6c66ff6b6a66ff69ff686766ff666501),
([w12,w3,w2,w5,w1,w4],dL 0xa,dS 0x614031312100b0f04080e02010a,dH 0x6a69ff72ff716968ff6766ff7066ff6f6866ff6e01ff6901ff6801ff6601ff6d6c6b01ff6a69ff6801ff6766ff65),
([w6,w12,w3,w2,w1,w4],dL 0x0,dS 0x30d060a0b0408020111050e0c,dH 0x6c6bff6a69ff7169ff706fff6c6b67ff6a69ff706fff6c6bff6a69ff6eff6dff6c6b66ff6a6966ff686766ff65),
([w13,w3,w2,w0,w21,w4],dL 0xc,dS 0x20408150a0e0b060c030105,dH 0x6f6e69ff6a69ff6f6b01ff6a69ff6766ff7066ff6a69ff6f6e01ff6d6c6bff6766ff6a69ff01ff68ff6766ff65),
([w3,w2,w0,w21,w4],dL 0xd,dS 0x1216030b0604080a0c050e0201,dH 0x716d6c6bff6e6d67ff706c6b67ff666501ff6f6501ff666501ff6e6d6a68ff6c6b6a68ff6a696867ff666501),
([w105,w3,w2,w0,w1,w4],dL 0xe,dS 0x100206080e0b040c030105,dH 0x6c69ff6f6bff6b01ff6e6d66ff6701ff6e66ff6d01ff6c69ff6b01ff6601ff6aff6901ff68ff6766ff65),
([w3,w2,w0,w1,w4,w106],dL 0xf,dS 0x610170c0b0408030a050201,dH 0x70ff6b6aff6b6aff6f6d01ff6e6d6cff6b6aff6665ff6665ff6965ff6665ff6867ff6867ff6867ff6867ff6665),
([w107,w3,w2,w0,w1,w4],dL 0x9007,dS 0x60c0f0803020a050b041001,dH 0x6d67ff706f6eff6d67ff6b65ff6c02ff6b65ff6a69ff6a69ff6a6902ff6502ff68ff6702ff66ff6501ff01),
([w3,w2,w0,w108,w1,w4],dL 0x5,dS 0x603070b04080a05100e0201,dH 0x6c6bff70ff6c6bff6867ff6867ff6867ff6665ff6f65ff6665ff6665ff6e6d6aff6c6b6aff6a6901ff6867ff6665),
([w25,w13,w2,w0,w1,w4],dL 0x3005,dS 0x1207060c03090408150e02010a05,dH 0x6c6bff7270ff6902ff6867ff6e02ff6867ff717065ff6502ff6fff6e6765ff6dff6c6b66ff6a6966ff686766ff666501),
([w13,w3,w2,w5,w1,w4],dL 0xa,dS 0x614021312080e0a0f0b10040c030105,dH 0x6f69ff74ff736e69ff7266ff6766ff716e66ff706d01ff6f01ff6e6d01ff6766ff6c6b6aff6a69ff68ff6766ff65),
([w13,w6,w3,w2,w1,w4],dL 0x10,dS 0x80b1602061710040301050e,dH 0x7069ff6d6c67ff6867ff6c01ff7001ff6701ff6fff6e65ff6d6765ff6501ff6c6b6aff6a69ff6867ff66ff6501),
([w25,w20,w2,w0,w1,w4],dL 0x3002,dS 0x5030408100c0201,dH 0x6a69ff6867ff6702ff6665ff6b02ff6665ff01ff6c6902ff6867ff6b65ff01ff6a69ff6867ff6665ff01),
([w3,w2,w0,w109,w1,w4],dL 0x7,dS 0x120f0e0306090408050c0a110201,dH 0x6c6bff726eff6c6bff716e69ff6c6b69ff70ff6665ff6f65ff6665ff6665ff6e6d68ff6c6b68ff6a6801ff696867ff6665),
([w110,w3,w2,w0,w1,w4],dL 0x0,dS 0x3060b04080e02010a05,dH 0x6b6aff6d6cff6b6aff6867ff6e67ff6867ff6665ff6665ff6665ff6867ff6d6cff6b6aff69ff6867ff6665),
([w34,w20,w3,w2,w0,w4],dL 0x12,dS 0x10020a06090b0c0e0501030408,dH 0x716aff706e67ff7067ff6f6e6dff6b6aff6867ff6cff6b6aff6867ff69ff6665ff6665ff686765ff666501ff01),
([w34,w3,w2,w0,w4],dL 0x13,dS 0x20b0e1206100c0103040a0805,dH 0x6e6d6c6bff716901ff716901ff706d6765ff6f6b6765ff6a6901ff6e6d6866ff6c6b6866ff6a6901ff68676665),
([w3,w2,w0,w111,w1,w4],dL 0x0,dS 0x12061004080c030a050201,dH 0x6c6bff6f6eff6c6bff6f6e6dff6c6bff6aff6665ff6965ff6665ff6665ff6867ff6867ff6867ff6867ff6665),
([w3,w2,w112,w0,w1,w4],dL 0x6005,dS 0xb0c030706080415100a050201,dH 0x6c6bff716d69ff6c6bff6d02ff6b02ff70ff6665ff6f65ff6665ff6501ff6e6d67ff6c6b67ff6a6967ff686701ff6665),
([w14,w3,w2,w15,w0,w4],dL 0x3,dS 0x4180a120601020805,dH 0x6a69ff6d6c69ff01ff6867ff6867ff6867ff6901ff6b65ff6b6501ff6801ff6a6966ff01ff01ff686766ff666501),
([w3,w2,w113,w0,w1,w4],dL 0x17016006,dS 0xb06041916030a050201,dH 0x6d6c01ff6e6d01ff6c0201ff6bff03ff6aff6665ff6901ff6665ff6502ff6867ff6867ff686701ff6701ff6665),
([w3,w2,w0,w1,w4,w114],dL 0x19018009,dS 0x6081810191a0c030a050201,dH 0x70ff6f0301ff6f6e01ff6d01ff6c6b6aff6a0201ff6502ff6665ff6901ff6665ff6701ff6867ff6867ff6867ff6665),
([w115,w3,w2,w0,w1,w4],dL 0x0,dS 0x12060b0c14080319041002010a05,dH 0x72706dff71706fff6f6e6dff6867ff6c67ff6867ff6665ff6665ff6665ff6867ff6bff6aff69ff6867ff6665),
([w116,w3,w2,w0,w1,w4],dL 0x0,dS 0x30608040c100102050a,dH 0x6c6bff6a69ff6a69ff6867ff6e67ff6867ff6665ff6665ff6665ff6867ff6dff6c6bff6a69ff6867ff6665),
([w3,w2,w15,w5,w1,w4],dL 0x1a,dS 0x6100b1a0403130e0c0a050201,dH 0x6f01ff71ff6901ff706f6e01ff6dff6901ff6665ff6c65ff6b6965ff6665ff6867ff6867ff6a6967ff6867ff6665),
([w6,w3,w2,w15,w1,w4],dL 0x0,dS 0x190604030b14080c160102050a,dH 0x7170ff7170ff6fff6867ff6e67ff6867ff6665ff6665ff6665ff6867ff6dff6c6b6aff69ff6867ff6665),
([w3,w2,w15,w0,w22,w4],dL 0x19003,dS 0xb0c14061804080a050201,dH 0x1ff6f6cff6e6d69ff6c6b6aff6a6902ff01ff6665ff6665ff6665ff6665ff6867ff696701ff6867ff6867ff6665),
([w14,w23,w2,w0,w1,w4],dL 0x1b,dS 0x1b040c030a05120608160102,dH 0x6a69ff6a69ff706f6eff6665ff6d65ff6665ff6c6b69ff6c6bff6c6bff6665ff6a69ff68ff67ff6665ff01),
([w23,w2,w0,w1,w4],dL 0x1c,dS 0x1216030b0604080a0c050e0201,dH 0x716d6c6bff6e6d67ff706c6b67ff666501ff6f6501ff666501ff6e6d6a68ff6c6b6a68ff6a696867ff666501),
([w117,w3,w2,w0,w1,w4],dL 0xe,dS 0xb0c030a120816010205,dH 0x6e01ff6e6d01ff6d01ff6766ff6c01ff6766ff6b65ff6b65ff6b6501ff6701ff6aff69ff68ff6766ff6501),
([w3,w2,w0,w1,w4,w118],dL 0x1e,dS 0x6101c0c120408030a050201,dH 0x70ff6b6aff6b6aff6f6d01ff6e6d6cff6b6aff6665ff6665ff6965ff6665ff6867ff6867ff6867ff6867ff6665),
([w119,w3,w2,w0,w1,w4],dL 0x1901f009,dS 0x60b0803020a12100105,dH 0x6d01ff6e6d01ff6c0201ff6a66ff6b01ff6a6602ff6965ff6965ff696501ff6601ff68ff03ff67ff6602ff6501),
([w3,w2,w0,w120,w1,w4],dL 0x17,dS 0x1d120608040c10030a050201,dH 0x706f6cff6eff6d6c01ff6b6aff6b6aff6b6aff6665ff6965ff6965ff6665ff6867ff6867ff6867ff6867ff6665),
([w14,w3,w2,w5,w1,w4],dL 0x1a,dS 0x603130a0e0c0b12081601021005,dH 0x6c01ff72ff6d01ff6867ff7167ff706d67ff6c6bff6f65ff6e6d65ff6867ff6c6b66ff6aff69ff686766ff6665),
([w14,w6,w3,w2,w1,w4],dL 0x20,dS 0x30b0a061c08010210050c,dH 0x6c01ff6968ff6f01ff6d6c66ff6601ff6968ff6eff6501ff696865ff6d66ff6c6b67ff6aff696867ff6766ff6501),
([w19,w14,w3,w2,w0,w4],dL 0x3017,dS 0xb1d06121b0c02010a050804,dH 0x706eff6a69ff6a69ff6867ff6867ff6902ff6f6e66ff02ff6a69ff6602ff6dff6c6b65ff6a6965ff686765ff666501),
([w2,w5,w0,w26,w1,w4],dL 0x6005022,dS 0x100b0f080a0509040c030201,dH 0x6d69ff6c6bff6c6bff706f6eff6d69ff6c6b03ff6aff6903ff02ff68ff6665ff6765ff6665ff666501ff6501),
([w16,w3,w2,w0,w1,w4],dL 0x0,dS 0x30b060408100e0c020105,dH 0x6c6bff6a69ff6a69ff6766ff6f66ff6766ff6e6dff6c6bff6a69ff6766ff6e6dff6c6bff6a6968ff6766ff65),
([w16,w2,w5,w0,w1,w4],dL 0x500a,dS 0x100b0f0806040e030a050201,dH 0x6d6bff706f6eff6d6bff6cff6bff6aff6665ff6965ff6665ff6502ff6867ff6867ff686701ff01ff6665),
([w16,w2,w0,w1,w4],dL 0x5,dS 0x12030b0604080a10050e0201,dH 0x706d6c6bff6e6d6967ff6c6b6967ff666501ff6f6501ff666501ff6e6d6a68ff6c6b6a68ff6a696867ff666501),
([w8,w3,w5,w0,w1,w4],dL 0x21,dS 0x100b0f0806040c0a05030201,dH 0x6d6bff706f6eff6d6bff6cff6bff6aff6968ff6968ff6968ff68ff6601ff6765ff6501ff01ff6665),
([w8,w3,w0,w1,w4],dL 0x0,dS 0x12080a0e0b060403100c020501,dH 0x71706c6bff6d6c6968ff706b6968ff6f6d6c66ff706f6b66ff6f6e6866ff6d6c6765ff6b6a65ff69686765ff676665),
([w17,w3,w2,w5,w1,w4],dL 0x23,dS 0x1714030e0c0f040802010a05,dH 0x6a69ff70ff6f6c69ff6867ff6e67ff6c6701ff6665ff6665ff6d6c65ff6867ff6bff6a69ff01ff6867ff6665),
([w3,w2,w5,w0,w27,w4],dL 0x17025006,dS 0x100b0f04081814030a050201,dH 0x6d6cff706f6eff6d6c01ff6bff03ff6aff6665ff6901ff6665ff6502ff6867ff6867ff686701ff6701ff6665),
([w18,w3,w2,w5,w0,w4],dL 0x1701a,dS 0x100b0f060c02040801030a05,dH 0x706f6eff6dff6cff6b67ff6b6702ff6702ff6665ff6665ff65ff6867ff6a69ff6a6901ff01ff6867ff6665),
([w18,w3,w2,w0,w1,w4],dL 0x0,dS 0x120604100c01030a05,dH 0x6d6cff6a69ff6a69ff6d6cff6867ff6a6967ff6665ff6665ff6665ff6867ff6d6cff6bff6a69ff6867ff6665),
([w18,w3,w2,w0,w4],dL 0x17,dS 0x20b0e1206100c0103040a0805,dH 0x6e6d6c6bff716901ff716901ff706d6765ff6f6b6765ff6a6901ff6e6d6866ff6c6b6866ff6a6901ff68676665),
([w6,w3,w2,w5,w0,w1],dL 0x27,dS 0x181703060908040f0102050a,dH 0x6b6aff706d6aff6fff6e67ff6867ff6d6701ff6665ff6665ff6d6c65ff6867ff6b6aff69ff01ff6867ff6665),
([w3,w2,w5,w0,w1,w9],dL 0x0,dS 0xb100408190c031e07120a0609050201,dH 0x746bff73ff7271ffff7069ff6fff6b65ff6e65ff6665ff6d6965ff6c6b67ff6a67ff6a67ff696867ff6665),
([w3,w2,w5,w1,w4,w9],dL 0x0,dS 0xb080406160313100a0e0c050201,dH 0x72ff706bff7170ffff6fff6e68ff6b65ff6665ff6d65ff6c6865ff6b67ff6a67ff6a67ff696867ff6665),
([w10,w3,w2,w0,w1,w4],dL 0x0,dS 0xf030d0604080c0e020105,dH 0x6b6aff6f6c68ff6b6a68ff6766ff6e66ff6766ff6d6cff6b6aff6968ff6766ff6d6cff6b6aff6968ff6766ff65),
([w10,w2,w0,w1,w4,w9],dL 0x7008,dS 0x12060c0f0408030a050201,dH 0x6fff6aff6b6affff6e6d6cff6b6aff6502ff6665ff6965ff6665ff01ff6867ff6867ff6867ff6665),
([w10,w2,w0,w1,w4],dL 0x7,dS 0x1216030d0604080a0c050e0201,dH 0x716d6c6bff716d67ff706c6b67ff666501ff6f6501ff666501ff6e6d6a68ff6c6b6a68ff6a696867ff666501),
([w28,w2,w0,w1,w4,w9],dL 0x902a007,dS 0x710060c0f0408030a050102,dH 0x70ff6a03ff6b6aff6fff6e6d6cff6b6aff6502ff6665ff6965ff6665ff01ff6867ff6867ff6867ff6665),
([w3,w7,w0,w1,w4,w9],dL 0x29,dS 0x60c0f0408030a050201,dH 0x6aff6b6affff6e6d6cff6b6aff01ff6665ff6965ff6665ff67ff6867ff6867ff6867ff6665),
([w3,w7,w0,w1,w4],dL 0x0,dS 0x190f1620031f0d0604080a0c0e050201,dH 0x746d6c6bff736d68ff726c6b68ff716d6665ff706b65ff6f686665ff6e6d6a67ff6c6b6a67ff6a696867ff676665),
([w17,w3,w2,w0,w1,w9],dL 0x2b,dS 0xb17040803071219060f02010a05,dH 0x726cff71ff706fff6701ff6e67ff6867ff6d6c65ff6665ff6665ff6867ff01ff6b6aff69ff6867ff6665),
([w6,w3,w2,w1,w4,w9],dL 0x2c,dS 0x1703100f08040102050a,dH 0x6eff6c69ff6a69ff6701ff6867ff6d67ff6c65ff6665ff6665ff6867ff01ff6bff6a69ff6867ff6665),
([w3,w2,w0,w11,w1,w4],dL 0x0,dS 0x1904060b160c030a050201,dH 0x6f6cff6f6cff6eff6d6c6aff6b6aff6b6aff6665ff6965ff6965ff6665ff6867ff6867ff6867ff6867ff6665)]
set_option maxHeartbeats 0 in
noncomputable def p11_D5p1 : List StD := [
([w3,w2,w0,w11,w4,w9],dL 0x2d019,dS 0xb060c0f0408030a050201,dH 0x6fff02ff6b6affff6e6d6cff6b6aff6501ff6665ff6965ff6665ff67ff6867ff6867ff6867ff6665),
([w3,w2,w0,w11,w4],dL 0x19,dS 0x1916030b0604080a0c050e0201,dH 0x716d6c6bff6e6d67ff706c6b67ff666501ff6f6501ff666501ff6e6d6a68ff6c6b6a68ff6a696867ff666501),
([w29,w3,w2,w0,w4,w9],dL 0x2e009019,dS 0x1210060c0f020a0503010408,dH 0x70ff6fff6e6d6cff6703ff6b67ff6b67ff6902ff6a69ff6a69ff6867ff01ff6665ff6665ff686765ff6665),
([w121,w3,w2,w0,w1,w4],dL 0x2f,dS 0xb020806040c0e030105,dH 0x6c6aff6e6bff6801ff6d6b66ff6701ff6d66ff6b01ff6c6aff6801ff6601ff6b01ff6a01ff6968ff6766ff65),
([w3,w2,w0,w122,w1,w4],dL 0x2f,dS 0x8060b0c030a050201,dH 0x6b01ff6b01ff6dff6c6b6aff6a01ff6a01ff6665ff6901ff6665ff6665ff6867ff6867ff6701ff6867ff6665),
([w17,w6,w3,w2,w0,w1],dL 0x0,dS 0x308040c19061002010a05,dH 0x6e6dff6f67ff6867ff6665ff6665ff6867ff6e6dff6cff6867ff6665ff6b6aff69ff6867ff6665ff),
([w17,w6,w3,w2,w1,w4],dL 0x0,dS 0x30b06040802010a05,dH 0x6a69ff6867ff6d67ff6665ff6665ff6867ff6cff6a69ff6867ff6665ff6bff6a69ff6867ff6665ff),
([w123,w3,w2,w0,w1,w4],dL 0x0,dS 0x30d060408100e02010a,dH 0x6b6aff6968ff6968ff6766ff6e66ff6766ff6d6cff6b6aff6968ff6766ff6d6cff6b6aff6968ff6766ff65),
([w3,w2,w124,w0,w1,w4],dL 0x0,dS 0x190604100c030a050201,dH 0x6e6dff6b6aff6b6aff6e6dff6cff6b6aff6665ff6965ff6665ff6665ff6867ff6867ff6867ff6867ff6665),
([w35,w2,w0,w22,w1,w4],dL 0x31,dS 0x4181208060b160c030a050201,dH 0x71706cff6fff6eff6d6c6aff6b6aff6b6aff6665ff6965ff6665ff6665ff6867ff6867ff01ff6867ff6665),
([w35,w2,w0,w1,w4],dL 0x32,dS 0x1210030b0604080a0c050e0201,dH 0x716d6c6bff706e6d67ff706c6b67ff666501ff6f6501ff666501ff6e6d6a68ff6c6b6a68ff6a696867ff666501),
([w3,w2,w0,w1,w125,w4],dL 0x19,dS 0x1808060b0c041614030a050201,dH 0x6f6eff716e6cff706c01ff6f6e6bff6dff6c6b6aff6665ff6965ff6965ff6665ff6867ff6867ff6867ff6867ff6665),
([w126,w3,w2,w0,w1,w4],dL 0x0,dS 0x3060b04080c02010a05,dH 0x6b6aff6d6cff6b6aff6867ff6e67ff6867ff6665ff6665ff6665ff6867ff6d6cff6b6aff69ff6867ff6665),
([w19,w3,w2,w0,w22,w4],dL 0x3033,dS 0x160818100c02010a05,dH 0x2ff6a69ff6d69ff6867ff6867ff6867ff6665ff6c6502ff6665ff6867ff6bff01ff6a69ff6867ff6665),
([w3,w2,w0,w127,w1,w4],dL 0x0,dS 0x60b04080c030a050201,dH 0x6c6bff6e6dff6c6bff6e6dff6c6bff6aff6665ff6965ff6665ff6665ff6867ff6867ff6867ff6867ff6665),
([w3,w2,w128,w0,w1,w4],dL 0x17035006,dS 0xb1b0806040c030a050201,dH 0x6c01ff6f6c01ff6e6d01ff6c01ff6b0301ff6aff6665ff6901ff6665ff6502ff6867ff6867ff686701ff6701ff6665)]
noncomputable def p11_D5 : List StD := p11_D5p0 ++ p11_D5p1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p11_C5x0 : levelOK p11_T p11_K p11_P 4 (p11_D4.map Prod.fst) ((p11_D5.drop (0*64)).take 64) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p11_C5x1 : levelOK p11_T p11_K p11_P 4 (p11_D4.map Prod.fst) ((p11_D5.drop (1*64)).take 64) = true := by decide +kernel
theorem p11_I5 : LevelN p11_R p11_T 5 p11_D5 := levelStep p11_B p11_W p11_Q p11_I4 (chunks 64 p11_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p11_C5x0
  · exact p11_C5x1
  ))
set_option maxHeartbeats 0 in
noncomputable def p11_D6 : List StD := [
([w12,w3,w2,w0,w1,w4],dL 0x3004002,dS 0xb03050e0d06040802010a,dH 0x696803ff6f6c6aff696803ff676602ff6e0302ff676602ff6d6a01ff680301ff6c01ff660201ff6b6aff696803ff01ff676602ff6501),
([w13,w3,w2,w0,w1,w4],dL 0x300b002,dS 0x20a080e0b0604030105,dH 0x6c6803ff6b6a69ff6c6803ff6e6602ff670302ff6e6602ff6d6901ff6c0301ff6b01ff660201ff6a69ff6803ff01ff676602ff6501),
([w20,w3,w2,w0,w1,w4],dL 0x3011002,dS 0x10120206080a040c0e030105,dH 0x6c6a03ff706f6d68ff6c6a03ff6e6602ff670302ff6e6602ff6d01ff6c0301ff6b6801ff660201ff01ff6a03ff6968ff676602ff6501),
([w25,w3,w2,w0,w1,w4],dL 0x3014002,dS 0x1203060e050408100c02010a,dH 0x6b6a03ff706e6968ff6b6a03ff676602ff6f0302ff676602ff6e01ff6a0301ff6d6c01ff660201ff01ff6b6a03ff6968ff676602ff6501),
([w3,w2,w15,w0,w1,w4],dL 0x3015,dS 0x80b0c190604030a050201,dH 0x6f6b02ff6e6d6bff6d02ff6c6bff6a02ff02ff666501ff690201ff666501ff666501ff686702ff686702ff686702ff686702ff666501),
([w14,w3,w2,w0,w1,w4],dL 0x1d003,dS 0x40c030a120608010205,dH 0x6e6901ff6d6a69ff6d01ff676602ff6c0201ff676602ff6b6501ff6b6501ff6b6501ff670201ff6a69ff6801ff01ff676602ff6501),
([w3,w2,w5,w0,w1,w4],dL 0x2802601a02400200a021,dS 0xb100f040312080a050201,dH 0x6f6c6a69ff6e6d6aff6c6905ff07ff690605ff04ff666501ff6b6501ff666501ff6501ff6a686702ff69686702ff686702ff670302ff666501),
([w3,w2,w0,w1,w4,w9],dL 0x2402602d028002008029,dS 0x190f16030d0604080a0c050e0201,dH 0x7ff6b0605ff726d6c6bff04ff716d67ff706c6b67ff6501ff666501ff6f6501ff666501ff680302ff6e6d6a68ff6c6b6a68ff6a696867ff666501),
([w17,w3,w2,w0,w1,w4],dL 0x2901e02102400f,dS 0xb1703120e040802010a05,dH 0x6f6c6a69ff6e6c6bff6b6a6904ff686702ff6d6702ff686702ff6c666501ff6a696504ff6b666501ff686702ff05ff6a6904ff03ff686702ff666501),
([w6,w3,w2,w0,w1,w4],dL 0x21020029028010,dS 0x1710030608040102050a,dH 0x6b6a6904ff6e6d6bff6a6904ff686702ff6c6702ff686702ff6b666501ff6a696604ff666501ff686702ff05ff6a6904ff03ff686702ff666501),
([w3,w2,w0,w22,w1,w4],dL 0x3030,dS 0x806100b0416030a0c050e0201,dH 0x6e02ff02ff7102ff706f6e67ff6d6702ff6c67ff666501ff6b0201ff666501ff666501ff6a6802ff6a6802ff6802ff6a696867ff666501),
([w19,w3,w2,w0,w1,w4],dL 0x34003,dS 0x60b080304100c02010a05,dH 0x6e01ff6f6e6a69ff6d6901ff686702ff6c0201ff686702ff666501ff666501ff666501ff670201ff01ff6b01ff6a69ff686702ff666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p11_C6x0 : levelOK p11_T p11_K p11_P 5 (p11_D5.map Prod.fst) ((p11_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p11_I6 : LevelN p11_R p11_T 6 p11_D6 := levelStep p11_B p11_W p11_Q p11_I5 (chunks 64 p11_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p11_C6x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p11_D7 : List StD := [
([w3,w2,w0,w1,w4],dL 0x3002001,dS 0x100b040306080a050e0201,dH 0x6d6b6a03ff6f6e6b67ff6d6a6703ff666501ff6c6501ff666501ff6b696802ff6a69680302ff69686702ff666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p11_C7x0 : levelOK p11_T p11_K p11_P 6 (p11_D6.map Prod.fst) ((p11_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p11_I7 : LevelN p11_R p11_T 7 p11_D7 := levelStep p11_B p11_W p11_Q p11_I6 (chunks 64 p11_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p11_C7x0
  ))
theorem p11_L : LowN p11_R p11_T 8 := lowSearch p11_B p11_I7 (by decide +kernel)
def p2_T : Nat := 0xfffcfaf8ff800000fffcfaf8ff800000
def p2_R : List Nat := [0, 1, 2, 3, 4, 5]
def p2_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,16,24),(4,7,23),(5,3,35)]
theorem p2_B : baseOK p2_T p2_R p2_E = true := by decide +kernel
theorem p2_S0 : SliceN p2_R p2_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p2_B p3_B p3_L (by decide +kernel)
theorem p2_S1 : SliceN p2_R p2_T (0xcccccccccccccccccccccccccccccccc,7,[0, 2, 3, 4, 5]) := mkSlice (w:=2) p2_B p8_B p8_L (by decide +kernel)
theorem p2_S2 : SliceN p2_R p2_T (0xff00ff00ff00ff00ff00ff00ff00ff,8,[0, 1, 2, 4, 5]) := mkSlice (w:=0) p2_B p11_B p11_L (by decide +kernel)
def p2_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]),(0xcccccccccccccccccccccccccccccccc,7,[0, 2, 3, 4, 5]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[0, 1, 2, 4, 5])]
theorem p2_Y : ∀ s ∈ p2_Z, SliceN p2_R p2_T s := by
  unfold p2_Z
  simp only [List.forall_mem_cons]
  exact ⟨p2_S0,p2_S1,p2_S2,by simp⟩
noncomputable def p2_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3]
def p2_P : List (Nat × Nat) := [(40,41),(22,23),(33,35),(21,23)]
noncomputable def p2_K : List CutV := p2_C.map (mkCut p2_Z)
theorem p2_W : ∀ c ∈ p2_K, CutP p2_R p2_T c := cutsGood p2_Y (by decide +kernel)
theorem p2_Q : p2_P.all (sepOK p2_T) = true := by decide +kernel
def p2_D7 : List StD := []
theorem p2_I7 : LevelN p2_R p2_T 7 p2_D7 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p2_D8 : List StD := [
([w3,w2,w0,w1,w4,w41],dL 0x3002001,dS 0x4030201,dH 0x3ff03ff03ff03ff03ff03ff03ff03ff670302ff686702ff666501ff666501ff666501ff666501ff666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p2_C8x0 : levelOK p2_T p2_K p2_P 7 (p2_D7.map Prod.fst) ((p2_D8.drop (0*64)).take 64) = true := by decide +kernel
theorem p2_I8 : LevelN p2_R p2_T 8 p2_D8 := levelStep p2_B p2_W p2_Q p2_I7 (chunks 64 p2_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p2_C8x0
  ))
theorem p2_L : LowN p2_R p2_T 9 := lowSearch p2_B p2_I8 (by decide +kernel)
def ptopT : Nat := 0xfffffff0ffeeffe0ffffc00000000000
def ptopR : List Nat := [0, 1, 2, 3, 4, 5, 6]
def ptopE : List (Nat × Nat × Nat) := [(0,68,69),(1,44,46),(2,42,46),(3,38,46),(4,32,48),(5,14,46),(6,5,69)]
theorem ptopB : baseOK ptopT ptopR ptopE = true := by decide +kernel
theorem ptopS0 : SliceN ptopR ptopT (0x55555555555555555555555555555555,9,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=0) ptopB p2_B p2_L (by decide +kernel)
def ptopZ : List SliceD := [(0x55555555555555555555555555555555,9,[1, 2, 3, 4, 5, 6])]
theorem ptopY : ∀ s ∈ ptopZ, SliceN ptopR ptopT s := by
  unfold ptopZ
  simp only [List.forall_mem_cons]
  exact ⟨ptopS0,by simp⟩
noncomputable def ptopC : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def ptopP : List (Nat × Nat) := []
noncomputable def ptopK : List CutV := ptopC.map (mkCut ptopZ)
theorem ptopW : ∀ c ∈ ptopK, CutP ptopR ptopT c := cutsGood ptopY (by decide +kernel)
theorem ptopQ : ptopP.all (sepOK ptopT) = true := by decide +kernel
def ptopD8 : List StD := []
theorem ptopI8 : LevelN ptopR ptopT 8 ptopD8 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def ptopD9 : List StD := [
([w3,w2,w0,w1,w4,w41,w153],dL 0x1,dS 0x0,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC9x0 : levelOK ptopT ptopK ptopP 8 (ptopD8.map Prod.fst) ((ptopD9.drop (0*64)).take 64) = true := by decide +kernel
theorem ptopI9 : LevelN ptopR ptopT 9 ptopD9 := levelStep ptopB ptopW ptopQ ptopI8 (chunks 64 ptopD9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC9x0
  ))
theorem ptopL : LowN ptopR ptopT 10 := lowSearch ptopB ptopI9 (by decide +kernel)

def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W ptopT
theorem graph_proper : proper graph := (baseOK_ok ptopB).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem inList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←inList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem inTable : ∀ r : Row, bit r graph = target (sample r) := by decide +kernel
theorem inEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
theorem physicalSigned (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok ptopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (inEval C legal C.output r).trans ((computes (sample r)).trans (inTable r).symm)
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W ptopT) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes : Impossible true graph 9 theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := ptopL q bank built hit
  omega
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 10 ≤ t := by
  intro t h
  obtain ⟨C,legal,hs,correct⟩ := h
  obtain ⟨k,hk,run⟩ := physicalSigned C legal correct
  have hc : C.gates.countP (fun q => !isNot q) ≤ C.gates.length := List.countP_le_length
  have hs' : C.gates.length ≤ t := hs
  by_contra hlt
  exact excludes k (by omega) run

end PEqualNP.Outside.V_meta_108334__k10_aux

theorem PEqualNP.Outside.V_meta_108334__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732495473438626958178898673664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732495473438626958178898673664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_108334__k10_aux.upper, PEqualNP.Outside.V_meta_108334__k10_aux.lower⟩

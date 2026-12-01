import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_107332__k10_aux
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

def target (x : Fin 7 → Bool) : Bool := (340204481279599317723507710329345802240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def wit : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [1, 4]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.and, [15, 10]⟩], 16⟩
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
def w1 : Nat := dw 0xcccccccccccccccc
def w2 : Nat := dw 0xffff0000ffff0000
def w3 : Nat := dw 0xffffffff00000000
def w4 : Nat := dw 0xff00ff00ff00ff00
def w5 : Nat := dw 0xaaaaaaaaaaaaaaaa
def w6 : Nat := dw 0xffff000000000000
def w7 : Nat := dw 0xaa00aa00aa00aa00
def w8 : Nat := dw 0xff000000ff00
def w9 : Nat := dw 0xff00ff00ff00
def w10 : Nat := dw 0xffff00000000
def w11 : Nat := dw 0xc0c0c0c0c0c0c0c
def w12 : Nat := dw 0xff00ff0000000000
def w13 : Nat := dw 0xff000000ff000000
def w14 : Nat := dw 0x5500550055005500
def w15 : Nat := dw 0xff00ff00ff000000
def w16 : Nat := dw 0xffff0000
def w17 : Nat := dw 0xaaaaaaaaaaaa
def w18 : Nat := dw 0xffffffffffff0000
def w19 : Nat := dw 0xff00ff00
def w20 : Nat := dw 0xffffaa00ffffaa00
def w21 : Nat := dw 0x55ff000055ff0000
def w22 : Nat := dw 0xffffaaaaaaaaaaaa
def w23 : Nat := dw 0xffffff00ff00ff00
def w24 : Nat := dw 0xffffaa00aa00aa00
def w25 : Nat := dw 0xff0000000000
def w26 : Nat := dw 0xffff00ff00000000
def w27 : Nat := dw 0xffffff00ffff0000
def w28 : Nat := dw 0xaaaaaaaaaaaa0000
def w29 : Nat := dw 0xaaaaaa00aaaaaa
def w30 : Nat := dw 0xf0f0f000f0f0f0
def w31 : Nat := dw 0xaaaaaa00aaaaaa00
def w32 : Nat := dw 0xf0f0f000f0f0f000
def w33 : Nat := dw 0xffffff00ffffff00
def w34 : Nat := dw 0xff000000ff0000
def w35 : Nat := dw 0x5500ff005500ff00
def w36 : Nat := dw 0xff005500ff005500
def w37 : Nat := dw 0x55005500ff00ff00
def w38 : Nat := dw 0xffffaaaaffff0000
def w39 : Nat := dw 0x55550000ffff0000
def w40 : Nat := dw 0xff00ff0055005500
def w41 : Nat := dw 0xffff0000ffffaaaa
def w42 : Nat := dw 0xffff000055550000
def w43 : Nat := dw 0xff00000000000000
def w44 : Nat := dw 0xffffff00000000
def w45 : Nat := dw 0xff0000ffff0000
def w46 : Nat := dw 0xffff0000ffffff00
def w47 : Nat := dw 0xffff000000ff0000
def w48 : Nat := dw 0xff00ff000000ff00
def w49 : Nat := dw 0xff000000ff00ff00
def w50 : Nat := dw 0xaaaa0000aaaa0000
def w51 : Nat := dw 0xaaaa0000aaaa
def w52 : Nat := dw 0xaaaaaaaa00000000
def w53 : Nat := dw 0xaaaaaaaa
def w54 : Nat := dw 0xffff550055005500
def w55 : Nat := dw 0xaaffaaffaaff0000
def w56 : Nat := dw 0xff00aa00ff00
def w57 : Nat := dw 0xff00550055005500
def w58 : Nat := dw 0xaa00aa00aa00
def w59 : Nat := dw 0x550055005500
def w60 : Nat := dw 0xffffffff0000
def w61 : Nat := dw 0x550055005500ff00
def w62 : Nat := dw 0x5500550055000000
def w63 : Nat := 0xffffffffffffffff0000000000000000
def p5_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def p5_R : List Nat := [0, 1, 2]
def p5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem p5_B : baseOK p5_T p5_R p5_E = true := by decide +kernel
def p5_Z : List SliceD := []
theorem p5_Y : ∀ s ∈ p5_Z, SliceN p5_R p5_T s := by intro s h; cases h
noncomputable def p5_C : List (Nat × List (Nat × Nat × Nat)) := []
def p5_P : List (Nat × Nat) := [(4,6),(4,5),(1,3),(2,3),(2,6),(1,5)]
noncomputable def p5_K : List CutV := p5_C.map (mkCut p5_Z)
theorem p5_W : ∀ c ∈ p5_K, CutP p5_R p5_T c := cutsGood p5_Y (by decide +kernel)
theorem p5_Q : p5_P.all (sepOK p5_T) = true := by decide +kernel
def p5_D2 : List StD := []
theorem p5_I2 : LevelN p5_R p5_T 2 p5_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p5_D3 : List StD := [
([w5,w1,w0],dL 0x0,dS 0x60504030201,dH 0x6a696765ff6a696866ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p5_C3x0 : levelOK p5_T p5_K p5_P 2 (p5_D2.map Prod.fst) ((p5_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p5_I3 : LevelN p5_R p5_T 3 p5_D3 := levelStep p5_B p5_W p5_Q p5_I2 (chunks 64 p5_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p5_C3x0
  ))
theorem p5_L : LowN p5_R p5_T 4 := lowSearch p5_B p5_I3 (by decide +kernel)
def p4_T : Nat := 0xa880a880a880a880a880a880a880a880
def p4_R : List Nat := [0, 1, 2, 3]
def p4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem p4_B : baseOK p4_T p4_R p4_E = true := by decide +kernel
theorem p4_S0 : SliceN p4_R p4_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) p4_B p5_B p5_L (by decide +kernel)
def p4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3])]
theorem p4_Y : ∀ s ∈ p4_Z, SliceN p4_R p4_T s := by
  unfold p4_Z
  simp only [List.forall_mem_cons]
  exact ⟨p4_S0,by simp⟩
noncomputable def p4_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p4_P : List (Nat × Nat) := []
noncomputable def p4_K : List CutV := p4_C.map (mkCut p4_Z)
theorem p4_W : ∀ c ∈ p4_K, CutP p4_R p4_T c := cutsGood p4_Y (by decide +kernel)
theorem p4_Q : p4_P.all (sepOK p4_T) = true := by decide +kernel
def p4_D3 : List StD := []
theorem p4_I3 : LevelN p4_R p4_T 3 p4_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p4_D4 : List StD := [
([w5,w1,w0,w4],dL 0x1,dS 0x0,dH 0x1ff01ff01ff01ff01ff01)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p4_C4x0 : levelOK p4_T p4_K p4_P 3 (p4_D3.map Prod.fst) ((p4_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p4_I4 : LevelN p4_R p4_T 4 p4_D4 := levelStep p4_B p4_W p4_Q p4_I3 (chunks 64 p4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p4_C4x0
  ))
theorem p4_L : LowN p4_R p4_T 5 := lowSearch p4_B p4_I4 (by decide +kernel)
def p3_T : Nat := 0xccc08000ccc08000ccc08000ccc08000
def p3_R : List Nat := [0, 1, 2, 3, 4]
def p3_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,6,22)]
theorem p3_B : baseOK p3_T p3_R p3_E = true := by decide +kernel
theorem p3_S0 : SliceN p3_R p3_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) p3_B p4_B p4_L (by decide +kernel)
def p3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4])]
theorem p3_Y : ∀ s ∈ p3_Z, SliceN p3_R p3_T s := by
  unfold p3_Z
  simp only [List.forall_mem_cons]
  exact ⟨p3_S0,by simp⟩
noncomputable def p3_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p3_P : List (Nat × Nat) := [(20,22)]
noncomputable def p3_K : List CutV := p3_C.map (mkCut p3_Z)
theorem p3_W : ∀ c ∈ p3_K, CutP p3_R p3_T c := cutsGood p3_Y (by decide +kernel)
theorem p3_Q : p3_P.all (sepOK p3_T) = true := by decide +kernel
def p3_D4 : List StD := []
theorem p3_I4 : LevelN p3_R p3_T 4 p3_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p3_D5 : List StD := [
([w5,w1,w0,w4,w2],dL 0x1,dS 0x1,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff6501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p3_C5x0 : levelOK p3_T p3_K p3_P 4 (p3_D4.map Prod.fst) ((p3_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p3_I5 : LevelN p3_R p3_T 5 p3_D5 := levelStep p3_B p3_W p3_Q p3_I4 (chunks 64 p3_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p3_C5x0
  ))
theorem p3_L : LowN p3_R p3_T 6 := lowSearch p3_B p3_I5 (by decide +kernel)
def p6_T : Nat := 0xeee0e000eee0e000eee0e000eee0e000
def p6_R : List Nat := [0, 1, 2, 3, 4]
def p6_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,5,21)]
theorem p6_B : baseOK p6_T p6_R p6_E = true := by decide +kernel
theorem p6_S0 : SliceN p6_R p6_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) p6_B p4_B p4_L (by decide +kernel)
def p6_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4])]
theorem p6_Y : ∀ s ∈ p6_Z, SliceN p6_R p6_T s := by
  unfold p6_Z
  simp only [List.forall_mem_cons]
  exact ⟨p6_S0,by simp⟩
noncomputable def p6_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p6_P : List (Nat × Nat) := [(12,14),(12,13)]
noncomputable def p6_K : List CutV := p6_C.map (mkCut p6_Z)
theorem p6_W : ∀ c ∈ p6_K, CutP p6_R p6_T c := cutsGood p6_Y (by decide +kernel)
theorem p6_Q : p6_P.all (sepOK p6_T) = true := by decide +kernel
def p6_D4 : List StD := []
theorem p6_I4 : LevelN p6_R p6_T 4 p6_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p6_D5 : List StD := [
([w5,w1,w0,w4,w2],dL 0x1,dS 0x201,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p6_C5x0 : levelOK p6_T p6_K p6_P 4 (p6_D4.map Prod.fst) ((p6_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p6_I5 : LevelN p6_R p6_T 5 p6_D5 := levelStep p6_B p6_W p6_Q p6_I4 (chunks 64 p6_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p6_C5x0
  ))
theorem p6_L : LowN p6_R p6_T 6 := lowSearch p6_B p6_I5 (by decide +kernel)
def p8_T : Nat := 0xf880f880f880f880f880f880f880f880
def p8_R : List Nat := [0, 1, 2, 3]
def p8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem p8_B : baseOK p8_T p8_R p8_E = true := by decide +kernel
theorem p8_S0 : SliceN p8_R p8_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) p8_B p5_B p5_L (by decide +kernel)
def p8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3])]
theorem p8_Y : ∀ s ∈ p8_Z, SliceN p8_R p8_T s := by
  unfold p8_Z
  simp only [List.forall_mem_cons]
  exact ⟨p8_S0,by simp⟩
noncomputable def p8_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p8_P : List (Nat × Nat) := []
noncomputable def p8_K : List CutV := p8_C.map (mkCut p8_Z)
theorem p8_W : ∀ c ∈ p8_K, CutP p8_R p8_T c := cutsGood p8_Y (by decide +kernel)
theorem p8_Q : p8_P.all (sepOK p8_T) = true := by decide +kernel
def p8_D3 : List StD := []
theorem p8_I3 : LevelN p8_R p8_T 3 p8_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p8_D4 : List StD := [
([w5,w1,w0,w4],dL 0x1,dS 0x0,dH 0x1ff01ff01ff01ff01ff01)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p8_C4x0 : levelOK p8_T p8_K p8_P 3 (p8_D3.map Prod.fst) ((p8_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p8_I4 : LevelN p8_R p8_T 4 p8_D4 := levelStep p8_B p8_W p8_Q p8_I3 (chunks 64 p8_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p8_C4x0
  ))
theorem p8_L : LowN p8_R p8_T 5 := lowSearch p8_B p8_I4 (by decide +kernel)
def p9_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def p9_R : List Nat := [0, 1, 2, 3]
def p9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem p9_B : baseOK p9_T p9_R p9_E = true := by decide +kernel
theorem p9_S0 : SliceN p9_R p9_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) p9_B p5_B p5_L (by decide +kernel)
def p9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3])]
theorem p9_Y : ∀ s ∈ p9_Z, SliceN p9_R p9_T s := by
  unfold p9_Z
  simp only [List.forall_mem_cons]
  exact ⟨p9_S0,by simp⟩
noncomputable def p9_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p9_P : List (Nat × Nat) := [(8,10)]
noncomputable def p9_K : List CutV := p9_C.map (mkCut p9_Z)
theorem p9_W : ∀ c ∈ p9_K, CutP p9_R p9_T c := cutsGood p9_Y (by decide +kernel)
theorem p9_Q : p9_P.all (sepOK p9_T) = true := by decide +kernel
def p9_D3 : List StD := []
theorem p9_I3 : LevelN p9_R p9_T 3 p9_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p9_D4 : List StD := [
([w5,w1,w0,w4],dL 0x1,dS 0x1,dH 0x1ff01ff01ff01ff01ff6501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C4x0 : levelOK p9_T p9_K p9_P 3 (p9_D3.map Prod.fst) ((p9_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p9_I4 : LevelN p9_R p9_T 4 p9_D4 := levelStep p9_B p9_W p9_Q p9_I3 (chunks 64 p9_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p9_C4x0
  ))
theorem p9_L : LowN p9_R p9_T 5 := lowSearch p9_B p9_I4 (by decide +kernel)
def p10_T : Nat := 0xfea0fea0fea0fea0fea0fea0fea0fea0
def p10_R : List Nat := [0, 1, 2, 3]
def p10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,1,9)]
theorem p10_B : baseOK p10_T p10_R p10_E = true := by decide +kernel
theorem p10_S0 : SliceN p10_R p10_T (0x33333333333333333333333333333333,4,[0, 2, 3]) := mkSlice (w:=0) p10_B p5_B p5_L (by decide +kernel)
def p10_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0, 2, 3])]
theorem p10_Y : ∀ s ∈ p10_Z, SliceN p10_R p10_T s := by
  unfold p10_Z
  simp only [List.forall_mem_cons]
  exact ⟨p10_S0,by simp⟩
noncomputable def p10_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p10_P : List (Nat × Nat) := [(8,10),(4,5)]
noncomputable def p10_K : List CutV := p10_C.map (mkCut p10_Z)
theorem p10_W : ∀ c ∈ p10_K, CutP p10_R p10_T c := cutsGood p10_Y (by decide +kernel)
theorem p10_Q : p10_P.all (sepOK p10_T) = true := by decide +kernel
def p10_D3 : List StD := []
theorem p10_I3 : LevelN p10_R p10_T 3 p10_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p10_D4 : List StD := [
([w5,w1,w0,w4],dL 0x1,dS 0x201,dH 0x1ff01ff01ff01ff01ff666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p10_C4x0 : levelOK p10_T p10_K p10_P 3 (p10_D3.map Prod.fst) ((p10_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p10_I4 : LevelN p10_R p10_T 4 p10_D4 := levelStep p10_B p10_W p10_Q p10_I3 (chunks 64 p10_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p10_C4x0
  ))
theorem p10_L : LowN p10_R p10_T 5 := lowSearch p10_B p10_I4 (by decide +kernel)
def p7_T : Nat := 0xffe0a000ffe0a000ffe0a000ffe0a000
def p7_R : List Nat := [0, 1, 2, 3, 4]
def p7_E : List (Nat × Nat × Nat) := [(0,12,13),(1,20,22),(2,9,13),(3,5,13),(4,5,21)]
theorem p7_B : baseOK p7_T p7_R p7_E = true := by decide +kernel
theorem p7_S0 : SliceN p7_R p7_T (0x33333333333333333333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) p7_B p8_B p8_L (by decide +kernel)
theorem p7_S1 : SliceN p7_R p7_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) p7_B p9_B p9_L (by decide +kernel)
theorem p7_S2 : SliceN p7_R p7_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) p7_B p10_B p10_L (by decide +kernel)
theorem p7_S3 : SliceN p7_R p7_T (0x22222222222222222222222222222222,4,[2, 3, 4]) := mkSlice (w:=1) p7_B p5_B p5_L (by decide +kernel)
def p7_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0, 2, 3, 4]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]),(0x22222222222222222222222222222222,4,[2, 3, 4])]
theorem p7_Y : ∀ s ∈ p7_Z, SliceN p7_R p7_T s := by
  unfold p7_Z
  simp only [List.forall_mem_cons]
  exact ⟨p7_S0,p7_S1,p7_S2,p7_S3,by simp⟩
noncomputable def p7_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x3020104,dC 0x4030102,dC 0x4030103,dC 0x3020204,dC 0x4030202,dC 0x4030203,dC 0x4030302,dC 0x4030301,dC 0x4030401,dC 0x4030402]
def p7_P : List (Nat × Nat) := [(18,22),(9,13),(20,21),(12,13),(13,14),(12,15),(5,13),(7,13),(5,15),(5,21),(7,21),(4,22),(14,22),(16,24),(8,24),(18,24),(20,22),(8,26),(0,24)]
noncomputable def p7_K : List CutV := p7_C.map (mkCut p7_Z)
theorem p7_W : ∀ c ∈ p7_K, CutP p7_R p7_T c := cutsGood p7_Y (by decide +kernel)
theorem p7_Q : p7_P.all (sepOK p7_T) = true := by decide +kernel
def p7_D3 : List StD := []
theorem p7_I3 : LevelN p7_R p7_T 3 p7_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p7_D4 : List StD := [
([w29,w1,w0,w4,w2],dL 0x0,dS 0xd0c0b0a090807040201060503,dH 0x716e6bff6968ff6968ff706f6eff6d6c6bff6968ff6a65ff6a65ff696865ff676665),
([w30,w5,w1,w4,w2],dL 0x0,dS 0xd0c0b0a090807040605030201,dH 0x716e6bff706f6eff6d6c6bff6a67ff6a67ff696867ff6665ff6665ff6665ff6665),
([w31,w1,w0,w4,w2],dL 0x0,dS 0xd0c0f11100e040201060503,dH 0x706e6bff6968ff6968ff6f6e6dff6d6c6bff6968ff6a65ff6a65ff696865ff676665),
([w5,w1,w32,w4,w2],dL 0x0,dS 0xd120f11100e040201060503,dH 0x706e6bff6968ff6968ff6f6e6dff6d6c6bff6968ff6a65ff6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p7_C4x0 : levelOK p7_T p7_K p7_P 3 (p7_D3.map Prod.fst) ((p7_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p7_I4 : LevelN p7_R p7_T 4 p7_D4 := levelStep p7_B p7_W p7_Q p7_I3 (chunks 64 p7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p7_C4x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p7_D5 : List StD := [
([w5,w1,w0,w13,w4,w2],dL 0x7006005,dS 0x70a0d0f0e040201060503,dH 0x6f6e6dff6cff6bff6968ff6968ff6803ff0201ff0201ff0201ff6801ff6a65ff6a6501ff6501ff696865ff676665),
([w5,w1,w0,w4,w2,w33],dL 0xa009008,dS 0xa070f0e0d121110040201060503,dH 0x72ff71ff706f6eff6803ff6968ff6968ff6c0201ff6d6c01ff6c6b01ff6801ff6501ff6a65ff6a65ff696865ff676665),
([w8,w5,w1,w0,w4,w2],dL 0xc00b,dS 0x130e0a0f070201110403,dH 0x6e6d6cff6968ff6968ff0201ff0201ff0201ff6665ff6665ff6968ff0201ff6bff6aff6968ff670201ff6665),
([w34,w5,w1,w0,w4,w2],dL 0xe00d,dS 0x130f070a0e0102110304,dH 0x6e6d6cff6968ff6968ff0201ff0201ff0201ff6665ff6665ff6968ff0201ff6bff6aff6968ff670201ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p7_C5x0 : levelOK p7_T p7_K p7_P 4 (p7_D4.map Prod.fst) ((p7_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p7_I5 : LevelN p7_R p7_T 5 p7_D5 := levelStep p7_B p7_W p7_Q p7_I4 (chunks 64 p7_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p7_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p7_D6 : List StD := [
([w5,w1,w0,w4,w2],dL 0x4003002001,dS 0xe0f070a04030201,dH 0x6c6b6a69ff666503ff666503ff0201ff0201ff0201ff686704ff686704ff666503ff0201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p7_C6x0 : levelOK p7_T p7_K p7_P 5 (p7_D5.map Prod.fst) ((p7_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p7_I6 : LevelN p7_R p7_T 6 p7_D6 := levelStep p7_B p7_W p7_Q p7_I5 (chunks 64 p7_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p7_C6x0
  ))
theorem p7_L : LowN p7_R p7_T 7 := lowSearch p7_B p7_I6 (by decide +kernel)
def p11_T : Nat := 0xcc808000cc808000cc808000cc808000
def p11_R : List Nat := [0, 1, 2, 3, 4]
def p11_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,7,23)]
theorem p11_B : baseOK p11_T p11_R p11_E = true := by decide +kernel
theorem p11_S0 : SliceN p11_R p11_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) p11_B p4_B p4_L (by decide +kernel)
def p11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4])]
theorem p11_Y : ∀ s ∈ p11_Z, SliceN p11_R p11_T s := by
  unfold p11_Z
  simp only [List.forall_mem_cons]
  exact ⟨p11_S0,by simp⟩
noncomputable def p11_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p11_P : List (Nat × Nat) := [(24,26)]
noncomputable def p11_K : List CutV := p11_C.map (mkCut p11_Z)
theorem p11_W : ∀ c ∈ p11_K, CutP p11_R p11_T c := cutsGood p11_Y (by decide +kernel)
theorem p11_Q : p11_P.all (sepOK p11_T) = true := by decide +kernel
def p11_D4 : List StD := []
theorem p11_I4 : LevelN p11_R p11_T 4 p11_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p11_D5 : List StD := [
([w5,w1,w0,w4,w2],dL 0x1,dS 0x1,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff6501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p11_C5x0 : levelOK p11_T p11_K p11_P 4 (p11_D4.map Prod.fst) ((p11_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p11_I5 : LevelN p11_R p11_T 5 p11_D5 := levelStep p11_B p11_W p11_Q p11_I4 (chunks 64 p11_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p11_C5x0
  ))
theorem p11_L : LowN p11_R p11_T 6 := lowSearch p11_B p11_I5 (by decide +kernel)
def p12_T : Nat := 0xeec00000eec00000eec00000eec00000
def p12_R : List Nat := [0, 1, 2, 3, 4]
def p12_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22)]
theorem p12_B : baseOK p12_T p12_R p12_E = true := by decide +kernel
def p12_Z : List SliceD := []
theorem p12_Y : ∀ s ∈ p12_Z, SliceN p12_R p12_T s := by intro s h; cases h
noncomputable def p12_C : List (Nat × List (Nat × Nat × Nat)) := []
def p12_P : List (Nat × Nat) := [(20,22),(21,22),(20,23),(18,22),(19,22),(18,23),(18,26),(17,25),(6,22),(7,22),(6,23),(24,26),(9,25),(21,25)]
noncomputable def p12_K : List CutV := p12_C.map (mkCut p12_Z)
theorem p12_W : ∀ c ∈ p12_K, CutP p12_R p12_T c := cutsGood p12_Y (by decide +kernel)
theorem p12_Q : p12_P.all (sepOK p12_T) = true := by decide +kernel
def p12_D3 : List StD := []
theorem p12_I3 : LevelN p12_R p12_T 3 p12_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p12_D4 : List StD := [
([w5,w1,w0,w4,w2],dL 0x0,dS 0xe0d0c0b0a090807060504030201,dH 0x716dff716dff726b68ff716dff7065ff7065ff6f6e6dff6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p12_C4x0 : levelOK p12_T p12_K p12_P 3 (p12_D3.map Prod.fst) ((p12_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p12_I4 : LevelN p12_R p12_T 4 p12_D4 := levelStep p12_B p12_W p12_Q p12_I3 (chunks 64 p12_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p12_C4x0
  ))
theorem p12_L : LowN p12_R p12_T 5 := lowSearch p12_B p12_I4 (by decide +kernel)
def p13_T : Nat := 0xeec0eec0eec0eec0eec0eec0eec0eec0
def p13_R : List Nat := [0, 1, 2, 3]
def p13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem p13_B : baseOK p13_T p13_R p13_E = true := by decide +kernel
def p13_Z : List SliceD := []
theorem p13_Y : ∀ s ∈ p13_Z, SliceN p13_R p13_T s := by intro s h; cases h
noncomputable def p13_C : List (Nat × List (Nat × Nat × Nat)) := []
def p13_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(2,10),(1,9),(8,10),(5,9)]
noncomputable def p13_K : List CutV := p13_C.map (mkCut p13_Z)
theorem p13_W : ∀ c ∈ p13_K, CutP p13_R p13_T c := cutsGood p13_Y (by decide +kernel)
theorem p13_Q : p13_P.all (sepOK p13_T) = true := by decide +kernel
def p13_D2 : List StD := []
theorem p13_I2 : LevelN p13_R p13_T 2 p13_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p13_D3 : List StD := [
([w5,w1,w0,w4],dL 0x0,dS 0xa090807060504030201,dH 0x6e6b68ff6d65ff6d65ff6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p13_C3x0 : levelOK p13_T p13_K p13_P 2 (p13_D2.map Prod.fst) ((p13_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p13_I3 : LevelN p13_R p13_T 3 p13_D3 := levelStep p13_B p13_W p13_Q p13_I2 (chunks 64 p13_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p13_C3x0
  ))
theorem p13_L : LowN p13_R p13_T 4 := lowSearch p13_B p13_I3 (by decide +kernel)
def p14_T : Nat := 0xfcf8a800fcf8a800fcf8a800fcf8a800
def p14_R : List Nat := [0, 1, 2, 3, 4]
def p14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,3,19)]
theorem p14_B : baseOK p14_T p14_R p14_E = true := by decide +kernel
theorem p14_S0 : SliceN p14_R p14_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) p14_B p10_B p10_L (by decide +kernel)
def p14_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4])]
theorem p14_Y : ∀ s ∈ p14_Z, SliceN p14_R p14_T s := by
  unfold p14_Z
  simp only [List.forall_mem_cons]
  exact ⟨p14_S0,by simp⟩
noncomputable def p14_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p14_P : List (Nat × Nat) := [(24,26),(12,13),(9,11),(10,11),(16,20),(9,13),(18,26),(18,19),(3,11),(4,20),(3,19),(18,22)]
noncomputable def p14_K : List CutV := p14_C.map (mkCut p14_Z)
theorem p14_W : ∀ c ∈ p14_K, CutP p14_R p14_T c := cutsGood p14_Y (by decide +kernel)
theorem p14_Q : p14_P.all (sepOK p14_T) = true := by decide +kernel
def p14_D4 : List StD := []
theorem p14_I4 : LevelN p14_R p14_T 4 p14_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p14_D5 : List StD := [
([w5,w1,w0,w4,w2],dL 0x1,dS 0xc0b0a090807060504030201,dH 0x1ff01ff01ff01ff01ff70696501ff6f6e6c66ff6d6c6b66ff6a696866ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p14_C5x0 : levelOK p14_T p14_K p14_P 4 (p14_D4.map Prod.fst) ((p14_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p14_I5 : LevelN p14_R p14_T 5 p14_D5 := levelStep p14_B p14_W p14_Q p14_I4 (chunks 64 p14_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p14_C5x0
  ))
theorem p14_L : LowN p14_R p14_T 6 := lowSearch p14_B p14_I5 (by decide +kernel)
def p15_T : Nat := 0xc880c880c880c880c880c880c880c880
def p15_R : List Nat := [0, 1, 2, 3]
def p15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem p15_B : baseOK p15_T p15_R p15_E = true := by decide +kernel
theorem p15_S0 : SliceN p15_R p15_T (0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3]) := mkSlice (w:=2) p15_B p5_B p5_L (by decide +kernel)
def p15_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3])]
theorem p15_Y : ∀ s ∈ p15_Z, SliceN p15_R p15_T s := by
  unfold p15_Z
  simp only [List.forall_mem_cons]
  exact ⟨p15_S0,by simp⟩
noncomputable def p15_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p15_P : List (Nat × Nat) := [(12,14)]
noncomputable def p15_K : List CutV := p15_C.map (mkCut p15_Z)
theorem p15_W : ∀ c ∈ p15_K, CutP p15_R p15_T c := cutsGood p15_Y (by decide +kernel)
theorem p15_Q : p15_P.all (sepOK p15_T) = true := by decide +kernel
def p15_D3 : List StD := []
theorem p15_I3 : LevelN p15_R p15_T 3 p15_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p15_D4 : List StD := [
([w5,w1,w0,w4],dL 0x1,dS 0x1,dH 0x1ff01ff01ff01ff01ff6501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p15_C4x0 : levelOK p15_T p15_K p15_P 3 (p15_D3.map Prod.fst) ((p15_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p15_I4 : LevelN p15_R p15_T 4 p15_D4 := levelStep p15_B p15_W p15_Q p15_I3 (chunks 64 p15_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p15_C4x0
  ))
theorem p15_L : LowN p15_R p15_T 5 := lowSearch p15_B p15_I4 (by decide +kernel)
def p16_T : Nat := 0xfcfcf800fcfcf800fcfcf800fcfcf800
def p16_R : List Nat := [0, 1, 2, 3, 4]
def p16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem p16_B : baseOK p16_T p16_R p16_E = true := by decide +kernel
def p16_Z : List SliceD := []
theorem p16_Y : ∀ s ∈ p16_Z, SliceN p16_R p16_T s := by intro s h; cases h
noncomputable def p16_C : List (Nat × List (Nat × Nat × Nat)) := []
def p16_P : List (Nat × Nat) := [(16,18),(9,11),(10,11),(9,12),(8,12),(4,12),(2,11),(3,18),(2,18),(10,12),(3,11),(6,18),(10,18)]
noncomputable def p16_K : List CutV := p16_C.map (mkCut p16_Z)
theorem p16_W : ∀ c ∈ p16_K, CutP p16_R p16_T c := cutsGood p16_Y (by decide +kernel)
theorem p16_Q : p16_P.all (sepOK p16_T) = true := by decide +kernel
def p16_D3 : List StD := []
theorem p16_I3 : LevelN p16_R p16_T 3 p16_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p16_D4 : List StD := [
([w5,w1,w0,w4,w2],dL 0x0,dS 0xd0c0b0a090807060504030201,dH 0x716d6aff706d69ff6f6aff6665ff6665ff6e6965ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p16_C4x0 : levelOK p16_T p16_K p16_P 3 (p16_D3.map Prod.fst) ((p16_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p16_I4 : LevelN p16_R p16_T 4 p16_D4 := levelStep p16_B p16_W p16_Q p16_I3 (chunks 64 p16_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p16_C4x0
  ))
theorem p16_L : LowN p16_R p16_T 5 := lowSearch p16_B p16_I4 (by decide +kernel)
def p2_T : Nat := 0xfcfcf800a8000000fcfcf800a8000000
def p2_R : List Nat := [0, 1, 2, 3, 4, 5]
def p2_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,25,29),(3,19,27),(4,11,27),(5,11,43)]
theorem p2_B : baseOK p2_T p2_R p2_E = true := by decide +kernel
theorem p2_S0 : SliceN p2_R p2_T (0x33333333333333333333333333333333,6,[0, 2, 3, 4, 5]) := mkSlice (w:=0) p2_B p3_B p3_L (by decide +kernel)
theorem p2_S1 : SliceN p2_R p2_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p2_B p6_B p6_L (by decide +kernel)
theorem p2_S2 : SliceN p2_R p2_T (0xcccccccccccccccccccccccccccccccc,7,[0, 2, 3, 4, 5]) := mkSlice (w:=2) p2_B p7_B p7_L (by decide +kernel)
theorem p2_S3 : SliceN p2_R p2_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0, 1, 3, 4, 5]) := mkSlice (w:=0) p2_B p11_B p11_L (by decide +kernel)
theorem p2_S4 : SliceN p2_R p2_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[1, 3, 4, 5]) := mkSlice (w:=1) p2_B p4_B p4_L (by decide +kernel)
theorem p2_S5 : SliceN p2_R p2_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p2_B p12_B p12_L (by decide +kernel)
theorem p2_S6 : SliceN p2_R p2_T (0x22222222222222222222222222222222,5,[2, 3, 4, 5]) := mkSlice (w:=1) p2_B p4_B p4_L (by decide +kernel)
theorem p2_S7 : SliceN p2_R p2_T (0x55555555000000005555555500000000,4,[1, 2, 3, 4]) := mkSlice (w:=32) p2_B p13_B p13_L (by decide +kernel)
theorem p2_S8 : SliceN p2_R p2_T (0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0, 1, 2, 4, 5]) := mkSlice (w:=8) p2_B p14_B p14_L (by decide +kernel)
theorem p2_S9 : SliceN p2_R p2_T (0x30303030303030303030303030303030,5,[0, 3, 4, 5]) := mkSlice (w:=4) p2_B p9_B p9_L (by decide +kernel)
theorem p2_S10 : SliceN p2_R p2_T (0xf000f000f000f000f000f000f000f00,5,[0, 1, 4, 5]) := mkSlice (w:=8) p2_B p15_B p15_L (by decide +kernel)
theorem p2_S11 : SliceN p2_R p2_T (0x20202020202020202020202020202020,4,[3, 4, 5]) := mkSlice (w:=5) p2_B p5_B p5_L (by decide +kernel)
theorem p2_S12 : SliceN p2_R p2_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,5,[0, 3, 4, 5]) := mkSlice (w:=2) p2_B p8_B p8_L (by decide +kernel)
theorem p2_S13 : SliceN p2_R p2_T (0xffffffff00000000ffffffff00000000,5,[0, 1, 2, 3, 4]) := mkSlice (w:=32) p2_B p16_B p16_L (by decide +kernel)
def p2_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0, 2, 3, 4, 5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1, 2, 3, 4, 5]),(0xcccccccccccccccccccccccccccccccc,7,[0, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0, 1, 3, 4, 5]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[1, 3, 4, 5]),(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]),(0x22222222222222222222222222222222,5,[2, 3, 4, 5]),(0x55555555000000005555555500000000,4,[1, 2, 3, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0, 1, 2, 4, 5]),(0x30303030303030303030303030303030,5,[0, 3, 4, 5]),(0xf000f000f000f000f000f000f000f00,5,[0, 1, 4, 5]),(0x20202020202020202020202020202020,4,[3, 4, 5]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,5,[0, 3, 4, 5]),(0xffffffff00000000ffffffff00000000,5,[0, 1, 2, 3, 4])]
theorem p2_Y : ∀ s ∈ p2_Z, SliceN p2_R p2_T s := by
  unfold p2_Z
  simp only [List.forall_mem_cons]
  exact ⟨p2_S0,p2_S1,p2_S2,p2_S3,p2_S4,p2_S5,p2_S6,p2_S7,p2_S8,p2_S9,p2_S10,p2_S11,p2_S12,p2_S13,by simp⟩
noncomputable def p2_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x5,dC 0x6,dC 0x3010103,dC 0x3020207,dC 0x6040203010103,dC 0x4030402,dC 0x8,dC 0x9,dC 0x4030302,dC 0x201010a,dC 0x3010104,dC 0x3010101,dC 0x4010209,dC 0x4030202,dC 0x4010409,dC 0xb,dC 0x3010104030304,dC 0x3010104030303,dC 0x5030103010103,dC 0x403020b,dC 0x5040109,dC 0x5040409,dC 0x3010401,dC 0x3010403,dC 0x7,dC 0x3010404,dC 0x5040102,dC 0x5040202,dC 0x4030207,dC 0x5040203010403,dC 0x4030205,dC 0x302020c,dC 0x5040209,dC 0x4010103,dC 0x4010109,dC 0x4010303,dC 0x4010309,dC 0x4030102,dC 0x5010103,dC 0x5010109,dC 0x5030302,dC 0x6040205010103,dC 0x5010303,dC 0x5010309,dC 0x5030102,dC 0x4030107,dC 0x403010b,dC 0x5040201,dC 0x403020d,dC 0x403020a,dC 0xa,dC 0x4030103,dC 0x4030104030303,dC 0x6030305040103,dC 0xe,dC 0x6030105040203,dC 0x4030301,dC 0x4030303,dC 0x4030304,dC 0x302030a,dC 0x5030103,dC 0x6040205030103,dC 0x5030303,dC 0x402030a,dC 0x5030304,dC 0x6010305040103,dC 0x5040103,dC 0x5040104,dC 0x403010a,dC 0x5040105040403,dC 0x5040403,dC 0x6010105040203,dC 0x5040203,dC 0x5040204,dC 0x5040302,dC 0x5040303,dC 0x403030a,dC 0x5040304,dC 0x5040309,dC 0x5040402,dC 0x5040401,dC 0x5040404,dC 0x403040a]
def p2_P : List (Nat × Nat) := [(48,50),(26,27),(24,27),(40,44),(28,29),(25,27),(25,29),(36,44),(18,27),(11,27),(42,43),(11,43),(42,44),(13,29),(19,27),(18,50),(12,44),(48,52),(3,27),(41,43),(34,50),(36,52),(34,43),(10,27),(42,50),(38,46),(42,46),(42,58),(20,44),(28,44),(2,50),(20,29),(19,51),(41,45),(35,43),(35,50),(35,51),(26,50),(56,58),(56,60),(26,58),(3,43),(10,58),(20,52)]
noncomputable def p2_K : List CutV := p2_C.map (mkCut p2_Z)
theorem p2_W : ∀ c ∈ p2_K, CutP p2_R p2_T c := cutsGood p2_Y (by decide +kernel)
theorem p2_Q : p2_P.all (sepOK p2_T) = true := by decide +kernel
def p2_D3 : List StD := []
theorem p2_I3 : LevelN p2_R p2_T 3 p2_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p2_D4 : List StD := [
([w8,w1,w0,w24,w3],dL 0x0,dS 0x6050d080a0b0204071401,dH 0x6a69ff6867ff6867ff6f65ff6e69ff6d6765ff6c6bff6a69ff6867ff6665),
([w1,w0,w12,w2,w24],dL 0x0,dS 0xb0a1d0807020514040d01,dH 0x6f69ff6f69ff6e6d6cff6b67ff6b67ff6b67ff6a6965ff6865ff6865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p2_C4x0 : levelOK p2_T p2_K p2_P 3 (p2_D3.map Prod.fst) ((p2_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p2_I4 : LevelN p2_R p2_T 4 p2_D4 := levelStep p2_B p2_W p2_Q p2_I3 (chunks 64 p2_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p2_C4x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p2_D5 : List StD := [
([w8,w7,w1,w0,w20,w3],dL 0x0,dS 0x1107061516040d100c0b050301080a02,dH 0x746cff736f6cff71706fff7268ff717068ff6f6e68ff6d6c65ff6bff6a65ff696865ff6766ff6766ff6766ff6766ff676665),
([w8,w21,w7,w1,w0,w3],dL 0x0,dS 0xd07100c12040106020a0819,dH 0x6f6d6bff6a69ff706b69ff6e6dff6f6bff6a69ff6e6dff6c6bff6a69ff68ff6766ff6766ff6766ff6766ff65),
([w25,w7,w1,w0,w2,w3],dL 0x0,dS 0x150a060d0c19040714010b02,dH 0x706fff6a69ff6a69ff6e67ff6867ff6d6967ff6665ff6665ff6a6965ff6867ff6cff6bff6a69ff6867ff6665),
([w7,w1,w0,w2,w26,w3],dL 0x0,dS 0x101507120a0e040d08170b05020601,dH 0x73ff726eff726e6bff716dff706d6bff6f6e6dff6665ff6665ff6f6e65ff6d6c65ff6967ff6b6a67ff6967ff6867ff6665),
([w8,w7,w1,w0,w6,w3],dL 0x0,dS 0x1012060d15080a19040714010b02,dH 0x72ff6a69ff7169ff7067ff6867ff6f6967ff6665ff6e65ff6a6965ff6867ff6d6cff6bff6a69ff6867ff6665),
([w8,w10,w7,w1,w0,w3],dL 0x0,dS 0x60d0c040714010b02080a,dH 0x6c6bff6f69ff6e6b69ff6867ff6c6b67ff6a69ff6dff6c6bff6a69ff6867ff6665ff6665ff6665ff6665ff6665),
([w7,w1,w0,w2,w27,w3],dL 0x18,dS 0x10191d0a071a14040d17080b05020601,dH 0x6a01ff747372ff71ff706d01ff6a01ff706dff6665ff6f6a65ff6e65ff6d6c65ff6967ff6b6a67ff6967ff6867ff6665),
([w7,w1,w0,w12,w6,w2],dL 0x19,dS 0x15080a1d120714040d100b05020601,dH 0x73ff72717001ff6a01ff6e6cff6f6c6aff6e6cff6d65ff6665ff6d65ff6c6b65ff6967ff6a67ff6967ff6867ff6665),
([w1,w0,w4,w2,w24,w3],dL 0x0,dS 0x1e0b0c0908071202050a0e06040d01,dH 0x726bff737169ff726bff716fff706f6bff6f69ff6e67ff6d67ff6d67ff6d67ff6865ff6c6b65ff6a6965ff6865ff676665),
([w9,w7,w1,w0,w2,w3],dL 0x0,dS 0x7060e1b0503010c10150a04121a090208,dH 0x6c6bff756d69ff6a69ff746fff736bff7269ff6e6d66ff6c6bff7166ff706f66ff6e6d65ff6c6b65ff6a6965ff6865ff676665),
([w1,w0,w4,w2,w54,w3],dL 0x0,dS 0x1c0b081707050212090a0e06040d01,dH 0x726dff7369ff726d69ff706bff716d6bff706bff6f67ff6e6d67ff6c67ff6c6b67ff6865ff6865ff6a6965ff6865ff676665),
([w9,w14,w1,w0,w2,w3],dL 0x0,dS 0x70e040d0b05170a15200601080209,dH 0x6c6bff7371ff726bff6968ff726bff717068ff6f66ff6f6b66ff6e66ff6e6866ff6d65ff6c6b65ff6a65ff696865ff676665),
([w55,w1,w0,w4,w2,w3],dL 0x0,dS 0x1011171507121406040d010b09080205,dH 0x747371ff7268ff727168ff706cff6f6cff6f6c68ff6d6aff6e6aff6d6a68ff6c6b6aff6965ff6965ff686765ff6665ff6665),
([w14,w1,w0,w15,w2,w3],dL 0x0,dS 0x101e170a1507121406040d0b0809050201,dH 0x757471ff7368ff727168ff706cff6f6cff6f6c68ff6d65ff6e65ff6d6865ff6c6b65ff6a66ff6a66ff696866ff6766ff676665),
([w56,w5,w1,w0,w2,w3],dL 0x0,dS 0xe0d0c10150a0b070406010f08,dH 0x6d6cff6a69ff6a69ff6867ff716cff706967ff6f6e6bff6d6c6bff6a69ff6867ff6665ff6665ff6665ff6665ff6665),
([w17,w11,w0,w4,w2,w3],dL 0x0,dS 0x1504070f0a0e0d0b090805020601,dH 0x726dff6f69ff6f69ff7170ff6e6dff6f69ff6665ff6e6d65ff6665ff6cff6b67ff6b67ff6a6967ff6867ff6665),
([w9,w11,w5,w0,w2,w3],dL 0x0,dS 0x1504070b05020a0e0d0f080601,dH 0x716aff706fff6b6aff6e6cff6e6cff6d6cff6665ff6b6a65ff69ff6665ff6867ff6867ff6867ff6867ff6665),
([w11,w28,w0,w4,w2,w3],dL 0x0,dS 0x101107040f0b09080502140d0601,dH 0x7271ff6e6bff6e6bff706fff706fff6e6bff6d69ff6d69ff6c6b69ff6a69ff6665ff6865ff6665ff67ff6665),
([w11,w5,w0,w15,w2,w3],dL 0x0,dS 0x1f1e07040f0b09080502140d0601,dH 0x7271ff6e6bff6e6bff706fff706fff6e6bff6d69ff6d69ff6c6b69ff6a69ff6665ff6865ff6665ff67ff6665),
([w5,w1,w0,w13,w12,w6],dL 0x0,dS 0x19260a1e08160714040d10210b05020601,dH 0x75716aff74736aff737271ff706aff6f6dff6f6dff6665ff6e65ff6665ff6d6c65ff6b6a67ff6967ff6967ff6867ff6665),
([w19,w8,w5,w1,w0,w6],dL 0x0,dS 0x120d1021192607040601020b0a08,dH 0x726bff6a69ff716b69ff706f67ff6c6b67ff6a69ff6eff6665ff6665ff6665ff6dff6c6bff6a69ff6867ff6665),
([w1,w0,w2,w22,w23,w3],dL 0x0,dS 0xc1e0b07060f0802050a0e040d01,dH 0x6d6cff706aff6d6cff727168ff6d6cff706aff6f67ff6d6cff6b6a67ff696867ff6e65ff6d6c65ff6b6a65ff696865ff676665),
([w9,w1,w0,w2,w22,w3],dL 0x0,dS 0x240b0702050a0e040d080f0601,dH 0x706dff716bff706dff6f6aff6e6d6aff6c6b6aff6665ff6e6d65ff6c6b65ff6a6965ff6867ff6867ff6867ff6867ff6665),
([w17,w1,w0,w2,w23,w3],dL 0x0,dS 0x19070f0a0e040d09080b05020601,dH 0x706aff726eff706aff716dff706aff6f6e6dff6665ff706a65ff6f6e65ff6d6c65ff6967ff6b6a67ff6967ff6867ff6665),
([w17,w9,w1,w0,w2,w3],dL 0x0,dS 0x15070a0e040d0b050206010f08,dH 0x716eff706dff6f6e6dff6867ff6f6e67ff6d6c67ff6665ff6665ff6665ff6665ff6b69ff6b69ff6a69ff6867ff6665),
([w1,w0,w57,w4,w2,w3],dL 0x0,dS 0x17150b080712090502060a0e27040d01,dH 0x7369ff746eff7369ff726cff726c69ff71ff7067ff6f67ff6f6e67ff6d6c67ff6b65ff6a6965ff6865ff6865ff676665),
([w58,w9,w1,w0,w2,w3],dL 0x0,dS 0x70e0d0c10150a0804120b0502060109,dH 0x6f6eff74706bff6c6bff6766ff736eff726b66ff71706dff6f6e6dff6c6bff6766ff6a68ff6a68ff6968ff6766ff65),
([w59,w9,w1,w0,w2,w3],dL 0x0,dS 0x70e040d17152009060b0a05020108,dH 0x6e69ff7371ff7269ff6b66ff7269ff717066ff6f6cff6e69ff6d6cff6b66ff6a67ff6a6967ff6867ff686766ff65),
([w5,w1,w0,w15,w6,w2],dL 0x0,dS 0x150f26120c14040d0b1021090805020601,dH 0x75ff7469ff736b69ff726fff726f6bff7169ff7065ff6665ff6665ff6f6e65ff6d67ff6c6b67ff6a6967ff6867ff6665),
([w60,w5,w1,w0,w4,w2],dL 0x0,dS 0x70f14040d0b090805021106010c10,dH 0x726cff7370ff726cff7167ff6867ff706f67ff6e6aff6d6c6aff6b6aff6867ff6665ff6665ff6965ff686765ff6665),
([w61,w1,w0,w4,w2,w3],dL 0x0,dS 0x10111713150712090614040d0b0a0805022701,dH 0x777673ff7570ff747370ff726dff716dff71706dff6f65ff6e65ff6665ff6d6c65ff6b67ff6b6a67ff69ff6867ff6665),
([w62,w1,w0,w15,w2,w3],dL 0x0,dS 0x101e170a150712090614040d0b0805022701,dH 0x767572ff746fff73726fff716cff706cff706f6cff6e65ff6d65ff6665ff6c6b65ff6a67ff6a67ff69ff6867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p2_C5x0 : levelOK p2_T p2_K p2_P 4 (p2_D4.map Prod.fst) ((p2_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p2_I5 : LevelN p2_R p2_T 5 p2_D5 := levelStep p2_B p2_W p2_Q p2_I4 (chunks 64 p2_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p2_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p2_D6 : List StD := [
([w5,w1,w0,w4,w2,w20,w3],dL 0x9008006,dS 0x1110070f0e040d0c0b0a090805020601,dH 0x746dff736d6bff01ff7169ff6902ff7169ff726f6dff726fff706bff7169ff0302ff650302ff706bff6665ff6f6e65ff6d01ff6c6701ff6b6701ff6a6967ff6867ff6665),
([w21,w5,w1,w0,w4,w2,w3],dL 0xa006,dS 0x13070a0e0d100c0f08120401060b02,dH 0x6e6dff6e6dff73706bff726d69ff6a69ff6a69ff6867ff717067ff6867ff6f6967ff0201ff0201ff0201ff0201ff0201ff6e6dff01ff6c6b02ff6a69ff6867ff666501),
([w8,w7,w5,w1,w0,w2,w3],dL 0xd,dS 0x60d130f15020c100a0407011408,dH 0x6c6bff6968ff6968ff7266ff6766ff716866ff6b01ff6e01ff6901ff6701ff6c6bff706f6eff6968ff6766ff6dff6c6b65ff6aff696865ff676665ff6501ff6501),
([w7,w1,w0,w4,w2,w20,w3],dL 0x12011009010006,dS 0x11100807120e040d0c0b0a0905020601,dH 0x746cff736c6aff01ff7304ff720504ff726aff716e6cff706eff6f6aff706eff6665ff650302ff6f6aff6665ff6e6d65ff6c01ff6bff6a01ff69ff6867ff6665),
([w21,w7,w1,w0,w4,w2,w3],dL 0x2013,dS 0xe0d180a0b1707100c15081204010602,dH 0x6d6cff6d01ff6a01ff6e6c68ff6968ff6901ff6766ff7471ff6701ff736866ff6d6cff727170ff6fff6e68ff6766ff6d6cff6bff6a0201ff6968ff6766ff65),
([w8,w7,w1,w0,w2,w3],dL 0x1401600c015002,dS 0x61b15050c1004071a14010b0802,dH 0x706e6dff6c6b05ff6c6b05ff726804ff696804ff716b680504ff6e6d6765ff706765ff6f6c6b65ff6f696865ff6e6d66ff03ff6c6b6602ff6a696866ff67666501),
([w7,w1,w0,w12,w2,w3],dL 0x1401700b,dS 0x101c0a141b0b08070402060501,dH 0x716f01ff03ff706f6bff6a0301ff6a6903ff6a6903ff670201ff6e6502ff6e6502ff6d69650302ff6c6601ff6c6601ff6c6b6601ff6a696866ff68676665),
([w7,w1,w0,w4,w6,w2,w3],dL 0x1900b,dS 0x100807120e040d0b0a0905020601,dH 0x6a01ff72ff01ff0201ff7102ff7102ff7001ff6e6aff6f6dff6f6dff6601ff6e6aff6665ff6665ff6d6c65ff6b67ff6a6701ff6701ff69ff6867ff6665),
([w10,w7,w1,w0,w4,w2,w3],dL 0x1a,dS 0x1f0a1012060d090c1508040714010b02,dH 0x747372ff7201ff6b01ff6a69ff6a69ff7101ff7067ff6867ff6701ff6f6967ff6665ff6665ff6eff6a6965ff6867ff6dff6cff6b01ff6a69ff6867ff6665),
([w14,w1,w0,w4,w6,w2,w3],dL 0x1901f,dS 0xc1e1015170712090a0e06040d0b08050201,dH 0x76756dff74ff73ff726fff726fff6f02ff716bff706bff706bff706f6bff6c65ff6e6d65ff6c65ff6c65ff6b6a65ff696601ff696601ff6601ff68ff6766ff676665),
([w14,w1,w0,w4,w2,w3,w18],dL 0x25024023022021020,dS 0xc0a101e17150712091406040d0b08050201,dH 0x76ff75ff747371ff6e06ff726eff72716eff6b0504ff706bff6f6bff6f6e6bff650302ff6c65ff6d65ff6c65ff6b6a65ff6601ff6966ff6966ff68ff6766ff676665),
([w16,w14,w1,w0,w4,w2,w3],dL 0x0,dS 0x1f150c12140d0805100a091707040601020b,dH 0x767574ff6c6bff6c6bff6a69ff6a69ff736b69ff6867ff7267ff6867ff716967ff6665ff6665ff70ff6f65ff6f6765ff6eff6dff6c6bff6a69ff6867ff6665),
([w10,w14,w1,w0,w4,w2,w3],dL 0x0,dS 0x1f100a12060d08050c151709040714010b02,dH 0x767574ff6c6bff6c6bff6a69ff6a69ff736b69ff7267ff6867ff6867ff716967ff6665ff6665ff70ff6f65ff6f6765ff6eff6dff6c6bff6a69ff6867ff6665),
([w35,w5,w1,w0,w4,w2,w3],dL 0x600d,dS 0x1315120f060d0c100a08040714010b02,dH 0x6e6dff6e6dff747371ff6a69ff6a69ff727169ff7067ff6867ff6867ff6f6967ff0201ff0201ff0201ff6a6601ff6701ff6e6dff6c01ff6bff6a69ff6867ff666501),
([w5,w1,w0,w36,w4,w2,w3],dL 0x602a,dS 0x10151c110c0a071214040d0b05020601,dH 0x7470ff7470ff737201ff7170ff6f01ff02ff6e6bff6d6bff6d6bff6d6bff6665ff6c65ff6665ff6665ff6b6a65ff0201ff0201ff0201ff696701ff6867ff6665),
([w37,w5,w1,w0,w4,w2,w3],dL 0x602d,dS 0x1110070e0d0c0a150804120601020b,dH 0x6d6cff7372ff6d6cff7169ff6a69ff6a69ff6867ff706cff6867ff6f6967ff0201ff0201ff0201ff696601ff6701ff6e01ff6d6cff6bff6a69ff6867ff666501),
([w5,w1,w0,w4,w2,w38,w3],dL 0x2e021006,dS 0x11070f14040d210b2524090805020601,dH 0x7402ff746eff01ff726e69ff7269ff7269ff73706eff7370ff73706cff7269ff0302ff650302ff7165ff6665ff706f65ff6e01ff6d6701ff6c6b67ff6a6967ff6867ff6665),
([w39,w5,w1,w0,w4,w2,w3],dL 0x0,dS 0x60d100c0a0f0807040114020b,dH 0x6f6eff6c6bff6c6bff6a69ff6a69ff6c6bff7167ff6867ff6867ff706967ff6665ff6665ff6c6bff6a6965ff6867ff6f6eff6dff6c6bff6a69ff6867ff6665),
([w5,w1,w0,w40,w4,w2,w3],dL 0x6031,dS 0x1011150c1c0a120f140d0b0207040601,dH 0x706fff74736dff726fff7101ff706fff02ff6867ff6867ff6e6d67ff6867ff6665ff6c65ff6665ff6c65ff6b6765ff0201ff0201ff0201ff6a6901ff6867ff6665),
([w5,w1,w0,w4,w2,w41,w3],dL 0x0,dS 0x111015070f140a0e040d0b090805020601,dH 0x7574ff75746eff73ff7169ff7169ff7169ff726dff726dff6f6e6dff7169ff6665ff7065ff6f6e65ff6665ff6d6c65ff6b67ff6b67ff6b67ff6a6967ff6867ff6665),
([w5,w1,w0,w4,w42,w2,w3],dL 0xc006,dS 0x10120e0d0c0a0b020f0807040601,dH 0x726e6dff726eff01ff6a69ff6a69ff6902ff6867ff6867ff7167ff6a69ff6665ff706dff6665ff6665ff6f6765ff6e6c01ff6d01ff6c6b01ff6a69ff6867ff6665),
([w11,w5,w0,w4,w6,w2,w3],dL 0x33032,dS 0xc1e10150712040f0b090805020a0e0d0601,dH 0x767568ff74ff73ff6f6cff6f6cff6c02ff7270ff6968ff7170ff6f6cff6e6aff6e6aff6a01ff6d6c6aff6b6aff6665ff696865ff6665ff6665ff67ff6665),
([w11,w5,w0,w4,w2,w3,w18],dL 0x18036021035034,dS 0xc0a101e0f0704160b090805140d0601,dH 0x74ff73ff72716dff6a05ff706aff706aff6e0402ff6f6e02ff6d02ff6a02ff6903ff6c69ff6c69ff6b6a69ff6902ff650201ff6665ff6865ff6665ff67ff6665),
([w16,w11,w5,w0,w4,w2,w3],dL 0x0,dS 0x1f150c140d100a0f080704020b0601,dH 0x737271ff6c6bff6c6bff6a69ff6a69ff6c6bff6867ff6867ff6c6bff6a6967ff6665ff7065ff6665ff6fff6665ff6eff6dff6c6bff6a69ff6867ff6665),
([w10,w11,w5,w0,w4,w2,w3],dL 0x0,dS 0x1f100a060d0c15080f04070b021401,dH 0x737271ff6c6bff6c6bff6a69ff6a69ff6c6bff6867ff6867ff6c6bff6a6967ff7065ff6665ff6665ff6fff6665ff6eff6dff6c6bff6a69ff6867ff6665),
([w8,w5,w1,w0,w13,w2,w3],dL 0x39,dS 0xf2613060c1019040714010b02,dH 0x6d6cff71706cff6fff6a69ff6a69ff6a69ff6e67ff6867ff6e6701ff696701ff6665ff6665ff6665ff6a6965ff6867ff6d6cff6bff01ff6a69ff6867ff6665),
([w5,w1,w0,w43,w4,w2,w3],dL 0x3a006002,dS 0x15291c070f280a0e27040d0b090805020601,dH 0x766fff7269ff7269ff75ff74ff03ff736dff716dff7269ff716dff6665ff706f65ff6665ff6e65ff6d6c65ff6b67ff6b67ff6a6967ff670201ff6867ff6665),
([w44,w5,w1,w0,w4,w2,w3],dL 0x0,dS 0xe0d0c150a080f040701060b02,dH 0x6e6dff6c6bff6c6bff6a69ff6a69ff6c6bff6867ff716dff6867ff706967ff6665ff6665ff6c6bff6a6965ff6867ff6fff6e6dff6c6bff6a69ff6867ff6665),
([w5,w1,w0,w13,w12,w2,w3],dL 0x3c,dS 0xc151910260a0f080714040d0b05020601,dH 0x7472ff75ff74736eff72716fff70ff6f6e01ff6d6bff6d6bff6d6bff6d6bff6665ff6c65ff6c65ff6665ff6b6a65ff6967ff6967ff6967ff6967ff6867ff6665),
([w5,w1,w0,w13,w4,w6,w3],dL 0x19,dS 0x100a0c1e0f1207040d152417080b05020601,dH 0x76ff6a01ff6d6a01ff75747301ff6d01ff72ff706fff716f6dff716fff706fff6665ff6665ff6665ff6665ff6f6e65ff6967ff6d6c67ff6b6a67ff6967ff6867ff6665),
([w10,w5,w1,w0,w13,w4,w3],dL 0x0,dS 0x10290a0f12060d170c1908151c040714010b02,dH 0x7776ff777675ff74ff6a69ff7369ff6a69ff7267ff6867ff7267ff716967ff6665ff706d65ff6665ff6a6965ff6867ff6fff6e6d6cff6bff6a69ff6867ff6665),
([w25,w5,w1,w0,w4,w2,w3],dL 0x0,dS 0x10260a15120f060d090c1c08040714010b02,dH 0x7473ff767571ff747371ff6a69ff6a69ff727169ff7067ff6867ff6867ff6f6967ff6665ff6665ff6e65ff6a6965ff6867ff6dff6cff6bff6a69ff6867ff6665),
([w5,w1,w0,w4,w2,w26,w3],dL 0x3a006002,dS 0x102a0c081507120f0a0e040d0b0905020601,dH 0x76ff726dff726dff75746fff736f03ff726dff716cff706cff706cff706f6cff6665ff6665ff6e6d65ff6665ff6c6b65ff6a67ff670201ff6a67ff6967ff6867ff6665),
([w19,w8,w5,w1,w0,w2,w3],dL 0x3a,dS 0x140d2a100a1a0c131504070601020b0f08,dH 0x726dff6c6bff6c6bff6a69ff7569ff746b69ff6867ff6867ff6c6b67ff6a69ff737265ff71ff6c6bff7065ff686765ff6fff6e6d66ff6c6b66ff6a6966ff686766ff666501),
([w8,w5,w1,w0,w4,w6,w3],dL 0x19,dS 0x10120f060d1524091e0c0a1c08040714010b02,dH 0x77ff7501ff7201ff6a69ff7669ff767569ff7467ff6867ff6867ff736967ff6665ff727165ff7065ff6a6965ff6867ff6f6e6dff6cff6bff6a69ff6867ff6665),
([w8,w10,w5,w1,w0,w4,w3],dL 0x1a,dS 0x7120f06040d09050c1614102b080e010b02150a,dH 0x6d01ff78746dff777601ff7569ff6901ff747369ff6867ff7201ff7167ff6e69ff70ff6601ff6f66ff6e6966ff686766ff6d6c65ff6bff6a65ff6a6965ff686765ff666501),
([w5,w1,w0,w4,w2,w27,w3],dL 0x3c037018042001002006,dS 0xc1c1e0a101907120f14040d0b0905020601,dH 0x7605ff757472ff73ff726e05ff6e0705ff716e05ff706c05ff6c0605ff6f6cff6f6e6cff6665ff650403ff6d65ff6665ff6c6b65ff6a67ff670201ff6a67ff6967ff6867ff6665),
([w45,w5,w1,w0,w4,w2,w3],dL 0x0,dS 0x60d100c0a0f0807040114020b,dH 0x6f6eff6c6bff6c6bff6a69ff6a69ff6c6bff7167ff6867ff6867ff706967ff6665ff6665ff6c6bff6a6965ff6867ff6f6eff6dff6c6bff6a69ff6867ff6665),
([w5,w1,w0,w12,w4,w6,w2],dL 0x19,dS 0x150c0a1e08120f0714040d1021090b05020601,dH 0x77ff7101ff6b01ff76757401ff6b01ff73ff706eff726e6bff72716eff706eff6f65ff6665ff6665ff6f65ff6e6d65ff6967ff6c6b67ff6a67ff6967ff6867ff6665),
([w16,w5,w1,w0,w12,w4,w2],dL 0xb,dS 0x151c0c12140d0a260f102907040601020b,dH 0x7574ff757473ff01ff6a69ff726d69ff6a69ff7167ff6867ff7167ff706967ff666501ff6d01ff6665ff6a6965ff6867ff6fff6e6d6cff6bff6a69ff6867ff6665),
([w5,w1,w0,w4,w2,w46,w3],dL 0x1a,dS 0xc2b1015070f140a0e040d0b090805020601,dH 0x7601ff75746eff73ff7169ff7169ff7169ff726dff726dff6f6e6dff7169ff6665ff7065ff6f6e65ff6665ff6d6c65ff6b67ff6b67ff6b67ff6a6967ff6867ff6665),
([w5,w1,w0,w4,w47,w2,w3],dL 0x3a00b002,dS 0xc10130f07120e040d0b0a170805020601,dH 0x6b02ff7574ff02ff757402ff736b69ff726903ff7102ff6f6bff706eff706eff6602ff6f6bff6665ff6665ff6e6d65ff6c67ff6b6702ff670201ff6a6967ff6867ff6665),
([w19,w5,w1,w0,w4,w6,w2],dL 0x19,dS 0x15120e0d102117081e0a0c290f07040601020b,dH 0x77ff7001ff727001ff6a69ff7669ff7669ff756eff6867ff6867ff746967ff6665ff737265ff717065ff6a6965ff6867ff6f6e6dff6cff6bff6a69ff6867ff6665),
([w1,w0,w4,w6,w2,w22,w3],dL 0xb,dS 0xc1e0b21240712080f02050a0e06040d01,dH 0x736bff757469ff736bff72ff01ff71ff6e6dff6e6dff6e6dff6dff7067ff6f67ff6f67ff6f67ff6e6d67ff6865ff6c6b65ff6a6965ff6865ff6865ff676665),
([w17,w1,w0,w4,w6,w2,w3],dL 0x1f,dS 0xc1e101507120f0a0e040d0b090805020601,dH 0x76756eff74ff73ff7069ff7069ff69ff726dff716dff716dff7069ff6665ff6f6e65ff6665ff6665ff6d6c65ff6b67ff6b67ff01ff6a6967ff6867ff6665),
([w17,w1,w0,w4,w2,w3],dL 0x46006,dS 0x1015110c0e0a120f141b0b0908070402060501,dH 0x77767472ff7774706bff7672706bff75746a69ff73726a69ff71706b69ff676502ff6f6502ff676502ff6e696502ff6d6601ff6d6601ff6c6b6601ff6a696866ff68676665),
([w5,w1,w0,w6,w2,w23,w3],dL 0x3a,dS 0xc1e261907120f0a0e040d09080b05020601,dH 0x706aff76756eff706aff74ff01ff73ff726dff706aff716dff716dff6665ff706a65ff6f6e65ff6665ff6d6c65ff6967ff6b6a67ff6967ff67ff6867ff6665),
([w9,w5,w1,w0,w4,w2,w3],dL 0x2006,dS 0x70e0d050c100a15080412060102,dH 0x6c6bff6e6dff6c6bff726d68ff6968ff6968ff6766ff716bff6766ff706866ff6e6d65ff6c6bff65ff6f65ff6766ff6e6dff6c6bff6aff6968ff6766ff650201),
([w9,w5,w1,w0,w6,w2,w3],dL 0x19,dS 0xc1e101507120a0e040d0b050206010f08,dH 0x75746eff73ff72ff716dff706dff706dff6867ff6f6e67ff6867ff6d6c67ff6b69ff6b69ff69ff6a69ff6867ff6665ff6665ff01ff6665ff6665ff6665),
([w9,w5,w1,w0,w2,w3],dL 0x3a,dS 0x110e141b0b07050c100a15041206010f0208,dH 0x6f6e6d6cff76716e6aff756c6b6aff696801ff746801ff736a6801ff726f6e66ff726d6c66ff71706a66ff70696866ff6f6e6765ff6d6c6765ff6b6a6765ff69686765ff676665),
([w10,w5,w1,w0,w4,w6,w2],dL 0x4a,dS 0x1f261210211e080f040714010b02,dH 0x72ff6c6bff716e6bff6a69ff7069ff6c6bff6867ff6867ff6867ff696701ff6665ff6f6e65ff6c6bff6a6965ff6867ff6dff01ff6c6bff6a69ff6867ff6665),
([w5,w1,w0,w4,w6,w2,w18],dL 0x0,dS 0xa1526120f14040d0c110b1021090805020601,dH 0x77ffff76ff6e69ff7369ff756b69ff6f6eff7471ff74716bff7369ff6f6eff7265ff6665ff6665ff717065ff6f6e67ff6d67ff6c6b67ff6a6967ff6867ff6665),
([w28,w1,w0,w4,w2,w3],dL 0x3b04c006,dS 0x1c11101615120f141b0b0908070402060501,dH 0x757403ff7574706bff7672706bff75746a69ff73726a69ff71706b69ff676502ff6f6502ff676502ff6e696502ff6d6601ff6d6601ff6c6b6601ff6a696866ff68676665),
([w5,w1,w0,w15,w4,w2,w3],dL 0x200b,dS 0x1e290c101c15071214040d0b05020601,dH 0x747101ff737101ff706fff727101ff706fff01ff6e01ff6d6bff6d6bff6d6bff6601ff6c65ff6665ff6665ff6b6a65ff6967ff696701ff6701ff670201ff6867ff6665),
([w5,w1,w0,w15,w2,w3],dL 0x3c00b,dS 0x1e291c2c101615120f141b0b0908070402060501,dH 0x787401ff777401ff7672706bff757401ff73726a69ff71706b69ff670201ff6f6502ff676502ff6e696502ff6d6601ff6d6601ff6c6b6601ff6a696866ff68676665),
([w5,w1,w0,w48,w4,w2,w3],dL 0xb,dS 0xc101c150a120f0714040d090b05020601,dH 0x7574ff6f01ff7372ff757401ff737271ff01ff6e01ff6e6cff706f6cff6e6cff6601ff6d65ff6665ff6d65ff6c6b65ff6967ff696701ff6a6701ff6967ff6867ff6665),
([w16,w10,w5,w1,w0,w4,w2],dL 0x0,dS 0xd15140a0f0807040601020b,dH 0x6c6bff6a69ff6c6bff6e67ff6867ff706967ff6665ff6c6bff6a6965ff6867ff6fff6c6bff6a69ff6e67ff6665ff6dff6c6bff6a69ff6867ff6665ff),
([w5,w1,w0,w49,w4,w2,w3],dL 0x0,dS 0x29100c150f12070a0e040d17080b05020601,dH 0x736eff7675ff736e6aff767574ff736eff72ff706dff706dff716dff706dff6665ff6f6e65ff6665ff6665ff6d6c65ff6967ff6967ff6b6a67ff6967ff6867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p2_C6x0 : levelOK p2_T p2_K p2_P 5 (p2_D5.map Prod.fst) ((p2_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p2_I6 : LevelN p2_R p2_T 6 p2_D6 := levelStep p2_B p2_W p2_Q p2_I5 (chunks 64 p2_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p2_C6x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p2_D7 : List StD := [
([w7,w5,w1,w0,w4,w2,w3],dL 0xc00b005007006,dS 0x100815041214010c0a070602,dH 0x706904ff700504ff6f6e6805ff670403ff6d6703ff6c6703ff660402ff6b6602ff6a6602ff670302ff0301ff0301ff0301ff670301ff0301ff690401ff6801ff03ff670301ff660201ff6501),
([w7,w1,w0,w4,w2,w3],dL 0x1400b00200f00e007006,dS 0x101508041214010c0a0b07020605,dH 0x726b6a06ff720706ff717007ff6e6807ff6f6807ff6e6807ff6c6602ff6d6602ff6c0702ff68660702ff6b69650601ff6a696501ff05ff686765040301ff66650201),
([w14,w1,w0,w4,w2,w3],dL 0x501e01d01c01b00c002,dS 0x15100a0c1707042009010b080502,dH 0x7271706fff6e6a02ff6e6a02ff6d6c07ff6d6c0706ff6b6a02ff0504ff0504ff050402ff69050403ff686501ff686501ff670201ff666501ff666501),
([w50,w5,w1,w0,w4,w2,w3],dL 0xb027005026006,dS 0xc081504121401210f070602,dH 0x706905ff69680504ff6f6e6804ff670503ff6d6703ff6c6703ff660502ff6b6602ff6a6602ff670302ff0301ff0301ff0301ff670301ff0301ff690501ff03ff680401ff670301ff660201ff6501),
([w51,w5,w1,w0,w4,w2,w3],dL 0xb029005028006,dS 0x100f15071206010c2322140b,dH 0x706905ff706905ff6f6e6804ff6d0503ff6c6703ff6c6703ff6b0502ff6a6602ff6a6602ff670302ff0301ff0301ff0301ff670301ff0301ff690501ff03ff680401ff670301ff660201ff6501),
([w52,w5,w1,w0,w4,w2,w3],dL 0x2c00502b006,dS 0xa11100f07120601252322140b,dH 0x71706f69ff6f6e6804ff6e696804ff6d6703ff6c6703ff6c6703ff6b6602ff6a6602ff6a6602ff670302ff0301ff0301ff0301ff670301ff0301ff03ff6901ff680401ff670301ff660201ff6501),
([w53,w5,w1,w0,w4,w2,w3],dL 0x3000502f006,dS 0x11100815041214010a0f070602,dH 0x71706e69ff706f6804ff6f6e6968ff6c6703ff6d6703ff6c6703ff6a6602ff6b6602ff6a6602ff670302ff0301ff0301ff0301ff670301ff0301ff03ff6901ff680401ff670301ff660201ff6501),
([w11,w5,w0,w4,w2,w3],dL 0x1401d004003001,dS 0x15100a0c0f020b080407140106,dH 0x71706f6eff6d6a05ff6d6a05ff696803ff696803ff6a0503ff6c6b04ff6c6b04ff6a0504ff696803ff666501ff676501ff666501ff0201ff666501),
([w5,w1,w0,w13,w4,w2,w3],dL 0x3b01403800c02a006,dS 0xc290f12141b101517080b070402060501,dH 0x756f6eff6f6c03ff6e03ff746f06ff03ff7303ff6a6905ff6a6905ff720503ff6a6905ff676504ff716504ff650403ff676504ff7069650504ff6f6b6602ff6e6b6602ff6d6c0302ff6b660201ff6a696866ff68676665),
([w8,w5,w1,w0,w4,w2,w3],dL 0x1403b00c04003f03e03d00d006,dS 0x120f0615090c1008040714010b02,dH 0x6f6d6cff716c07ff6f07ff6a6909ff6a6909ff72710907ff706704ff686704ff670704ff69670904ff6d6c6665ff6f666502ff6e0702ff6a696506ff686704ff6d6c08ff07ff6b07ff6a690605ff68670403ff66650201),
([w5,w1,w0,w12,w4,w2,w3],dL 0x1404100c03100b,dS 0x151c0a120f141b10090b070402060501,dH 0x73726dff6d0301ff747003ff03ff7372ff01ff6a6905ff6a6905ff71700503ff6a6905ff676504ff6f6504ff650403ff6f6504ff6e69650504ff6d6b6602ff6b660201ff6c030201ff6b660201ff6a696866ff68676665),
([w19,w5,w1,w0,w4,w2,w3],dL 0x1400c04504404300b02d03b,dS 0x10150804121401170a0f0706020b,dH 0x726a01ff720701ff717007ff680801ff6f6808ff6e0807ff670401ff6d6704ff6c0704ff68670804ff660301ff666503ff6b0703ff68060503ff670403ff07ff6a01ff690701ff68060501ff670401ff6665030201),
([w5,w1,w0,w4,w6,w2,w3],dL 0x4b00c01904904804700201f00b,dS 0xa1e12141b110b0f08070402060501,dH 0x73726e01ff09ff01ff6e6c6bff6c6b07ff6b0807ff6e6a6905ff6a690605ff71690605ff716c6b69ff676504ff706504ff676504ff676504ff6f696504ff6e6d6602ff6d660201ff66030201ff6c6b66ff6a696866ff68676665),
([w5,w1,w0,w4,w2,w3,w18],dL 0x4b00c02503703600404e00104d00200b,dS 0xc1e291c2c101615120f141b0b0908070402060501,dH 0x7901ff0b01ff787401ff0a0901ff777401ff7672706bff0807060501ff757401ff73726a69ff71706b69ff040301ff670301ff6f6503ff676503ff6e696503ff660201ff6d6601ff6d6601ff6c6b6601ff6a696866ff68676665),
([w16,w5,w1,w0,w4,w2,w3],dL 0x4705305205105000b04f03b,dS 0x1f0c081504121401100f0706020b,dH 0x727101ff690701ff706f6907ff68060501ff6e680605ff6d696805ff670401ff6c6704ff6b6704ff686704ff660301ff666503ff696503ff68060503ff670403ff6a01ff0801ff690701ff68060501ff670401ff6665030201),
([w10,w5,w1,w0,w4,w2,w3],dL 0x4701a05705604b05505400b,dS 0x1f0a120610080f040714010b02,dH 0x71706d01ff6d6c6b07ff6c6b07ff6d6a6906ff6a690605ff6f6c6b07ff6e6704ff686704ff686704ff696704ff6d666502ff66650201ff6c6b07ff6a696506ff686704ff08ff01ff6c6b07ff6a690605ff68670403ff66650201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p2_C7x0 : levelOK p2_T p2_K p2_P 6 (p2_D6.map Prod.fst) ((p2_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p2_I7 : LevelN p2_R p2_T 7 p2_D7 := levelStep p2_B p2_W p2_Q p2_I6 (chunks 64 p2_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p2_C7x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p2_D8 : List StD := [
([w5,w1,w0,w4,w2,w3],dL 0x3700c005004003002001,dS 0xa0c0f07120614100b1509080504030201,dH 0x75746e6cff736e6a06ff736c6a06ff72680704ff71680704ff716a68070604ff706503ff6f6503ff6a650603ff686503ff6e6d6602ff6d6c6602ff6b6a660602ff696866050402ff676665030201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p2_C8x0 : levelOK p2_T p2_K p2_P 7 (p2_D7.map Prod.fst) ((p2_D8.drop (0*64)).take 64) = true := by decide +kernel
theorem p2_I8 : LevelN p2_R p2_T 8 p2_D8 := levelStep p2_B p2_W p2_Q p2_I7 (chunks 64 p2_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p2_C8x0
  ))
theorem p2_L : LowN p2_R p2_T 9 := lowSearch p2_B p2_I8 (by decide +kernel)
def ptopT : Nat := 0xfff0fff0ffe00000ccc0000000000000
def ptopR : List Nat := [0, 1, 2, 3, 4, 5, 6]
def ptopE : List (Nat × Nat × Nat) := [(0,84,85),(1,52,54),(2,50,54),(3,50,58),(4,38,54),(5,22,54),(6,21,85)]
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
([w5,w1,w0,w4,w2,w3,w63],dL 0x1,dS 0x0,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01)]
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

end PEqualNP.Outside.V_meta_107332__k10_aux

theorem PEqualNP.Outside.V_meta_107332__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204481279599317723507710329345802240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204481279599317723507710329345802240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_107332__k10_aux.upper, PEqualNP.Outside.V_meta_107332__k10_aux.lower⟩

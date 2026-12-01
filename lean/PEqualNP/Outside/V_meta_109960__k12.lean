import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109960__k12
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
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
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
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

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
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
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
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [←Nat.eq_of_beq_eq_true h]
    exact hP x hx
  · have e := hP x hx
    rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv hu e
    rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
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
        rw [cond_true] at hv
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
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2) && keepB u c.1 c.2.2.2 ka a && keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a && av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)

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

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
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
  omega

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
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx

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
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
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
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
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
  · rw [hc,cond_false] at h3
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
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3

abbrev StD := List Nat × List (List Nat)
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
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
def frc {α : Type} (z : Nat) (k : Nat → α) : α := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) z
theorem frc_eq {α : Type} (z : Nat) (k : Nat → α) : frc z k = k z := by cases z <;> rfl
def fL {α : Type} : List Nat → (List Nat → α) → α
  | [],k => k []
  | x::l,k => frc x fun x => fL l fun l => k (x::l)
theorem fL_eq {α : Type} (l : List Nat) (k : List Nat → α) : fL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fL,frc_eq,ih]
def lane : List Nat → Nat
  | [] => 0
  | s::l => Nat.add (2^s) (Nat.mul (2^256) (lane l))
abbrev PK := List (Nat × Nat) × Nat
def kOf (p : PK) : Nat × Nat × Nat := (lane (p.1.map Prod.fst),lane (p.1.map Prod.snd),p.2)
def pk (u : Bool) (K : Nat × Nat × Nat) (v : Nat) : Nat :=
  bif u then Nat.land K.2.2 (Nat.xor (Nat.mul v K.1) (Nat.mul v K.2.1))
  else Nat.land K.2.2 (Nat.xor (Nat.mul v K.1) (Nat.land (Nat.mul v K.1) (Nat.mul v K.2.1)))
def pkr (u : Bool) (K : Nat × Nat × Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.lor (pk u K v) (pkr u K l)
def pkKill (u : Bool) (K : Nat × Nat × Nat) (r a b z : Nat) (ka kb : Bool) : Bool :=
  !(Nat.beq (Nat.land r (Nat.lor (pk u K z) (Nat.lor (bif ka then pk u K a else 0) (bif kb then pk u K b else 0)))) r)
def pkOK (T : Nat) (p : PK) : Bool :=
  p.1.all (fun q => Nat.ble q.1 128 && Nat.ble q.2 128) &&
  Nat.beq (Nat.land p.2 (Nat.land (Nat.mul full (kOf p).2.1) (Nat.xor (Nat.mul T (kOf p).1) (Nat.land (Nat.mul T (kOf p).1) (Nat.mul T (kOf p).2.1))))) p.2
theorem mul_pow_bit (v s x : Nat) : (Nat.mul v (2^s)).testBit x = (decide (s ≤ x) && v.testBit (x-s)) := by
  change (v * 2^s).testBit x = _
  rw [← Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
theorem lane_bit (l : List Nat) (hl : ∀ s ∈ l, s ≤ 128) (v : Nat) (hv : v < 2^128) (i x : Nat) (hx : x < 256) :
    (Nat.mul v (lane l)).testBit (256*i+x) = (match l[i]? with | some s => (Nat.mul v (2^s)).testBit x | none => false) := by
  induction l generalizing i with
  | nil =>
    change (v * 0).testBit _ = _
    simp
  | cons s l ih =>
    have e : Nat.mul v (lane (s::l)) = 2^256 * (Nat.mul v (lane l)) + Nat.mul v (2^s) := by
      change v * (2^s + 2^256 * lane l) = 2^256 * (v * lane l) + v * 2^s
      ring
    have lt : Nat.mul v (2^s) < 2^256 := by
      change v * 2^s < 2^256
      have h1 : 2^s ≤ 2^128 := Nat.pow_le_pow_right (by omega) (hl s (by simp))
      calc v * 2^s ≤ v * 2^128 := Nat.mul_le_mul_left _ h1
        _ < 2^128 * 2^128 := Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos 128)
        _ = 2^256 := by rw [← pow_add]
    rw [e,Nat.testBit_two_pow_mul_add _ lt]
    cases i with
    | zero =>
      rw [if_pos (by omega)]
      simp
    | succ i =>
      rw [if_neg (by omega),show 256 * (i+1) + x - 256 = 256 * i + x by omega,
        ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)),List.getElem?_cons_succ]
theorem full_bit (x : Nat) : full.testBit x = decide (x < 128) := by
  rw [show full = 2^128 - 1 from rfl,Nat.testBit_two_pow_sub_one]
theorem pk_pair {T : Nat} {p : PK} (ltT : T < 2^128) (hT : pkOK T p = true) (j : Nat) (hj : p.2.testBit j = true) :
    ∃ q : Nat × Nat, sepOK T q = true ∧ ∀ (u : Bool) (v : Nat), v < 2^128 → (pk u (kOf p) v).testBit j = !(same u q v) := by
  simp only [pkOK,Bool.and_eq_true] at hT
  obtain ⟨hall,hm⟩ := hT
  have hm := Nat.eq_of_beq_eq_true hm
  have hle : ∀ q ∈ p.1, q.1 ≤ 128 ∧ q.2 ≤ 128 := by
    intro q hq
    have := List.all_eq_true.mp hall q hq
    simp only [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1,Nat.le_of_ble_eq_true this.2⟩
  have h1 : ∀ s ∈ p.1.map Prod.fst, s ≤ 128 := by
    intro s hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    exact (hle q hq).1
  have h2 : ∀ s ∈ p.1.map Prod.snd, s ≤ 128 := by
    intro s hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    exact (hle q hq).2
  have hb := hj
  rw [← hm,tb_land,tb_land,tb_xor,tb_land,Bool.and_eq_true,Bool.and_eq_true] at hb
  obtain ⟨_,hf,ht⟩ := hb
  have ej : j = 256 * (j/256) + j%256 := by omega
  have hx : j % 256 < 256 := Nat.mod_lt _ (by omega)
  generalize j / 256 = i at ej
  generalize j % 256 = x at ej hx
  subst ej
  have fl : full < 2^128 := by rw [show full = 2^128 - 1 from rfl]; omega
  change (Nat.mul full (lane (p.1.map Prod.snd))).testBit (256*i+x) = true at hf
  change ((Nat.mul T (lane (p.1.map Prod.fst))).testBit (256*i+x) ^^ ((Nat.mul T (lane (p.1.map Prod.fst))).testBit (256*i+x) &&
    (Nat.mul T (lane (p.1.map Prod.snd))).testBit (256*i+x))) = true at ht
  rw [lane_bit _ h2 _ fl _ _ hx,List.getElem?_map] at hf
  rw [lane_bit _ h1 _ ltT _ _ hx,lane_bit _ h2 _ ltT _ _ hx,List.getElem?_map,List.getElem?_map] at ht
  cases hq : p.1[i]? with
  | none =>
    rw [hq] at hf
    exact Bool.noConfusion hf
  | some q =>
    rw [hq] at hf ht
    simp only [Option.map_some,mul_pow_bit,full_bit,Bool.and_eq_true,decide_eq_true_eq] at hf
    obtain ⟨g1,g2⟩ := hf
    simp only [Option.map_some,mul_pow_bit,g1,decide_true,Bool.true_and] at ht
    have g3 : q.1 ≤ x := by
      by_contra hn
      simp [hn] at ht
    simp only [g3,decide_true,Bool.true_and] at ht
    have t1 : T.testBit (x-q.1) = true := by
      cases h : T.testBit (x-q.1)
      · rw [h] at ht; simp at ht
      · rfl
    have t2 : T.testBit (x-q.2) = false := by
      cases h : T.testBit (x-q.2)
      · rfl
      · rw [t1,h] at ht; simp at ht
    have x1 : x - q.1 < 128 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ltT (Nat.pow_le_pow_right (n:=2) (by omega) (Nat.le_of_not_lt hge)))
      rw [this] at t1
      exact Bool.noConfusion t1
    refine ⟨(x-q.1,x-q.2),?_,?_⟩
    · simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true']
      exact ⟨⟨⟨x1,g2⟩,t1⟩,t2⟩
    · intro u v hv
      have eR : (Nat.mul v (lane (p.1.map Prod.fst))).testBit (256*i+x) = v.testBit (x-q.1) := by
        rw [lane_bit _ h1 _ hv _ _ hx,List.getElem?_map,hq]
        simp only [Option.map_some,mul_pow_bit,g3,decide_true,Bool.true_and]
      have eS : (Nat.mul v (lane (p.1.map Prod.snd))).testBit (256*i+x) = v.testBit (x-q.2) := by
        rw [lane_bit _ h2 _ hv _ _ hx,List.getElem?_map,hq]
        simp only [Option.map_some,mul_pow_bit,g1,decide_true,Bool.true_and]
      cases u
      · change (Nat.land p.2 (Nat.xor (Nat.mul v (lane (p.1.map Prod.fst))) (Nat.land (Nat.mul v (lane (p.1.map Prod.fst))) (Nat.mul v (lane (p.1.map Prod.snd)))))).testBit _ = _
        rw [tb_land,tb_xor,tb_land,eR,eS,hj]
        simp only [same,cond_false]
        cases v.testBit (x-q.1) <;> cases v.testBit (x-q.2) <;> rfl
      · change (Nat.land p.2 (Nat.xor (Nat.mul v (lane (p.1.map Prod.fst))) (Nat.mul v (lane (p.1.map Prod.snd))))).testBit _ = _
        rw [tb_land,tb_xor,eR,eS,hj]
        simp only [same,cond_true]
        cases v.testBit (x-q.1) <;> cases v.testBit (x-q.2) <;> rfl
theorem pkr_bit (u : Bool) (K : Nat × Nat × Nat) (l : List Nat) (j : Nat) (h : (pkr u K l).testBit j = false) :
    ∀ v ∈ l, (pk u K v).testBit j = false := by
  induction l with
  | nil => intro v hv; cases hv
  | cons w l ih =>
    change (Nat.lor (pk u K w) (pkr u K l)).testBit j = false at h
    rw [tb_lor,Bool.or_eq_false_iff] at h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.1
    · exact ih h.2 v hv
theorem pk_sound {u T k rest a b o ka kb} {p : PK} (ltT : T < 2^128) (hT : pkOK T p = true)
    (hr : ∀ v ∈ rest, v < 2^128) (ha : a < 2^128) (hb : b < 2^128) (hz : nb o a b < 2^128)
    (h : pkKill u (kOf p) (Nat.xor p.2 (Nat.land p.2 (pkr u (kOf p) rest))) a b (nb o a b) ka kb = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  generalize hR : Nat.xor p.2 (Nat.land p.2 (pkr u (kOf p) rest)) = r at h
  simp only [pkKill,Bool.not_eq_true'] at h
  have ex : ∃ j, r.testBit j = true ∧ (Nat.lor (pk u (kOf p) (nb o a b))
      (Nat.lor (bif ka then pk u (kOf p) a else 0) (bif kb then pk u (kOf p) b else 0))).testBit j = false := by
    by_contra hne
    push Not at hne
    have eq : Nat.land r (Nat.lor (pk u (kOf p) (nb o a b))
      (Nat.lor (bif ka then pk u (kOf p) a else 0) (bif kb then pk u (kOf p) b else 0))) = r := by
      apply Nat.eq_of_testBit_eq
      intro x
      rw [tb_land]
      cases hx : r.testBit x
      · rfl
      · have := hne x hx
        rw [Bool.ne_false_iff] at this
        rw [this]
        rfl
    rw [eq,Nat.beq_refl] at h
    exact Bool.noConfusion h
  obtain ⟨j,hj,hc⟩ := ex
  rw [← hR,tb_xor,tb_land] at hj
  have m1 : p.2.testBit j = true := by
    cases h1 : p.2.testBit j
    · rw [h1] at hj; simp at hj
    · rfl
  have m2 : (pkr u (kOf p) rest).testBit j = false := by
    cases h2 : (pkr u (kOf p) rest).testBit j
    · rfl
    · rw [m1,h2] at hj; simp at hj
  obtain ⟨q,hq,hp⟩ := pk_pair ltT hT j m1
  have sm : ∀ v, v < 2^128 → (pk u (kOf p) v).testBit j = false → same u q v = true := by
    intro v hv hf
    rw [hp u v hv] at hf
    simpa using hf
  rw [tb_lor,tb_lor,Bool.or_eq_false_iff,Bool.or_eq_false_iff] at hc
  obtain ⟨c2,c3,c4⟩ := hc
  apply sep_sound hq
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  refine ⟨⟨⟨sm _ hz c2,?_⟩,?_⟩,List.all_eq_true.mpr fun v hv => sm v (hr v hv) (pkr_bit u _ rest j m2 v hv)⟩
  · cases ka
    · exact Or.inl rfl
    · exact Or.inr (sm _ ha c3)
  · cases kb
    · exact Or.inl rfl
    · exact Or.inr (sm _ hb c4)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × PK
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : PK := t.2.2.2
def keyOf (l : List Nat) : Nat := List.rec 0 (fun x _ ih => Nat.add x (Nat.mul ih 1000003)) l
def srch (key : Nat) (kd : List Nat) : List (Nat × List (List Nat)) → Bool
  | [] => false
  | q::l => bif Nat.ble key q.1 then q.2.any (beqL kd) else srch key kd l
theorem srch_ok {key : Nat} {kd : List Nat} {l : List (Nat × List (List Nat))} (h : srch key kd l = true) :
    ∃ q ∈ l, kd ∈ q.2 := by
  induction l with
  | nil => exact Bool.noConfusion h
  | cons q l ih =>
    unfold srch at h
    cases hb : Nat.ble key q.1
    · rw [hb,cond_false] at h
      obtain ⟨r,hr,hk⟩ := ih h
      exact ⟨r,List.mem_cons_of_mem _ hr,hk⟩
    · rw [hb,cond_true] at h
      obtain ⟨s,hs,e⟩ := List.any_eq_true.mp h
      refine ⟨q,by simp,?_⟩
      rw [beqL_ok e]
      exact hs
def mkNK : Nat → List (List Nat) → List (Nat × List (List Nat))
  | 0,_ => []
  | _+1,[] => []
  | f+1,x::l => (keyOf (((x::l).take 24).getLastD []),(x::l).take 24) :: mkNK f ((x::l).drop 24)
theorem mkNK_mem {f : Nat} {l : List (List Nat)} {q : Nat × List (List Nat)} {s : List Nat} (hq : q ∈ mkNK f l) (hs : s ∈ q.2) : s ∈ l := by
  induction f generalizing l with
  | zero => cases hq
  | succ f ih =>
    cases l with
    | nil => cases hq
    | cons x l =>
      unfold mkNK at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_of_mem_take hs
      · exact List.mem_of_mem_drop (ih hq)
def hintOK (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 379 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 382 then (match t.seps[i-379]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 433 then (match t.kws[i-382]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else srch (keyOf (kidN rest a b z ka kb)) (kidN rest a b z ka kb) next
def cut2 (u : Bool) (k a b z : Nat) (ka kb : Bool) (q : CutV × Nat) : Bool :=
  keepB u q.1.1 q.1.2.2.2 ka a && keepB u q.1.1 q.1.2.2.2 kb b &&
  (bif av u q.1.1 q.1.2.2.2 z then
    Nat.blt (Nat.add k q.1.2.2.1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cn q.1.1 z)) (Nat.add (keepC q.1.1 ka a) (keepC q.1.1 kb b))))
  else av u q.1.1 q.1.2.2.2 a && av u q.1.1 q.1.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k q.1.2.2.1) 1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cn q.1.1 z)) (Nat.add (keepC q.1.1 ka a) (keepC q.1.1 kb b)))))
def sep2 (u : Bool) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b)
def fH (u : Bool) (t : Tabs) (rest : List Nat) : List Nat → (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool
  | [],c => c [] [] []
  | i::l,c => bif Nat.blt i 379 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 382 then (match t.seps[i-379]? with
      | some q => bif rest.all (same u q) then fH u t rest l fun x y z => c x (q::y) z else fH u t rest l c
      | none => fH u t rest l c)
    else fH u t rest l fun x y z => c x y (i::z)
theorem fH_ok {u : Bool} {t : Tabs} {rest : List Nat} {l : List Nat} {c} (h : fH u t rest l c = true) :
    ∃ x y z, c x y z = true ∧ (∀ q ∈ x, q.1 ∈ t.cuts ∧ rest.all (av u q.1.1 q.1.2.2.2) = true ∧ q.2 = sumc q.1.1 rest) ∧
      (∀ q ∈ y, q ∈ t.seps ∧ rest.all (same u q) = true) := by
  induction l generalizing c with
  | nil => exact ⟨[],[],[],h,by simp,by simp⟩
  | cons i l ih =>
    unfold fH at h
    cases h1 : Nat.blt i 379
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 382
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-379]? with
        | none => rw [hg] at h; exact ih h
        | some q =>
          rw [hg] at h
          cases hr : rest.all (same u q)
          · simp only [hr,cond_false] at h; exact ih h
          · simp only [hr,cond_true] at h
            obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
            refine ⟨x,q::y,z,g1,g2,?_⟩
            intro r hr'
            rcases List.mem_cons.mp hr' with rfl | hr'
            · exact ⟨List.mem_of_getElem? hg,hr⟩
            · exact g3 r hr'
    · rw [h1,cond_true] at h
      cases hg : t.cuts[i]? with
      | none => rw [hg] at h; exact ih h
      | some q =>
        rw [hg] at h
        cases hr : rest.all (av u q.1 q.2.2.2)
        · simp only [hr,cond_false] at h; exact ih h
        · simp only [hr,cond_true,frc_eq] at h
          obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
          refine ⟨(q,sumc q.1 rest)::x,y,z,g1,?_,g3⟩
          intro r hr'
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact ⟨List.mem_of_getElem? hg,hr,rfl⟩
          · exact g2 r hr'
def kidOK (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (K : Nat × Nat × Nat) (r : Nat)
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  pkKill u K r a b z kk.1 kk.2 || y.any (sep2 u a b z kk.1 kk.2) || x.any (cut2 u k a b z kk.1 kk.2) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest =>
  frc (Nat.xor (kOf t.perms).2.2 (Nat.land (kOf t.perms).2.2 (pkr u (kOf t.perms) rest))) fun r => fH u t rest hints fun x y h =>
  (opsOf u).all fun o => frc (nb o a b) fun z =>
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t rest (kOf t.perms) r x y h a b z)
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
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (Nat × List (List Nat))) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK u k next t st.1) (pairs st.1) st.2
def levelOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (Nat × List (List Nat))) (D : List StD) : Bool :=
  D.all (stOK u T t k next)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ pkOK T t.perms = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : pkOK T t.perms = true := h.2.2.2
def LevelN (u : Bool) (T k : Nat) (D : List StD) : Prop :=
  ∀ st ∈ D, Impossible u (W T) k (st.1.map W).toFinset
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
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

theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ q ∈ next, ∀ s ∈ q.2, Impossible u (W T) k (s.map W).toFinset)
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
  obtain ⟨x0,hx0⟩ := allZip_ok hz p hp
  simp only [pairOK,frc_eq,fL_eq] at hx0
  obtain ⟨cx,cy,x,hx,hcx,hcy⟩ := fH_ok hx0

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
    rcases hk with (((hk | hk) | hk) | hk) | hk
    rotate_left
    · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
      have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
      have l3 : nb o p.1 p.2.1 < 2^128 := by
        have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
        unfold nb
        cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
          first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
      exact pk_sound b.lt ht.p (fun v hv => lt v ((pm v).mpr (Or.inr (Or.inr hv)))) l1 l2 l3 hk
    · obtain ⟨q,hq,ha⟩ := List.any_eq_true.mp hk
      obtain ⟨g1,g2⟩ := hcy q hq
      refine sep_sound (List.all_eq_true.mp ht.s q g1) ?_
      simp only [sepEval,Bool.and_eq_true]
      simp only [sep2,Bool.and_eq_true] at ha
      exact ⟨ha,g2⟩
    · obtain ⟨q,hq,ha⟩ := List.any_eq_true.mp hk
      obtain ⟨g1,g2,g3⟩ := hcx q hq
      refine cut_sound (ht.c q.1 g1) (opk ho4) nk ?_
      unfold cut2 at ha
      unfold cutEval
      rw [g2,Bool.true_and,←g3]
      exact ha
    rotate_left
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [cond_true,cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 379
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 382
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 433
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-382]? with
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
                    · rw [cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (List.all_eq_true.mp ht.k q (List.mem_of_getElem? hg)) hkw
        · rw [h2,cond_true] at hi
          cases hg : t.seps[i-379]? with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (List.all_eq_true.mp ht.s q (List.mem_of_getElem? hg)) hi
      · rw [h1,cond_true] at hi
        cases hg : t.cuts[i]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact cut_sound (ht.c q (List.mem_of_getElem? hg)) (opk ho4) nk hi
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

def bo (a b : Bool) : Bool := Bool.rec b true a
def bn (a b : Bool) : Bool := Bool.rec false b a
def bi {α : Type} (c : Bool) (a b : α) : α := Bool.rec b a c
theorem bo_eq (a b : Bool) : bo a b = (a || b) := by cases a <;> rfl
theorem bn_eq (a b : Bool) : bn a b = (a && b) := by cases a <;> rfl
theorem bi_eq {α : Type} (c : Bool) (a b : α) : bi c a b = bif c then a else b := by cases c <;> rfl
def anyF {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec false (fun x _ ih => Bool.rec ih true (p x)) l
def allF {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec true (fun x _ ih => Bool.rec false ih (p x)) l
theorem anyF_eq {α : Type} (p : α → Bool) (l : List α) : anyF p l = l.any p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (Bool.rec (anyF p l) true (p x) : Bool) = _
    rw [ih,List.any_cons]
    cases p x <;> rfl
theorem allF_eq {α : Type} (p : α → Bool) (l : List α) : allF p l = l.all p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (Bool.rec false (allF p l) (p x) : Bool) = _
    rw [ih,List.all_cons]
    cases p x <;> rfl
def tb (v p : Nat) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight v p)) 1
theorem tb_eq (v p : Nat) : tb v p = v.testBit p := by
  change Nat.beq (1 &&& (v >>> p)) 1 = (1 &&& (v >>> p) != 0)
  rw [Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (v >>> p) with h | h <;> rw [h] <;> rfl
def sameF (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bi u (Bool.rec (Bool.rec true false (tb v p.2)) (tb v p.2) (tb v p.1)) (Bool.rec true (tb v p.2) (tb v p.1))
theorem sameF_eq : sameF = same := by
  funext u p v
  simp only [sameF,same,tb_eq,bi_eq]
  cases u <;> cases v.testBit p.1 <;> cases v.testBit p.2 <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  frc (Nat.land v d) fun m => bo (Nat.beq m 0) (bo (Nat.beq m d)
    (anyF (fun x => bo (Nat.beq x m) (bn u (Nat.beq x (Nat.xor d m)))) P))
theorem avF_eq : avF = av := by
  funext u d P v
  simp only [avF,av,frc_eq,bo_eq,bn_eq,anyF_eq,Bool.or_assoc]
def cnF (d v : Nat) : Nat := frc (Nat.land v d) fun m => bi (bo (Nat.beq m 0) (Nat.beq m d)) 1 0
theorem cnF_eq : cnF = cn := by
  funext d v
  simp only [cnF,cn,frc_eq,bo_eq,bi_eq]
def sumcF (d : Nat) (l : List Nat) : Nat := List.rec 0 (fun v _ ih => Nat.add (cnF d v) ih) l
theorem sumcF_eq : sumcF = sumc := by
  funext d l
  induction l with
  | nil => rfl
  | cons v l ih =>
    change Nat.add (cnF d v) (sumcF d l) = Nat.add (cn d v) (sumc d l)
    rw [ih,cnF_eq]
def pkF (u : Bool) (K : Nat × Nat × Nat) (v : Nat) : Nat :=
  bi u (Nat.land K.2.2 (Nat.xor (Nat.mul v K.1) (Nat.mul v K.2.1)))
    (frc (Nat.mul v K.1) fun m => Nat.land K.2.2 (Nat.xor m (Nat.land m (Nat.mul v K.2.1))))
theorem pkF_eq : pkF = pk := by
  funext u K v
  simp only [pkF,pk,bi_eq,frc_eq]
def pkrF (u : Bool) (K : Nat × Nat × Nat) (l : List Nat) : Nat := List.rec 0 (fun v _ ih => Nat.lor (pkF u K v) ih) l
theorem pkrF_eq : pkrF = pkr := by
  funext u K l
  induction l with
  | nil => rfl
  | cons v l ih =>
    change Nat.lor (pkF u K v) (pkrF u K l) = Nat.lor (pk u K v) (pkr u K l)
    rw [ih,pkF_eq]
def pkKillF (r pa pb pz : Nat) (ka kb : Bool) : Bool :=
  Bool.rec true false (Nat.beq (Nat.land r (Nat.lor pz (Nat.lor (bi ka pa 0) (bi kb pb 0)))) r)
theorem pkKillF_eq (u : Bool) (K : Nat × Nat × Nat) (r a b z : Nat) (ka kb : Bool) :
    pkKillF r (pk u K a) (pk u K b) (pk u K z) ka kb = pkKill u K r a b z ka kb := by
  simp only [pkKillF,pkKill,bi_eq]
  cases Nat.beq (Nat.land r (Nat.lor (pk u K z) (Nat.lor (bif ka then pk u K a else 0) (bif kb then pk u K b else 0)))) r <;> rfl
def cut2F (u : Bool) (k a b z : Nat) (ka kb : Bool) (q : CutV × Nat) : Bool :=
  bn (bi ka (avF u q.1.1 q.1.2.2.2 a) true) (bn (bi kb (avF u q.1.1 q.1.2.2.2 b) true)
  (bi (avF u q.1.1 q.1.2.2.2 z)
    (Nat.blt (Nat.add k q.1.2.2.1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cnF q.1.1 z)) (Nat.add (bi ka (cnF q.1.1 a) 0) (bi kb (cnF q.1.1 b) 0)))))
    (bn (avF u q.1.1 q.1.2.2.2 a) (bn (avF u q.1.1 q.1.2.2.2 b)
    (Nat.blt (Nat.add (Nat.add k q.1.2.2.1) 1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cnF q.1.1 z)) (Nat.add (bi ka (cnF q.1.1 a) 0) (bi kb (cnF q.1.1 b) 0)))))))))
theorem cut2F_eq : cut2F = cut2 := by
  funext u k a b z ka kb q
  simp only [cut2F,cut2,keepB,keepC,bn_eq,bi_eq,avF_eq,cnF_eq,Bool.and_assoc]
def sep2F (u : Bool) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  bn (sameF u p z) (bn (bi ka (sameF u p a) true) (bi kb (sameF u p b) true))
theorem sep2F_eq : sep2F = sep2 := by
  funext u a b z ka kb p
  simp only [sep2F,sep2,bn_eq,bi_eq,sameF_eq]
  cases ka <;> cases kb <;> simp [Bool.and_assoc]
def atF {α β : Type} (l : List α) (n : β) (s : α → β) : Nat → β :=
  List.rec (motive := fun _ => Nat → β) (fun _ => n) (fun x _ ih i => Bool.rec (ih (Nat.pred i)) (s x) (Nat.beq i 0)) l
theorem atF_eq {α β : Type} (l : List α) (n : β) (s : α → β) (i : Nat) :
    atF l n s i = match l[i]? with | some c => s c | none => n := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    change (Bool.rec (atF l n s (Nat.pred i)) (s x) (Nat.beq i 0) : β) = _
    cases i with
    | zero => rfl
    | succ i =>
      change atF l n s i = _
      rw [ih,List.getElem?_cons_succ]
def fHF (u : Bool) (t : Tabs) (rest : List Nat) (l : List Nat) :
    (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool) (fun c => c [] [] [])
    (fun i _ ih c => bi (Nat.blt i 379)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 382)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 379))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 379)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 382)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 379))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 379 = i - 379 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-379]? <;> rfl
def withKey (l : List Nat) : Nat × List Nat := (keyOf l,l)
theorem key_any (kd : List Nat) (next : List (List Nat)) :
    (next.map withKey).any (fun q => Nat.beq q.1 (keyOf kd) && beqL kd q.2) = next.any (beqL kd) := by
  induction next with
  | nil => rfl
  | cons l next ih =>
    rw [List.map_cons,List.any_cons,List.any_cons,ih]
    congr 1
    change (Nat.beq (keyOf l) (keyOf kd) && beqL kd l) = beqL kd l
    cases h : beqL kd l
    · simp
    · rw [beqL_ok h,Nat.beq_refl]
      rfl
abbrev NKF := List (Nat × List (Nat × List Nat))
def toF (next : List (Nat × List (List Nat))) : NKF := next.map fun q => (q.1,q.2.map withKey)
def srchF (key : Nat) (kd : List Nat) (l : NKF) : Bool :=
  List.rec false (fun q _ ih => bi (Nat.ble key q.1) (anyF (fun q => bn (Nat.beq q.1 key) (beqL kd q.2)) q.2) ih) l
theorem srchF_eq (kd : List Nat) (next : List (Nat × List (List Nat))) : srchF (keyOf kd) kd (toF next) = srch (keyOf kd) kd next := by
  induction next with
  | nil => rfl
  | cons q next ih =>
    change bi (Nat.ble (keyOf kd) q.1) (anyF (fun q => bn (Nat.beq q.1 (keyOf kd)) (beqL kd q.2)) (q.2.map withKey)) (srchF (keyOf kd) kd (toF next)) = _
    simp only [bi_eq,anyF_eq,bn_eq,key_any,ih]
    rfl
def hintF (u : Bool) (k : Nat) (nk : NKF) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bi (Nat.blt i 433) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 433
  · have g : ¬ i < 433 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 379 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 382 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    unfold hintOK
    rw [h1,h2,h]
    simp only [cond_false,fL_eq,frc_eq,srchF_eq]
  · unfold hintOK
    rw [h]
    simp only [cond_true]
def kidF (u : Bool) (k : Nat) (nk : NKF) (t : Tabs) (rest : List Nat) (rl : Nat) (r pa pb pz : Nat)
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  bo (Nat.blt k (Nat.add (Nat.add rl (Nat.add (bl kk.1) (bl kk.2))) 0))
  (bo (pkKillF r pa pb pz kk.1 kk.2) (bo (anyF (sep2F u a b z kk.1 kk.2) y) (bo (anyF (cut2F u k a b z kk.1 kk.2) x)
  (anyF (hintF u k nk t rest a b z kk.1 kk.2) hints))))
def pairF (u : Bool) (k : Nat) (nk : NKF) (t : Tabs) (K : Nat × Nat × Nat) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest => frc rest.length fun rl =>
  frc (Nat.xor K.2.2 (Nat.land K.2.2 (pkrF u K rest))) fun r => frc (pkF u K a) fun pa => frc (pkF u K b) fun pb => fHF u t rest hints fun x y h =>
  allF (fun o => frc (nb o a b) fun z =>
    bo (anyF (fun x => Nat.beq x z) s) (bo (Nat.beq z 0) (bo (Nat.beq z full)
      (frc (pkF u K z) fun pz => allF (kidF u k nk t rest rl r pa pb pz x y h a b z) keeps)))) (opsOf u)
theorem kidF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (K : Nat × Nat × Nat) (r : Nat)
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat) (a b z : Nat) :
    kidF u k (toF next) t rest rest.length r (pk u K a) (pk u K b) (pk u K z) x y hints a b z = kidOK u k next t rest K r x y hints a b z := by
  funext kk
  have e : hintF u k (toF next) t rest a b z kk.1 kk.2 = hintOK u k next t rest a b z kk.1 kk.2 := by
    funext i
    exact hintF_eq u k next t rest a b z kk.1 kk.2 i
  simp only [kidF,kidOK,bo_eq,anyF_eq,pkKillF_eq,sep2F_eq,cut2F_eq,e,Bool.or_assoc]
theorem pairF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) :
    pairF u k (toF next) t (kOf t.perms) s p hints = pairOK u k next t s p hints := by
  simp only [pairF,pairOK,frc_eq,fL_eq,fHF_eq,allF_eq,anyF_eq,bo_eq,pkF_eq,pkrF_eq,kidF_eq,mem1,Bool.or_assoc]
def fC {α : Type} : List CutV → (List CutV → α) → α
  | [],k => k []
  | c::l,k => frc c.1 fun d => frc c.2.1 fun L => frc c.2.2.1 fun p => fL c.2.2.2 fun P => fC l fun l => k ((d,L,p,P)::l)
theorem fC_eq {α : Type} (l : List CutV) (k : List CutV → α) : fC l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fC,frc_eq,fL_eq,ih]
def fN1 {α : Type} : List (List Nat) → (List (Nat × List Nat) → α) → α
  | [],k => k []
  | l::ls,k => fL l fun l => frc (keyOf l) fun q => fN1 ls fun r => k ((q,l)::r)
theorem fN1_eq {α : Type} (l : List (List Nat)) (k : List (Nat × List Nat) → α) : fN1 l k = k (l.map withKey) := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fN1,fL_eq,frc_eq,ih,List.map_cons,withKey]
def fN {α : Type} : List (Nat × List (List Nat)) → (NKF → α) → α
  | [],k => k []
  | q::l,k => frc q.1 fun b => fN1 q.2 fun s => fN l fun r => k ((b,s)::r)
theorem fN_eq {α : Type} (l : List (Nat × List (List Nat))) (k : NKF → α) : fN l k = k (toF l) := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    simp only [fN,fN1_eq,frc_eq,ih]
    rfl
def stF (u : Bool) (T : Nat) (t : Tabs) (K : Nat × Nat × Nat) (k : Nat) (nk : NKF) (st : StD) : Bool :=
  fL st.1 fun s => asc s && !(mem1 T s) && allZip (pairF u k nk t K s) (pairs s) st.2
def levelF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (Nat × List (List Nat))) (D : List StD) : Bool :=
  fC t.cuts fun c => fN next fun nk => frc (kOf t.perms).1 fun kr => frc (kOf t.perms).2.1 fun ks => frc t.perms.2 fun km =>
    allF (stF u T (c,t.2) (kr,ks,km) k nk) D
theorem levelF_ok {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (Nat × List (List Nat))} {D : List StD}
    (h : levelF u T t k next D = true) : levelOK u T t k next D = true := by
  have e : ∀ s : List Nat, pairF u k (toF next) t (kOf t.perms) s = pairOK u k next t s := by
    intro s
    funext p hints
    exact pairF_eq u k next t s p hints
  have e2 : stF u T t (kOf t.perms) k (toF next) = stOK u T t k next := by
    funext st
    simp only [stF,stOK,fL_eq,e]
  simp only [levelF,fC_eq,fN_eq,frc_eq,allF_eq] at h
  change D.all (stF u T t (kOf t.perms) k (toF next)) = true at h
  rw [e2] at h
  exact h
theorem levelStep {u R T E t k D' D} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelN u T k D') (h : levelOK u T t k (mkNK 900 (D'.map Prod.fst)) D = true) : LevelN u T (k+1) D := by
  intro st hst
  refine stStep hB ht ?_ (List.all_eq_true.mp h st hst)
  intro r hr s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (mkNK_mem hr hs)
  exact hI q hq
theorem chunks {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (Nat × List (List Nat))} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
    (hl : Nat.ble D.length (n*c) = true)
    (h : ∀ i, i < n → levelOK u T t k next ((D.drop (i*c)).take c) = true) : levelOK u T t k next D = true := by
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
theorem lowSearch {u R T E K D} (hB : baseOK T R E = true) (hI : LevelN u T K D)
    (h : (D.map Prod.fst).contains (R.map xN) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  have := hI q hq
  rw [e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this


def nth : List Nat → Nat → Nat
  | [],_ => 0
  | x::l,i => bif Nat.beq i 0 then x else nth l (Nat.pred i)
def oA (a b : Nat) : Nat := Nat.land a b
def oO (a b : Nat) : Nat := Nat.lor a b
def oD (a b : Nat) : Nat := Nat.xor a (Nat.land a b)
abbrev lv (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (E D : List StD) (i : Nat) : Prop :=
  levelOK u T t k (mkNK 900 (E.map Prod.fst)) ((D.drop (i*24)).take 24) = true
theorem lF {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {E D : List StD} {i : Nat}
    (h : levelF u T t k (mkNK 900 (E.map Prod.fst)) ((D.drop (i*24)).take 24) = true) : lv u T t k E D i := levelF_ok h
def rv {α : Type} (x : Nat) (k : Nat → Nat → α) : α :=
  frc (Nat.mod x 16) fun a => bif Nat.blt a 8 then k a (Nat.div x 16) else
    frc (Nat.mod (Nat.div x 16) 16) fun b => bif Nat.blt b 8 then k (Nat.add (Nat.sub a 8) (Nat.mul 8 b)) (Nat.div x 256) else
      k (Nat.add (Nat.add (Nat.sub a 8) (Nat.mul 8 (Nat.sub b 8))) (Nat.mul 64 (Nat.mod (Nat.div x 256) 16))) (Nat.div x 4096)
def rdS (P d : List Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0,_,_ => []
  | f+1,x,acc => frc x fun x => bif Nat.beq x 0 then [] else rv x fun v y =>
      frc v fun v => bif Nat.beq v 0 then acc :: rdS P d f y d else frc (nth P (Nat.pred v)) fun h => rdS P d f y (h :: acc)

def c8:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c7:=0xcccccccccccccccccccccccccccccccc
def c6:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def b0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def c0:=0xffff0000ffff0000ffff0000ffff0000
def a0:=0xffffffff00000000ffffffff00000000
def c5:=0xffffffffffffffff0000000000000000
def e9:=oA c7 c8
def o8:=oO c7 c8
def d2:=oA c6 c8
def o9:=oO c6 c8
def r7:=oA c6 c7
def i9:=oO c6 c7
def k5:=oD c6 c7
def p0:=oO b0 c8
def n6:=oA b0 c7
def p3:=oO b0 c7
def k8:=oA b0 c6
def d9:=oO b0 c6
def N6:=oA c0 c8
def p4:=oD c8 c0
def n5:=oA c0 c7
def j9:=oO c0 c7
def v7:=oD c0 c7
def e5:=oA c0 c6
def r0:=oO c0 c6
def z0:=oD c0 c6
def l6:=oD c6 c0
def d1:=oA c0 b0
def H4:=oO c0 b0
def y9:=oD c0 b0
def y8:=oD b0 c0
def j1:=oA a0 c8
def A8:=oD c8 a0
def B0:=oA a0 c7
def d3:=oO a0 c7
def H9:=oD a0 c7
def n4:=oA a0 c6
def d8:=oO a0 c6
def z1:=oD a0 c6
def r5:=oD c6 a0
def f2:=oA a0 b0
def d4:=oO a0 b0
def e7:=oA a0 c0
def i6:=oO a0 c0
def k6:=oD a0 c0
def r6:=oD c0 a0
def d6:=oA c5 c8
def d0:=oA c5 c7
def l8:=oA c5 c6
def c9:=oO c5 c6
def f7:=oA c5 b0
def f4:=oO c5 b0
def g4:=oA c5 c0
def h8:=oA c5 a0
def d5:=oO c5 a0
def r8:=oA e9 c6
def N8:=oA e9 c0
def g5:=oA e9 c5
def F4:=oO o8 c6
def F5:=oD o8 c6
def F6:=oO o8 b0
def F7:=oD o8 b0
def d7:=oO d2 b0
def e6:=oO d2 a0
def n7:=oA d2 c5
def w1:=oO d2 c5
def I2:=oO d2 e9
def F8:=oD o9 c7
def F9:=oO o9 b0
def G0:=oD o9 b0
def B1:=oO r7 b0
def B2:=oO r7 a0
def O3:=oO r7 c5
def G3:=oD i9 c8
def k0:=oA i9 b0
def G4:=oO i9 b0
def G5:=oD i9 b0
def v8:=oD i9 c0
def I3:=oD i9 a0
def G1:=oD p0 c7
def G2:=oD p0 c6
def O4:=oO n6 c6
def n8:=oO n6 a0
def O5:=oO n6 c5
def k9:=oO n6 r7
def G6:=oD p3 c8
def G7:=oD p3 c6
def n9:=oO k8 a0
def q6:=oO k8 c5
def j3:=oA d9 c8
def G8:=oD d9 c8
def G9:=oD d9 c7
def e8:=oA d9 c0
def u2:=oA d9 a0
def B3:=oO d9 a0
def w2:=oA d9 c5
def B4:=oO d9 c5
def I0:=oA p4 a0
def z2:=oD a0 p4
def I6:=oO p4 e9
def J3:=oO p4 d2
def N9:=oD b0 n5
def H7:=oO n5 n6
def I4:=oA j9 a0
def I5:=oO j9 a0
def v9:=oD j9 a0
def s8:=oA j9 i9
def I7:=oO v7 a0
def J1:=oD i9 v7
def I9:=oD c8 e5
def B5:=oO e5 b0
def s9:=oO e5 a0
def f8:=oO e5 c5
def H8:=oO e5 k8
def l7:=oA r0 b0
def J0:=oD r0 a0
def p6:=oA r0 d9
def A4:=oD r0 e5
def J4:=oO z0 a0
def J2:=oO l6 a0
def H5:=oD c7 d1
def H6:=oD c6 d1
def f3:=oO d1 a0
def P0:=oA d1 c5
def i3:=oO d1 c5
def o0:=oO d1 d2
def L7:=oA y8 i9
def z3:=oD b0 j1
def j2:=oO j1 c0
def I1:=oD c0 j1
def z4:=oO j1 e9
def k7:=oO j1 d2
def w0:=oO j1 N6
def K4:=oO j1 p4
def K7:=oO j1 j9
def L1:=oO j1 v7
def L2:=oO j1 e5
def L0:=oD l6 j1
def N7:=oD c6 A8
def A9:=oD c0 A8
def K2:=oO A8 p4
def O6:=oO B0 c6
def O7:=oO B0 b0
def O8:=oO B0 c5
def O9:=oO B0 r7
def z5:=oD d3 c0
def e0:=oA d3 c5
def t0:=oA d3 i9
def m5:=oA d3 d9
def z6:=oA d3 j9
def K6:=oD d3 v7
def I8:=oO H9 c0
def J8:=oD i9 H9
def K5:=oD j9 H9
def A0:=oO H9 v7
def k1:=oO n4 b0
def J5:=oO n4 c0
def u3:=oO n4 c5
def A1:=oO n4 e5
def S1:=oO n4 d1
def p5:=oA d8 b0
def l9:=oA d8 c0
def J6:=oD d8 c0
def B6:=oA d8 c5
def m0:=oO d8 c5
def f6:=oA d8 d9
def t7:=oA d8 r0
def K0:=oD b0 z1
def K1:=oO z1 c0
def K3:=oO z1 z0
def J7:=oD c8 r5
def J9:=oO r5 c0
def z8:=oO r5 l6
def L3:=oO r5 j1
def O0:=oD c7 f2
def p7:=oO f2 c5
def s2:=oO f2 d2
def P7:=oO f2 r7
def L8:=oA f2 i9
def O2:=oO f2 n5
def D5:=oO f2 e5
def M4:=oA f2 r0
def e4:=oA d4 c0
def j6:=oA d4 c5
def w4:=oO d4 c5
def s0:=oO d4 d2
def P1:=oA d4 H4
def z9:=oD b0 e7
def i4:=oO e7 c5
def u7:=oO e7 d2
def Q7:=oO e7 k8
def R0:=oA e7 d9
def M0:=oA i6 i9
def L4:=oO r6 j1
def f9:=oO d6 b0
def g0:=oO d6 a0
def j4:=oO d6 d2
def q0:=oO d6 d1
def j5:=oO d6 j1
def q2:=oA d6 d3
def P5:=oO d6 d8
def x2:=oO d6 f2
def w9:=oO d6 d4
def u8:=oO d6 e7
def t8:=oO d0 c6
def t9:=oO d0 b0
def g8:=oO d0 c0
def e3:=oO d0 a0
def i7:=oO d0 r7
def k2:=oO d0 n6
def h7:=oO d0 d1
def i5:=oO d0 B0
def Q2:=oO d0 n4
def D0:=oO d0 d8
def m9:=oO d0 f2
def Q1:=oO d0 d4
def q3:=oO d0 e7
def w3:=oO l8 b0
def r9:=oO l8 a0
def S9:=oO l8 d1
def u4:=oO l8 n4
def T0:=oO l8 f2
def T1:=oO l8 e7
def g9:=oA c9 b0
def h9:=oA c9 c0
def j0:=oA c9 a0
def T2:=oA c9 e9
def f5:=oA c9 d9
def p8:=oA c9 r0
def o5:=oA c9 d3
def i0:=oA c9 d8
def i8:=oA c9 d4
def g6:=oO f7 a0
def P2:=oO f7 d2
def R7:=oO f7 e5
def S2:=oO f7 n4
def V0:=oO f7 d8
def k3:=oO f7 f2
def E1:=oO f7 e7
def j7:=oA f4 c8
def m7:=oA f4 c0
def w5:=oA f4 a0
def B7:=oA f4 H4
def q1:=oA f4 d3
def S5:=oA f4 d8
def m8:=oA f4 d4
def p9:=oO g4 a0
def Q8:=oO g4 k8
def R1:=oA g4 d9
def S3:=oO g4 n4
def U3:=oO g4 f2
def U5:=oA g4 d4
def j8:=oO g4 e7
def P3:=oO h8 d2
def Q9:=oO h8 k8
def R8:=oO h8 e5
def T7:=oO h8 d1
def B9:=oA d5 e9
def P4:=oA d5 d2
def C4:=oO d5 d2
def P6:=oO d5 r7
def P8:=oO d5 n6
def Q4:=oO d5 k8
def R4:=oA d5 d9
def R5:=oO d5 e5
def T5:=oO d5 d1
def B8:=oO r8 b0
def w6:=oO r8 a0
def g7:=oO r8 n6
def W3:=oO r8 f2
def u5:=oO g5 b0
def l0:=oO g5 a0
def k4:=oO g5 n6
def Z0:=oO g5 d1
def x3:=oO g5 j1
def y2:=oO g5 f2
def Z1:=oO g5 e7
def H0:=oD F4 b0
def H1:=oD F6 c6
def w7:=oA d7 c0
def C0:=oA d7 a0
def C1:=oA d7 c5
def s6:=oO d7 j1
def q8:=oA d7 d3
def W5:=oA d7 d8
def u9:=oO d7 d6
def y3:=oA d7 c9
def u6:=oA d7 f4
def v4:=oA d7 d5
def C2:=oA e6 b0
def C3:=oA e6 c0
def C5:=oA e6 c5
def W8:=oO e6 d1
def v0:=oO e6 d6
def W7:=oA e6 c9
def X0:=oO e6 f7
def X1:=oA e6 f4
def s1:=oA e6 d5
def X2:=oO n7 d1
def X3:=oO n7 f2
def X4:=oO n7 e7
def L5:=oO I2 c0
def H2:=oD F9 c7
def s5:=oO B2 n6
def v1:=oO B2 d0
def L6:=oO k0 c0
def L9:=oO k0 a0
def A2:=oD k0 a0
def A3:=oD a0 k0
def H3:=oD G4 c8
def A7:=oA v8 d3
def M8:=oD v8 H9
def E2:=oO n8 d0
def n0:=oO n8 r8
def y4:=oO n8 g5
def T8:=oA k9 d8
def a02:=oO k9 e7
def U7:=oA k9 c9
def Q3:=oA n9 c0
def N5:=oD n9 c0
def M5:=oO n9 d1
def l5:=oO n9 f7
def Q5:=oA q6 c7
def Q6:=oA q6 c0
def Y4:=oA q6 d3
def S4:=oO q6 f2
def s4:=oO j3 a0
def T4:=oA j3 r0
def Y5:=oA j3 d3
def x7:=oA j3 d8
def a01:=oO j3 e7
def U6:=oA j3 c9
def D3:=oO e8 a0
def D4:=oO e8 c5
def v2:=oA e8 d8
def m6:=oA e8 d4
def x4:=oO e8 e7
def E0:=oA e8 c9
def S7:=oA e8 f4
def x5:=oO e8 g4
def a05:=oO e8 h8
def U8:=oA u2 c9
def R2:=oA B3 c5
def U4:=oA B3 r0
def q7:=oA B3 c9
def R3:=oA B3 d5
def T9:=oA w2 d8
def D6:=oA w2 d4
def Y6:=oA B4 d3
def y0:=oA B4 d8
def D7:=oA B4 d4
def M3:=oA I4 i9
def M1:=oA I5 b0
def M9:=oA I5 i9
def T3:=oO s9 g4
def R6:=oA f8 c7
def S6:=oO f8 e7
def A5:=oD l7 a0
def A6:=oD a0 l7
def T6:=oA p6 c9
def N2:=oA A4 a0
def X9:=oO f3 d6
def Z4:=oO f3 d0
def y7:=oA f3 c9
def V2:=oO f3 g4
def x6:=oA f3 d5
def V1:=oO P0 e7
def D8:=oA i3 c8
def D9:=oA i3 c7
def x8:=oO i3 e7
def a07:=oO o0 j1
def E6:=oO o0 e7
def a09:=oO o0 d6
def N1:=oO L7 k6
def K8:=oD j2 c7
def K9:=oA j2 c6
def M2:=oO j2 e9
def M7:=oO j2 d2
def Y8:=oA z4 c9
def Y9:=oA z4 f4
def V7:=oO k7 d6
def V5:=oA k7 c9
def W4:=oA k7 k9
def Y2:=oA k7 w2
def N0:=oA K7 i9
def O1:=oD c6 A9
def V8:=oO O9 d0
def P9:=oO e0 c6
def C9:=oO e0 b0
def M6:=oA t0 c0
def E9:=oA m5 c9
def Y7:=oA m5 f4
def Z3:=oA m5 d5
def o6:=oO z6 d1
def R9:=oA u3 c7
def S0:=oA u3 c0
def Y1:=oO p5 d6
def V6:=oA p5 c9
def q4:=oO p5 f7
def E3:=oA l9 c9
def l4:=oO l9 g4
def S8:=oA l9 d5
def q5:=oA m0 d9
def U0:=oA p7 c8
def U1:=oA p7 c7
def U2:=oA p7 c0
def X7:=oA p7 p0
def a0a:=oO s2 d6
def X5:=oO s2 f7
def a0d:=oO P7 d0
def N3:=oO M4 c7
def y5:=oO e4 d6
def s7:=oO e4 d0
def E4:=oA e4 f4
def v3:=oO e4 g4
def F3:=oO e4 e0
def q9:=oA e4 m0
def E5:=oO j6 n7
def V9:=oA w4 c8
def W0:=oA w4 c7
def W2:=oA w4 c6
def y1:=oA w4 p0
def W9:=oA s0 c0
def W6:=oA s0 d5
def V3:=oA i4 c8
def V4:=oA i4 c7
def a03:=oA i4 B4
def a0b:=oO u7 d6
def a04:=oO R0 h8
def F1:=oO R0 i3
def w8:=oA f9 c0
def C6:=oA f9 a0
def v5:=oA f9 d3
def X6:=oA f9 d8
def a0q:=oA f9 m5
def C7:=oA g0 b0
def C8:=oA g0 c0
def X8:=oA g0 d9
def Y3:=oO g0 f7
def a0f:=oO q0 j1
def v6:=oO q2 b0
def E8:=oA P5 d9
def Y0:=oA w9 c0
def Q0:=oA t9 c0
def a0w:=oA g8 b0
def D2:=oA e3 c6
def s3:=oA e3 b0
def D1:=oA e3 c0
def F2:=oA e3 d7
def a0s:=oA e3 f9
def a0c:=oO i7 d1
def a0e:=oO i7 e7
def a0m:=oO k2 e7
def Z7:=oA h7 c8
def a0g:=oO h7 B0
def y6:=oA D0 d9
def Z8:=oA m9 c8
def a0u:=oA m9 p0
def Z5:=oA Q1 c6
def Z6:=oA Q1 c0
def Z2:=oA Q1 p0
def Z9:=oA q3 c8
def U9:=oA u4 d4
def a08:=oO T2 n6
def a0i:=oA p8 B3
def a0k:=oA V0 d3
def x9:=oO j7 a0
def a0l:=oO j7 e7
def a0h:=oO U5 d0
def a0o:=oO B9 n6
def a00:=oA Q4 c0
def a0p:=oO g7 e7
def a0r:=oO k4 e7
def a06:=oA s6 c7
def a0n:=oA s6 B4
def a0t:=oO q8 q2
def a0j:=oA v0 B3
def N4:=oD M5 c7
def F0:=oO m6 c7
def E7:=oA y0 F9
def a0x:=oA o6 d7
def a0v:=oA s7 c6
def b0_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b0_R : List Nat := [0, 1, 2]
def b0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4)],0x6060606060606060606060606060606000000000000000000000000000000000484848484848484848484848484848480000000000000000000000000000000028282828282828282828282828282828))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := []
def b0_P : List Nat := []
noncomputable def b0_D3 : List StD := ([
([c8,c7,c6],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
def b0_D2 : List StD := []
theorem b0_I2 : LevelN true b0_T 2 b0_D2 := by intro s h; cases h
theorem b0_C3x0:lv true b0_T b0_t 2 b0_D2 b0_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 24 b0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  ))
theorem b0_L : LowN true b0_R b0_T 4 := lowSearch b0_B b0_I3 (by decide +kernel)
def b1_T : Nat := 0xfee8fee8fee8fee8fee8fee8fee8fee8
def b1_R : List Nat := [0, 1, 2, 3]
def b1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S1 : SliceN true b1_R b1_T (0x3333,4,[0, 2, 3]) := mkSlice (w:=0) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S2 : SliceN true b1_R b1_T (0xf0f,4,[0, 1, 3]) := mkSlice (w:=0) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S3 : SliceN true b1_R b1_T (0xff,4,[0, 1, 2]) := mkSlice (w:=0) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0x5555,4,[1, 2, 3]),(0x3333,4,[0, 2, 3]),(0xf0f,4,[0, 1, 3]),(0xff,4,[0, 1, 2])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,b1_S1,b1_S2,b1_S3,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x16001600160016001600160016001600000000000000000000000000000000001060106010601060106010601060106000000000000000000000000000000000044804480448044804480448044804480000000000000000000000000000000002280228022802280228022802280228))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := [0,1,2,3,433]
def b1_P : List Nat := []
noncomputable def b1_D6 : List StD := ([
([c8,c7,c6,b0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D5 : List StD := ([
([c8,c7,o8,c6,b0],0x10000000000),
([c8,c7,c6,o9,b0],0x10000000000),
([c8,c7,c6,i9,b0],0x10000000000),
([c8,c7,c6,b0,p0],0x10000000000),
([c8,c7,c6,b0,p3],0x10000000000),
([c8,c7,c6,b0,d9],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D4 : List StD := ([
([F7,c8,c7,c6,b0],0x10000000000),
([G0,c8,c7,c6,b0],0x10000000000),
([G5,c8,c7,c6,b0],0x10000000000),
([F5,c8,c7,c6,b0],0x10000000000),
([G2,c8,c7,c6,b0],0x10000000000),
([G7,c8,c7,c6,b0],0x10000000000),
([F8,c8,c7,c6,b0],0x10000000000),
([G1,c8,c7,c6,b0],0x10000000000),
([G9,c8,c7,c6,b0],0x10000000000),
([G3,c8,c7,c6,b0],0x10000000000),
([G6,c8,c7,c6,b0],0x10000000000),
([G8,c8,c7,c6,b0],0x10000000000),
([c7,o8,c6,o9,b0],0x10000000000),
([c8,o8,c6,i9,b0],0x10000000000),
([c8,c7,o9,i9,b0],0x10000000000),
([c8,c7,c6,F4,b0],0x10000000000),
([c7,o8,c6,b0,p0],0x10000000000),
([c7,c6,o9,b0,p0],0x10000000000),
([c8,o8,c6,b0,p3],0x10000000000),
([c8,c6,i9,b0,p3],0x10000000000),
([c8,c7,c6,p0,p3],0x10000000000),
([c8,c7,c6,b0,F6],0x10000000000),
([c8,c7,o9,b0,d9],0x10000000000),
([c8,c7,i9,b0,d9],0x10000000000),
([c8,c7,c6,p0,d9],0x10000000000),
([c8,c7,c6,p3,d9],0x10000000000),
([c8,c7,c6,b0,F9],0x10000000000),
([c8,c7,c6,b0,G4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D3 : List StD := ([
([H0,c8,c7,c6],0x1000000),
([H1,c8,c7,b0],0x1000000),
([H2,c8,c6,b0],0x1000000),
([H3,c7,c6,b0],0x1000000),
([o8,o9,i9,b0],0x1000000),
([o8,c6,p0,p3],0x1000000),
([c7,o9,p0,d9],0x1000000),
([c8,i9,p3,d9],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D2 : List StD := []
theorem b1_I2 : LevelN true b1_T 2 b1_D2 := by intro s h; cases h
theorem b1_C3x0:lv true b1_T b1_t 2 b1_D2 b1_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I3 : LevelN true b1_T 3 b1_D3 := levelStep b1_B b1_W b1_I2 (chunks 24 b1_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C3x0
  ))
theorem b1_C4x0:lv true b1_T b1_t 3 b1_D3 b1_D4 0:=lF (by decide +kernel)
theorem b1_C4x1:lv true b1_T b1_t 3 b1_D3 b1_D4 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I4 : LevelN true b1_T 4 b1_D4 := levelStep b1_B b1_W b1_I3 (chunks 24 b1_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C4x0
  · exact b1_C4x1
  ))
theorem b1_C5x0:lv true b1_T b1_t 4 b1_D4 b1_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I5 : LevelN true b1_T 5 b1_D5 := levelStep b1_B b1_W b1_I4 (chunks 24 b1_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C5x0
  ))
theorem b1_C6x0:lv true b1_T b1_t 5 b1_D5 b1_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I6 : LevelN true b1_T 6 b1_D6 := levelStep b1_B b1_W b1_I5 (chunks 24 b1_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C6x0
  ))
theorem b1_L : LowN true b1_R b1_T 7 := lowSearch b1_B b1_I6 (by decide +kernel)
def b2_T : Nat := 0xfefee800fefee800fefee800fefee800
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,1,17)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xff00ff00,7,[0, 1, 2, 4]) := mkSlice (w:=8) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xff00ff00,7,[0, 1, 2, 4])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x16fe000016fe000016fe000016fe0000000000000000000000000000000000000016e8000016e8000016e8000016e800000000000000000000000000000000001010680010106800101068001010680000000000000000000000000000000000040448000404480004044800040448000000000000000000000000000000000002022800020228000202280002022800))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := []
def b2_P : List Nat := [0]
noncomputable def b2_D7 : List StD := ([
([c8,c7,c6,b0,c0],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D6 : List StD := []
theorem b2_I6 : LevelN true b2_T 6 b2_D6 := by intro s h; cases h
theorem b2_C7x0:lv true b2_T b2_t 6 b2_D6 b2_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I7 : LevelN true b2_T 7 b2_D7 := levelStep b2_B b2_W b2_I6 (chunks 24 b2_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C7x0
  ))
theorem b2_L : LowN true b2_R b2_T 8 := lowSearch b2_B b2_I7 (by decide +kernel)
def b3_T : Nat := 0xffe0c000ffe0c000ffe0c000ffe0c000
def b3_R : List Nat := [0, 1, 2, 3, 4]
def b3_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b3_B b0_B b0_L (by decide +kernel)
theorem b3_S1 : SliceN true b3_R b3_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b3_B b0_B b0_L (by decide +kernel)
theorem b3_S2 : SliceN true b3_R b3_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b3_B b0_B b0_L (by decide +kernel)
def b3_Z : List SliceD := [(0x44444444,4,[2, 3, 4]),(0x88888888,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,b3_S1,b3_S2,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fe000003fe000003fe000003fe00000000000000000000000000000000000001f20c0001f20c0001f20c0001f20c0000000000000000000000000000000000001e0c00001e0c00001e0c00001e0c000000000000000000000000000000000000060c0000060c0000060c0000060c0000000000000000000000000000000000000204000002040000020400000204000))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := [0,1,2,433]
def b3_P : List Nat := []
noncomputable def b3_D6 : List StD := ([
([c8,c7,c6,b0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D5 : List StD := ([
([y8,c8,c7,c6,b0,c0],0x1000000000000000),
([y9,c8,c7,c6,b0,c0],0x1000000000000000),
([c8,c7,c6,d1,b0,c0],0x1000000000000000),
([c8,c7,c6,b0,c0,H4],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D4 : List StD := ([
([y8,y9,c8,c7,c6],0x10000000000),
([H6,c8,c7,b0,c0],0x10000000000),
([H5,c8,c6,b0,c0],0x10000000000),
([c8,c7,H8,b0,c0],0x10000000000),
([c8,H7,c6,b0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D3 : List StD := []
theorem b3_I3 : LevelN true b3_T 3 b3_D3 := by intro s h; cases h
theorem b3_C4x0:lv true b3_T b3_t 3 b3_D3 b3_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := levelStep b3_B b3_W b3_I3 (chunks 24 b3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C4x0
  ))
theorem b3_C5x0:lv true b3_T b3_t 4 b3_D4 b3_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I5 : LevelN true b3_T 5 b3_D5 := levelStep b3_B b3_W b3_I4 (chunks 24 b3_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C5x0
  ))
theorem b3_C6x0:lv true b3_T b3_t 5 b3_D5 b3_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I6 : LevelN true b3_T 6 b3_D6 := levelStep b3_B b3_W b3_I5 (chunks 24 b3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C6x0
  ))
theorem b3_L : LowN true b3_R b3_T 7 := lowSearch b3_B b3_I6 (by decide +kernel)
def b4_T : Nat := 0xfffcfc80fffcfc80fffcfc80fffcfc80
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,2,18)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0xaaaaaaaa,7,[1, 2, 3, 4]) := mkSlice (w:=1) b4_B b1_B b1_L (by decide +kernel)
def b4_Z : List SliceD := [(0xaaaaaaaa,7,[1, 2, 3, 4])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x37c0000037c0000037c0000037c00000000000000000000000000000000000003007c0003007c0003007c0003007c00000000000000000000000000000000000030348000303480003034800030348000000000000000000000000000000000000c0c80000c0c80000c0c80000c0c800000000000000000000000000000000000040480000404800004048000040480))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := [0]
noncomputable def b4_D7 : List StD := ([
([c8,c7,c6,b0,c0],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D6 : List StD := []
theorem b4_I6 : LevelN true b4_T 6 b4_D6 := by intro s h; cases h
theorem b4_C7x0:lv true b4_T b4_t 6 b4_D6 b4_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I7 : LevelN true b4_T 7 b4_D7 := levelStep b4_B b4_W b4_I6 (chunks 24 b4_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C7x0
  ))
theorem b4_L : LowN true b4_R b4_T 8 := lowSearch b4_B b4_I7 (by decide +kernel)
def b5_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b5_R : List Nat := [0, 1, 2, 3]
def b5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
def b5_Z : List SliceD := []
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  intro s h; cases h
def b5_C : List (Nat × List (Nat × Nat × Nat)) := []
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3a003a003a003a003a003a003a003a000000000000000000000000000000000052c052c052c052c052c052c052c052c00000000000000000000000000000000010c010c010c010c010c010c010c010c0000000000000000000000000000000000a400a400a400a400a400a400a400a40))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := []
def b5_P : List Nat := []
noncomputable def b5_D3 : List StD := ([
([c8,c7,c6,b0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D2 : List StD := []
theorem b5_I2 : LevelN true b5_T 2 b5_D2 := by intro s h; cases h
theorem b5_C3x0:lv true b5_T b5_t 2 b5_D2 b5_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := levelStep b5_B b5_W b5_I2 (chunks 24 b5_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C3x0
  ))
theorem b5_L : LowN true b5_R b5_T 4 := lowSearch b5_B b5_I3 (by decide +kernel)
def b6_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b6_R : List Nat := [0, 1, 2, 3]
def b6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b6_B b0_B b0_L (by decide +kernel)
def b6_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x7c007c007c007c007c007c007c007c000000000000000000000000000000000034803480348034803480348034803480000000000000000000000000000000000c800c800c800c800c800c800c800c800000000000000000000000000000000004800480048004800480048004800480))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := [0]
noncomputable def b6_D4 : List StD := ([
([c8,c7,c6,b0],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D3 : List StD := []
theorem b6_I3 : LevelN true b6_T 3 b6_D3 := by intro s h; cases h
theorem b6_C4x0:lv true b6_T b6_t 3 b6_D3 b6_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := levelStep b6_B b6_W b6_I3 (chunks 24 b6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C4x0
  ))
theorem b6_L : LowN true b6_R b6_T 5 := lowSearch b6_B b6_I4 (by decide +kernel)
def b7_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b7_R : List Nat := [0, 1, 2, 3]
def b7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b7_B b0_B b0_L (by decide +kernel)
def b7_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3e003e003e003e003e003e003e003e000000000000000000000000000000000012c012c012c012c012c012c012c012c00000000000000000000000000000000004c004c004c004c004c004c004c004c00000000000000000000000000000000002400240024002400240024002400240))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := []
def b7_P : List Nat := [0]
noncomputable def b7_D4 : List StD := ([
([c8,c7,c6,b0],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D3 : List StD := []
theorem b7_I3 : LevelN true b7_T 3 b7_D3 := by intro s h; cases h
theorem b7_C4x0:lv true b7_T b7_t 3 b7_D3 b7_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I4 : LevelN true b7_T 4 b7_D4 := levelStep b7_B b7_W b7_I3 (chunks 24 b7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C4x0
  ))
theorem b7_L : LowN true b7_R b7_T 5 := lowSearch b7_B b7_I4 (by decide +kernel)
def b8_T : Nat := 0xfffff8a8fc00c000fffff8a8fc00c000
def b8_R : List Nat := [0, 1, 2, 3, 4, 5]
def b8_E : List (Nat × Nat × Nat) := [(0,34,35),(1,12,14),(2,10,14),(3,6,14),(4,10,26),(5,3,35)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0xaaaaaaaaaaaaaaaa,8,[1, 2, 4, 3, 5]) := mkSlice (w:=1) b8_B b2_B b2_L (by decide +kernel)
theorem b8_S1 : SliceN true b8_R b8_T (0x3333333333333333,7,[0, 3, 2, 4, 5]) := mkSlice (w:=0) b8_B b3_B b3_L (by decide +kernel)
theorem b8_S2 : SliceN true b8_R b8_T (0xff00ff00ff00ff00,8,[0, 1, 5, 2, 4]) := mkSlice (w:=8) b8_B b4_B b4_L (by decide +kernel)
theorem b8_S3 : SliceN true b8_R b8_T (0x4444444444444444,4,[2, 5, 4, 3]) := mkSlice (w:=2) b8_B b5_B b5_L (by decide +kernel)
theorem b8_S4 : SliceN true b8_R b8_T (0x2222222222222222,5,[3, 2, 4, 5]) := mkSlice (w:=1) b8_B b6_B b6_L (by decide +kernel)
theorem b8_S5 : SliceN true b8_R b8_T (0x5050505050505050,5,[1, 4, 5, 3]) := mkSlice (w:=4) b8_B b7_B b7_L (by decide +kernel)
theorem b8_S6 : SliceN true b8_R b8_T (0xa0a0a0a0a0a0a0a,5,[3, 1, 4, 5]) := mkSlice (w:=1) b8_B b6_B b6_L (by decide +kernel)
theorem b8_S7 : SliceN true b8_R b8_T (0xaaaa0000aaaa,5,[3, 1, 2, 5]) := mkSlice (w:=1) b8_B b6_B b6_L (by decide +kernel)
theorem b8_S8 : SliceN true b8_R b8_T (0x3030303030303030,5,[0, 3, 4, 5]) := mkSlice (w:=4) b8_B b7_B b7_L (by decide +kernel)
theorem b8_S9 : SliceN true b8_R b8_T (0xc0c0c0c0c0c0c0c,4,[0, 3, 4, 5]) := mkSlice (w:=2) b8_B b5_B b5_L (by decide +kernel)
theorem b8_S10 : SliceN true b8_R b8_T (0x1100110011001100,4,[2, 4, 5]) := mkSlice (w:=8) b8_B b0_B b0_L (by decide +kernel)
theorem b8_S11 : SliceN true b8_R b8_T (0xf000f000f000f00,5,[0, 1, 5, 4]) := mkSlice (w:=8) b8_B b6_B b6_L (by decide +kernel)
theorem b8_S12 : SliceN true b8_R b8_T (0xf0f00000f0f0,4,[0, 1, 3, 5]) := mkSlice (w:=4) b8_B b5_B b5_L (by decide +kernel)
theorem b8_S13 : SliceN true b8_R b8_T (0xff000000ff00,5,[0, 1, 5, 2]) := mkSlice (w:=8) b8_B b6_B b6_L (by decide +kernel)
theorem b8_S14 : SliceN true b8_R b8_T (0x55005500,4,[1, 2, 4]) := mkSlice (w:=8) b8_B b0_B b0_L (by decide +kernel)
theorem b8_S15 : SliceN true b8_R b8_T (0xffff00000000,4,[1, 3, 2, 0]) := mkSlice (w:=32) b8_B b5_B b5_L (by decide +kernel)
def b8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,8,[1, 2, 4, 3, 5]),(0x3333333333333333,7,[0, 3, 2, 4, 5]),(0xff00ff00ff00ff00,8,[0, 1, 5, 2, 4]),(0x4444444444444444,4,[2, 5, 4, 3]),(0x2222222222222222,5,[3, 2, 4, 5]),(0x5050505050505050,5,[1, 4, 5, 3]),(0xa0a0a0a0a0a0a0a,5,[3, 1, 4, 5]),(0xaaaa0000aaaa,5,[3, 1, 2, 5]),(0x3030303030303030,5,[0, 3, 4, 5]),(0xc0c0c0c0c0c0c0c,4,[0, 3, 4, 5]),(0x1100110011001100,4,[2, 4, 5]),(0xf000f000f000f00,5,[0, 1, 5, 4]),(0xf0f00000f0f0,4,[0, 1, 3, 5]),(0xff000000ff00,5,[0, 1, 5, 2]),(0x55005500,4,[1, 2, 4]),(0xffff00000000,4,[1, 3, 2, 0])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,b8_S1,b8_S2,b8_S3,b8_S4,b8_S5,b8_S6,b8_S7,b8_S8,b8_S9,b8_S10,b8_S11,b8_S12,b8_S13,b8_S14,b8_S15,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(3,[]),(7,[]),(14,[]),(6,[]),(15,[]),(10,[]),(8,[]),(1,[]),(11,[]),(12,[]),(9,[]),(0,[]),(2,[]),(2,[(2,0,4)]),(2,[(0,0,2)]),(0,[(1,0,1)]),(2,[(1,1,3)]),(0,[(1,0,2)]),(2,[(1,1,4)]),(13,[]),(0,[(1,0,4)]),(2,[(1,1,2)]),(0,[(3,0,4)]),(0,[(1,1,2)]),(2,[(1,3,4)]),(0,[(1,1,4)]),(2,[(1,2,3)]),(0,[(3,1,4)]),(1,[(0,3,4)]),(0,[(1,2,4)]),(1,[(1,3,4)]),(2,[(1,2,4)]),(1,[(2,3,4)]),(0,[(3,2,4)]),(1,[(3,3,4)]),(8,[(2,0,2)]),(2,[(0,0,2),(1,4,5)]),(8,[(0,0,3)]),(4,[]),(11,[(0,0,2)]),(0,[(1,0,1),(1,0,2)]),(2,[(1,1,3),(1,1,4)]),(0,[(1,0,1),(1,0,4)]),(2,[(1,1,3),(1,1,2)]),(0,[(1,0,1),(0,3,5)]),(2,[(1,1,3),(3,4,5)]),(0,[(1,0,1),(3,2,5)]),(2,[(1,1,3),(3,2,5)]),(2,[(1,1,4),(1,1,2)]),(0,[(1,0,2),(1,2,4)]),(2,[(1,1,4),(1,2,5)]),(2,[(1,1,4),(3,2,5)]),(2,[(1,1,2),(3,4,5)]),(0,[(3,0,4),(1,2,5)]),(0,[(1,1,2),(0,3,5)]),(0,[(1,1,2),(1,2,4)]),(2,[(1,3,4),(3,2,5)]),(2,[(1,2,3),(3,4,5)]),(0,[(3,1,4),(2,3,5)]),(1,[(0,3,4),(2,1,5)]),(0,[(1,2,4),(3,0,5)]),(2,[(1,2,4),(3,1,5)]),(0,[(1,2,4),(3,1,5)]),(1,[(2,3,4),(3,3,4)]),(8,[(0,0,3),(1,2,4)]),(0,[(1,0,1),(1,0,2),(0,3,5)]),(6,[(0,0,1)]),(0,[(1,1,2),(0,3,5),(1,4,6)]),(0,[(1,1,2),(0,3,5),(3,4,6)]),(5,[(1,0,1)])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(16,0),(24,0),(28,0),(0,10)],0x1d5808fc00c000001d5808fc00c000000000000000000000000000000000000000040003ff3f8a0000040000000000000000000000000000000000000000000000004000ff3ff80000004000000000000000000000000000000000000000000000040000003fff00000400000000000000000000000000000000000000000003ff38a80000000003ff38a80000000000000000000000000000000000000000075700a83c000000075700a83c0000000000000000000000000000000000000000075000fc00c00000075000fc00c00000000000000000000000000000000000000070203c00c000000070203c00c00000000000000000000000000000000000000018080c00c000000018080c00c00000000000000000000000000000000000000008a804004000000008a804004000))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,433]
def b8_P : List Nat := [12,20,55,31,45,13,25,17,37,35,19,32,46,33,61,15,21,30,40,42,43,29,53,58,14,16,18,22,24,26,27,70,65,66,67,68,69,36,38,39,41,44,47,48,49,50,51,52,54,56,57,59,60,62,63,64,23,28,34]
noncomputable def b8_D9 : List StD := ([
([c8,c7,c6,b0,c0,a0],0x1006060006000600101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D8 : List StD := ([
([p4,c7,c6,b0,c0,a0],0x100039000390000001000),
([j1,c7,c6,b0,c0,a0],0x10002800028000001002800),
([r5,c8,c7,c6,b0,c0,a0],0x10000000000000000000001),
([r6,c8,c7,c6,b0,c0,a0],0x10000002000201e0000000020001),
([l6,c8,c7,c6,b0,c0,a0],0x1000000000000000000000),
([k6,c8,c7,c6,b0,c0,a0],0x1000000001a001a007b0000000001),
([z0,c8,c7,c6,b0,c0,a0],0x1002000000000000000020001),
([z1,c8,c7,c6,b0,c0,a0],0x10000000000007a0000006000),
([k5,c8,c7,c6,b0,c0,a0],0x1000000000000000000000),
([v7,c8,c7,c6,b0,c0,a0],0x1002000000000000000020001),
([H9,c8,c7,c6,b0,c0,a0],0x100000000000079000000000),
([c8,c7,e5,c6,b0,c0,a0],0x10000000000000000000010),
([c8,c7,n4,c6,b0,c0,a0],0x1000000000000000000000),
([c8,c7,c6,i9,b0,c0,a0],0x1001801800018000180000180003a03a00100),
([c8,c7,c6,b0,e7,c0,a0],0x100000060000000002e0001000),
([c8,c7,c6,b0,c0,j9,a0],0x100001b01b01b000000001b003b003b000),
([c8,c7,c6,b0,c0,r0,a0],0x1000070707000070000003d003d000),
([c8,c7,c6,b0,c0,a0,d3],0x100003c003c000000000029029029000),
([c8,c7,c6,b0,c0,a0,d8],0x100003f003f0000000000103e03e000),
([c8,c7,c6,b0,c0,a0,i6],0x100001c001c00001c04004041c0402a02a02a000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D7 : List StD := ([
([r6,k6,c8,c7,c6,b0],0x100078000000000000),
([r5,z1,c8,c7,b0,c0],0x1000000000000000),
([l6,z0,c8,c7,b0,a0],0x1000000000000000),
([z9,c8,c7,c6,c0,a0],0x10000006d000000000),
([z3,j1,c7,c6,c0,a0],0x1000000000000000),
([c8,c7,K0,c6,c0,a0],0x10000000000006c000),
([c8,c7,c6,k0,c0,a0],0x100000000000505000),
([c8,c7,c6,l7,c0,a0],0x10007000000003030300),
([z8,c8,c7,b0,c0,a0],0x1000000000000000),
([I0,c7,c6,b0,c0,a0],0x1000000000000000),
([K2,c7,c6,b0,c0,a0],0x1000000000000000),
([I9,c7,c6,b0,c0,a0],0x1000000000000000),
([I6,c7,c6,b0,c0,a0],0x1000000000000000),
([J3,c7,c6,b0,c0,a0],0x1000000000000000),
([I2,c7,c6,b0,c0,a0],0x1000000000000000),
([K4,c7,c6,b0,c0,a0],0x1000000000000000),
([J7,c7,c6,b0,c0,a0],0x1000000000000000),
([z4,c7,c6,b0,c0,a0],0x1000000000000000),
([k7,c7,c6,b0,c0,a0],0x1000000000000000),
([w0,c7,c6,b0,c0,a0],0x1000000000000000),
([c8,c6,s8,b0,c0,a0],0x1000000000000000),
([c8,c6,t0,b0,c0,a0],0x1000000000000000),
([c7,c6,b0,c0,z2,a0],0x1000000000000000),
([c7,c6,b0,c0,j2,a0],0x1000001901900001900000),
([c8,c6,b0,c0,z6,a0],0x1000000000000000),
([c8,c7,e5,b0,r0,a0],0x1000000000000000),
([c8,c7,b0,c0,t7,a0],0x1000000000000000),
([r5,p4,c7,c6,b0,c0,a0],0x1000000000000000000000),
([p4,l6,c7,c6,b0,c0,a0],0x1000000000000000000000),
([p4,k5,c7,c6,b0,c0,a0],0x10000000000004e000000000),
([r5,j1,c7,c6,b0,c0,a0],0x1000000000000000000000),
([r6,j1,c7,c6,b0,c0,a0],0x1000000000000000000000),
([l6,j1,c7,c6,b0,c0,a0],0x10000000000000000002b000),
([I3,c8,c7,c6,b0,c0,a0],0x10000000000000000005c000),
([v9,c8,c7,c6,b0,c0,a0],0x100000000001e0000000068000),
([J0,c8,c7,c6,b0,c0,a0],0x10000000000000000006b000),
([v8,c8,c7,c6,b0,c0,a0],0x10000001d0001d005b00000001d000),
([z5,c8,c7,c6,b0,c0,a0],0x10002f00000001a000000002f000),
([J6,c8,c7,c6,b0,c0,a0],0x10003800000000000000038000),
([k5,j1,c7,c6,b0,c0,a0],0x1000000000000000004f0000),
([v7,j1,c7,c6,b0,c0,a0],0x1000000000000000000000),
([A0,c8,c7,c6,b0,c0,a0],0x100000000404001f01f0000006e000),
([I1,j1,c7,c6,b0,c0,a0],0x1000000000000000000000),
([c8,c7,J8,c6,b0,c0,a0],0x1000000000000000000000),
([c8,c7,K5,c6,b0,c0,a0],0x1000000000200001e00000000),
([c8,c7,J1,c6,b0,c0,a0],0x1000000000000000000000),
([c8,c7,K6,c6,b0,c0,a0],0x1000000000000000000000),
([j1,c7,e5,c6,b0,c0,a0],0x10000000002b000000000000),
([c8,c7,c6,s8,b0,c0,a0],0x1000000000000000000000),
([l6,c8,c7,i9,b0,c0,a0],0x1000000000000000000000),
([c8,c7,c6,t0,b0,c0,a0],0x1000000000000000000000),
([c8,c7,c6,b0,c0,J9,a0],0x1000000000000000000000),
([c8,c7,c6,b0,c0,K1,a0],0x1000000000000000000000),
([c8,c7,c6,b0,c0,I8,a0],0x100000000000000000069000),
([j1,c7,c6,b0,c0,j2,a0],0x100000000000000000001900),
([c8,c7,c6,b0,c0,z6,a0],0x1000000000000000000000),
([p4,c7,c6,b0,c0,j9,a0],0x1000000000000000000000),
([j1,c7,c6,b0,c0,j9,a0],0x1000000000000000000000),
([c8,c6,i9,b0,c0,j9,a0],0x1000002c000002c0000005900000),
([c8,c7,c6,b0,c0,J5,a0],0x1000000000000000000000),
([r5,c8,c7,b0,c0,r0,a0],0x1000000000000000000000),
([c8,c7,c6,b0,c0,a0,J2],0x1000000000000000000000),
([c8,c7,c6,b0,c0,a0,J4],0x10000200000000000000000),
([c8,c7,c6,b0,c0,a0,I7],0x10000200000000000000000),
([p4,c7,c6,b0,c0,a0,d3],0x1000000000000000000000),
([j1,c7,c6,b0,c0,a0,d3],0x100000000000000005800000),
([z4,c7,c6,b0,c0,a0,d3],0x1000000000000000000000),
([c8,c6,i9,b0,c0,a0,d3],0x100005a00000000000002d02d000),
([c8,c6,b0,c0,j9,a0,d3],0x100000005d00000000000000),
([c8,c7,c6,b0,c0,a0,s9],0x1000000000000000000000),
([l6,c8,c7,b0,c0,a0,d8],0x1000000000000000000000),
([p4,c7,c6,b0,c0,a0,i6],0x1000000000000000000000),
([j1,c7,c6,b0,c0,a0,i6],0x1000000000000000000000),
([w0,c7,c6,b0,c0,a0,i6],0x1000000000000000000000),
([c8,c7,c6,b0,c0,a0,i6],0x1000000000000000000000),
([c8,c7,c6,b0,c0,a0,I5],0x100005f00000000000000000),
([l6,k6,c8,c7,c6,b0,c0,a0],0x10000000000000000000000000000),
([r6,k5,c8,c7,c6,b0,c0,a0],0x10000000000000000000000000000),
([k6,k5,c8,c7,c6,b0,c0,a0],0x100000000001a000000000000000000),
([k6,c8,c7,c6,i9,b0,c0,a0],0x10000000000000000000000000000),
([k5,c8,c7,c6,b0,e7,c0,a0],0x10000000000000000000000000000),
([v9,c8,c7,c6,b0,c0,j9,a0],0x10000000000000000000000000000),
([k6,c8,c7,c6,b0,c0,j9,a0],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,I4,j9,a0],0x100000000000000000002e000000000),
([k6,c8,c7,c6,b0,c0,r0,a0],0x10000000000000000000000000000),
([l6,c8,c7,c6,b0,c0,a0,i6],0x10000000000000000000000000000),
([K3,c8,c7,c6,b0,c0,a0,i6],0x100000000000000006f000000000000),
([k5,c8,c7,c6,b0,c0,a0,i6],0x100000000000000040000000000000),
([A0,c8,c7,c6,b0,c0,a0,i6],0x100000000000000001f000000000000),
([c8,c7,A1,c6,b0,c0,a0,i6],0x100000000000000000000040000000),
([c8,c7,c6,i9,b0,c0,a0,i6],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,j9,a0,i6],0x100000000000000000000000005e000),
([c8,c7,c6,b0,c0,r0,a0,i6],0x100000000000000000000000006a000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D6 : List StD := ([
([A4,c8,c7,b0,a0],0x10000000000),
([l6,c8,c7,k0,c0,a0],0x100000004b00000000),
([c8,c7,c6,M1,c0,a0],0x1000000000000000),
([L3,c7,c6,b0,c0,a0],0x1000000000000000),
([L4,c7,c6,b0,c0,a0],0x1000000000000000),
([L1,c7,c6,b0,c0,a0],0x1000000000000000),
([c7,c6,L2,b0,c0,a0],0x1000000000000000),
([j1,c6,s8,b0,c0,a0],0x1000000000000000),
([c7,c6,b0,c0,L5,a0],0x1000000000000000),
([v7,c7,c6,b0,j2,a0],0x1000000000000000),
([z3,c7,c6,c0,j2,a0],0x1000000000000000),
([c7,c6,b0,c0,j2,a0],0x1000000000000000),
([c7,c6,b0,c0,M2,a0],0x1000000000000000),
([c7,c6,b0,c0,M7,a0],0x1000000000000000),
([c8,c6,k0,c0,j9,a0],0x1000000000004a0000),
([c7,c6,b0,j2,j9,a0],0x1000000000000000),
([r6,k6,k5,c8,c7,c6,b0],0x1000000000000000000000),
([v8,k6,c8,c7,c6,b0,a0],0x1000000000000000000000),
([z9,k5,c8,c7,c6,c0,a0],0x1000000000000000000000),
([A2,c8,c7,c6,k0,c0,a0],0x10000000000000000000005),
([L7,c8,c7,c6,k0,c0,a0],0x1000000000000000000000),
([k6,c8,c7,c6,k0,c0,a0],0x10000000000000000000005),
([A3,c8,c7,c6,k0,c0,a0],0x1000000000000000000000),
([c8,c7,c6,L8,k0,c0,a0],0x1000000000000000000000),
([A5,c8,c7,c6,l7,c0,a0],0x100000000000004d000000003),
([k6,c8,c7,c6,l7,c0,a0],0x10000000000000000000003),
([A6,c8,c7,c6,l7,c0,a0],0x10000000000000000000003),
([c8,c7,c6,M4,l7,c0,a0],0x10000000000000000000300),
([M8,c8,c7,c6,b0,c0,a0],0x1000000000000000000000),
([A7,c8,c7,c6,b0,c0,a0],0x1000000000000000000000),
([w0,c7,A1,c6,b0,c0,a0],0x1000000000000000000000),
([c8,c6,M3,s8,b0,c0,a0],0x1000000000000000000000),
([A7,c8,c6,t0,b0,c0,a0],0x1000000000000000000000),
([v9,c8,c6,i9,b0,c0,a0],0x1000000000000000000000),
([z5,c8,c6,i9,b0,c0,a0],0x1000000000000000000000),
([c8,c7,c6,M0,b0,c0,a0],0x1000000000000000000000),
([c8,c6,M6,t0,b0,c0,a0],0x1000000000000000000000),
([k5,c7,c6,b0,c0,z2,a0],0x1000000000000000000000),
([L0,c7,c6,b0,c0,j2,a0],0x1000000000000000000000),
([l6,c7,c6,b0,c0,j2,a0],0x1000000000000000000000),
([k5,c7,c6,b0,c0,j2,a0],0x100000000000000000049000),
([K8,c7,c6,b0,c0,j2,a0],0x1000000000000000000000),
([c7,K9,c6,b0,c0,j2,a0],0x1000000000000000000000),
([c7,c6,b0,c0,j2,j9,a0],0x1000000000000000000000),
([c7,c6,b0,c0,j2,K7,a0],0x1000000000000000000000),
([c8,c7,c6,k0,c0,L6,a0],0x1000000000000000000000),
([v8,c8,c6,b0,c0,a0,d3],0x1000000000000000000000),
([c8,c7,c6,k0,c0,a0,L9],0x10000000000000000500000),
([c8,c7,c6,l7,c0,a0,M5],0x1000000000000000030004c00),
([c8,c7,c6,k0,c0,a0,i6],0x10000000000000000500000),
([c8,c7,c6,l7,c0,a0,i6],0x10000000000000000300000),
([c8,c6,M9,b0,c0,a0,i6],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D5 : List StD := ([
([A5,A6,c8,c7,c6,c0],0x1000000000000000),
([A2,A3,c8,c7,c6,c0],0x1000000000000000),
([N1,c8,c7,c6,k0,a0],0x1000000000000000),
([N5,c8,c7,c6,l7,a0],0x1000000000000000),
([N2,A4,c8,c7,b0,a0],0x1000000000000000),
([N4,c8,c6,l7,c0,a0],0x1000000000000000),
([c8,c6,l7,N3,c0,a0],0x1000000000000000),
([c6,N0,b0,c0,j2,a0],0x100000000000004800)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D4 : List StD := []
theorem b8_I4 : LevelN true b8_T 4 b8_D4 := by intro s h; cases h
theorem b8_C5x0:lv true b8_T b8_t 4 b8_D4 b8_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I5 : LevelN true b8_T 5 b8_D5 := levelStep b8_B b8_W b8_I4 (chunks 24 b8_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C5x0
  ))
theorem b8_C6x0:lv true b8_T b8_t 5 b8_D5 b8_D6 0:=lF (by decide +kernel)
theorem b8_C6x1:lv true b8_T b8_t 5 b8_D5 b8_D6 1:=lF (by decide +kernel)
theorem b8_C6x2:lv true b8_T b8_t 5 b8_D5 b8_D6 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I6 : LevelN true b8_T 6 b8_D6 := levelStep b8_B b8_W b8_I5 (chunks 24 b8_D6 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C6x0
  · exact b8_C6x1
  · exact b8_C6x2
  ))
theorem b8_C7x0:lv true b8_T b8_t 6 b8_D6 b8_D7 0:=lF (by decide +kernel)
theorem b8_C7x1:lv true b8_T b8_t 6 b8_D6 b8_D7 1:=lF (by decide +kernel)
theorem b8_C7x2:lv true b8_T b8_t 6 b8_D6 b8_D7 2:=lF (by decide +kernel)
theorem b8_C7x3:lv true b8_T b8_t 6 b8_D6 b8_D7 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I7 : LevelN true b8_T 7 b8_D7 := levelStep b8_B b8_W b8_I6 (chunks 24 b8_D7 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C7x0
  · exact b8_C7x1
  · exact b8_C7x2
  · exact b8_C7x3
  ))
theorem b8_C8x0:lv true b8_T b8_t 7 b8_D7 b8_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I8 : LevelN true b8_T 8 b8_D8 := levelStep b8_B b8_W b8_I7 (chunks 24 b8_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C8x0
  ))
theorem b8_C9x0:lv true b8_T b8_t 8 b8_D8 b8_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I9 : LevelN true b8_T 9 b8_D9 := levelStep b8_B b8_W b8_I8 (chunks 24 b8_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C9x0
  ))
theorem b8_L : LowN true b8_R b8_T 10 := lowSearch b8_B b8_I9 (by decide +kernel)
def b9_T : Nat := 0xffffffffff80cc80fff00000f0000000
def b9_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b9_E : List (Nat × Nat × Nat) := [(0,70,71),(1,69,71),(2,24,28),(3,20,28),(4,12,28),(5,20,52),(6,7,71)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=1) b9_B b8_B b8_L (by decide +kernel)
def b9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0xfffff0f80cc80000000000000000000000000000000000000000000000000007f337f0000cc800ff0000000000000000000000000000000000000000000000000007f33000000fff00000f000000000000000000000000000000000000000000000007f004c000ff00000f000000000000000000000000000000000000000000000000780048000f00000f000000000000000000000000000000000000000000000000180cc8000300000300000000000000000000000000000000000000000000000008044800010000010000000))
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := []
def b9_P : List Nat := [0]
noncomputable def b9_D10 : List StD := ([
([c8,c7,c6,b0,c0,a0,c5],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D9 : List StD := []
theorem b9_I9 : LevelN true b9_T 9 b9_D9 := by intro s h; cases h
theorem b9_C10x0:lv true b9_T b9_t 9 b9_D9 b9_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I10 : LevelN true b9_T 10 b9_D10 := levelStep b9_B b9_W b9_I9 (chunks 24 b9_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C10x0
  ))
theorem b9_L : LowN true b9_R b9_T 11 := lowSearch b9_B b9_I10 (by decide +kernel)
def b10_T : Nat := 0xfef0c800fef0c800fef0c800fef0c800
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,4,20)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xcccccccc,5,[0, 2, 4, 3]) := mkSlice (w:=2) b10_B b7_B b7_L (by decide +kernel)
theorem b10_S1 : SliceN true b10_R b10_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b10_B b0_B b0_L (by decide +kernel)
theorem b10_S2 : SliceN true b10_R b10_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) b10_B b0_B b0_L (by decide +kernel)
def b10_Z : List SliceD := [(0xcccccccc,5,[0, 2, 4, 3]),(0x44444444,4,[2, 3, 4]),(0xf000f00,4,[0, 1, 4])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,b10_S1,b10_S2,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x36f0000036f0000036f0000036f00000000000000000000000000000000000000e30c8000e30c8000e30c8000e30c8000000000000000000000000000000000010f0480010f0480010f0480010f04800000000000000000000000000000000000430c8000430c8000430c8000430c8000000000000000000000000000000000002104800021048000210480002104800))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := []
def b10_P : List Nat := [1,0,2]
noncomputable def b10_D6 : List StD := ([
([c8,c7,c6,b0,c0],0x101010102010203010102)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D5 : List StD := []
theorem b10_I5 : LevelN true b10_T 5 b10_D5 := by intro s h; cases h
theorem b10_C6x0:lv true b10_T b10_t 5 b10_D5 b10_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I6 : LevelN true b10_T 6 b10_D6 := levelStep b10_B b10_W b10_I5 (chunks 24 b10_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C6x0
  ))
theorem b10_L : LowN true b10_R b10_T 7 := lowSearch b10_B b10_I6 (by decide +kernel)
def b11_T : Nat := 0xfefafc00fefafc00fefafc00fefafc00
def b11_R : List Nat := [0, 1, 2, 3, 4]
def b11_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
def b11_Z : List SliceD := []
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  intro s h; cases h
def b11_C : List (Nat × List (Nat × Nat × Nat)) := []
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x2fa000002fa000002fa000002fa0000000000000000000000000000000000000402fc000402fc000402fc000402fc000000000000000000000000000000000010503c0010503c0010503c0010503c000000000000000000000000000000000004100c0004100c0004100c0004100c0000000000000000000000000000000000020a0400020a0400020a0400020a0400))
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := []
def b11_P : List Nat := []
noncomputable def b11_D4 : List StD := ([
([c8,c7,c6,b0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D3 : List StD := []
theorem b11_I3 : LevelN true b11_T 3 b11_D3 := by intro s h; cases h
theorem b11_C4x0:lv true b11_T b11_t 3 b11_D3 b11_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I4 : LevelN true b11_T 4 b11_D4 := levelStep b11_B b11_W b11_I3 (chunks 24 b11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C4x0
  ))
theorem b11_L : LowN true b11_R b11_T 5 := lowSearch b11_B b11_I4 (by decide +kernel)
def b12_T : Nat := 0xfff8fff0ffc80000fff8fff0ffc80000
def b12_R : List Nat := [0, 1, 2, 3, 4, 5]
def b12_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,18,22),(3,16,24),(4,3,19),(5,4,36)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 5, 4]) := mkSlice (w:=1) b12_B b11_B b11_L (by decide +kernel)
theorem b12_S1 : SliceN true b12_R b12_T (0x1111111111111111,4,[2, 4, 3, 5]) := mkSlice (w:=0) b12_B b5_B b5_L (by decide +kernel)
theorem b12_S2 : SliceN true b12_R b12_T (0xc0c0c0c0c0c0c0c,4,[0, 5, 3, 4]) := mkSlice (w:=2) b12_B b5_B b5_L (by decide +kernel)
theorem b12_S3 : SliceN true b12_R b12_T (0xcc00cc00cc00cc,4,[0, 5, 2, 4]) := mkSlice (w:=2) b12_B b5_B b5_L (by decide +kernel)
def b12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 5, 4]),(0x1111111111111111,4,[2, 4, 3, 5]),(0xc0c0c0c0c0c0c0c,4,[0, 5, 3, 4]),(0xcc00cc00cc00cc,4,[0, 5, 2, 4])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,b12_S1,b12_S2,b12_S3,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x30fff0000000000030fff0000000000000000000000000000000000000000000080030ffc8000000080030ffc800000000000000000000000000000000000007000f0037c8000007000f0037c8000000000000000000000000000000000000007000f003480000007000f003480000000000000000000000000000000000000018003000c800000018003000c800000000000000000000000000000000000000080010004800000008001000480000))
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := []
def b12_P : List Nat := [0,1,2,3]
noncomputable def b12_D6 : List StD := ([
([c8,c7,c6,b0,c0,a0],0x10000003400130130002102101201)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D5 : List StD := []
theorem b12_I5 : LevelN true b12_T 5 b12_D5 := by intro s h; cases h
theorem b12_C6x0:lv true b12_T b12_t 5 b12_D5 b12_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I6 : LevelN true b12_T 6 b12_D6 := levelStep b12_B b12_W b12_I5 (chunks 24 b12_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C6x0
  ))
theorem b12_L : LowN true b12_R b12_T 7 := lowSearch b12_B b12_I6 (by decide +kernel)
def b13_T : Nat := 0xffccf00080800000ffccf00080800000
def b13_R : List Nat := [0, 1, 2, 3, 4, 5]
def b13_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,36,44),(4,7,23),(5,12,44)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0x5555555500000000,4,[1, 2, 3, 4]) := mkSlice (w:=32) b13_B b5_B b5_L (by decide +kernel)
theorem b13_S1 : SliceN true b13_R b13_T (0x8888888888888888,5,[3, 2, 5, 4]) := mkSlice (w:=3) b13_B b6_B b6_L (by decide +kernel)
theorem b13_S2 : SliceN true b13_R b13_T (0xaa00aa00aa00aa00,5,[1, 2, 4, 5]) := mkSlice (w:=9) b13_B b6_B b6_L (by decide +kernel)
theorem b13_S3 : SliceN true b13_R b13_T (0xcc00cc00cc00cc00,5,[0, 2, 4, 5]) := mkSlice (w:=10) b13_B b6_B b6_L (by decide +kernel)
theorem b13_S4 : SliceN true b13_R b13_T (0xf0f00000f0f00000,4,[0, 3, 5, 1]) := mkSlice (w:=20) b13_B b5_B b5_L (by decide +kernel)
def b13_Z : List SliceD := [(0x5555555500000000,4,[1, 2, 3, 4]),(0x8888888888888888,5,[3, 2, 5, 4]),(0xaa00aa00aa00aa00,5,[1, 2, 4, 5]),(0xcc00cc00cc00cc00,5,[0, 2, 4, 5]),(0xf0f00000f0f00000,4,[0, 3, 5, 1])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,b13_S1,b13_S2,b13_S3,b13_S4,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(4,[]),(2,[]),(3,[]),(2,[(0,0,2)])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,14)],0xc3ccd00080800000c3ccd00080800000000000000000000000000000000000007f4cf000000000007f4cf00000000000000000000000000000000000000000000fcc7000808000000fcc70008080000000000000000000000000000000000000330cf00000800000330cf00000800000000000000000000000000000000000000300f000808000000300f000808000000000000000000000000000000000000000cc30008080000000cc3000808000000000000000000000000000000000000000441000808000000044100080800000))
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := [0,1,2,3,4,5,433]
def b13_P : List Nat := []
noncomputable def b13_D7 : List StD := ([
([c8,c7,c6,b0,c0,a0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D6 : List StD := ([
([c8,c7,c6,f2,c0,a0],0x1000000000000000),
([c8,n5,c6,b0,c0,a0],0x1000000000000000),
([A8,c7,c6,b0,c0,a0],0x1000000000000000),
([d2,c7,c6,b0,c0,a0],0x1000000000000000),
([N6,c7,c6,b0,c0,a0],0x1000000000000000),
([c8,c7,n4,c6,b0,c0,a0],0x1000000000000000000000),
([c8,c7,c6,b0,e7,c0,a0],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D5 : List StD := ([
([c8,c7,c6,f2,e7,c0],0x1000000000000000),
([N9,c8,n5,c6,c0,a0],0x1000000000000000),
([c8,n5,c6,b0,e7,a0],0x1000000000000000),
([z8,c8,c7,b0,c0,a0],0x1000000000000000),
([O0,c8,c6,f2,c0,a0],0x1000000000000000),
([c8,n5,c6,f2,c0,a0],0x1000000000000000),
([A8,n5,c6,b0,c0,a0],0x1000000000000000),
([N8,n5,c6,b0,c0,a0],0x1000000000000000),
([c7,N7,c6,b0,c0,a0],0x1000000000000000),
([c7,c6,b0,A9,c0,a0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D4 : List StD := ([
([c8,n5,c6,f2,e7],0x10000000000),
([n5,c6,b0,A9,a0],0x10000000000),
([O1,c7,b0,c0,a0],0x10000000000),
([c8,c6,O2,c0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D3 : List StD := []
theorem b13_I3 : LevelN true b13_T 3 b13_D3 := by intro s h; cases h
theorem b13_C4x0:lv true b13_T b13_t 3 b13_D3 b13_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I4 : LevelN true b13_T 4 b13_D4 := levelStep b13_B b13_W b13_I3 (chunks 24 b13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C4x0
  ))
theorem b13_C5x0:lv true b13_T b13_t 4 b13_D4 b13_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I5 : LevelN true b13_T 5 b13_D5 := levelStep b13_B b13_W b13_I4 (chunks 24 b13_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C5x0
  ))
theorem b13_C6x0:lv true b13_T b13_t 5 b13_D5 b13_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I6 : LevelN true b13_T 6 b13_D6 := levelStep b13_B b13_W b13_I5 (chunks 24 b13_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C6x0
  ))
theorem b13_C7x0:lv true b13_T b13_t 6 b13_D6 b13_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I7 : LevelN true b13_T 7 b13_D7 := levelStep b13_B b13_W b13_I6 (chunks 24 b13_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C7x0
  ))
theorem b13_L : LowN true b13_R b13_T 8 := lowSearch b13_B b13_I7 (by decide +kernel)
def b14_T : Nat := 0xe800e800e800e800e800e800e800e800
def b14_R : List Nat := [0, 1, 2, 3]
def b14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0xff00,4,[0, 1, 2]) := mkSlice (w:=8) b14_B b0_B b0_L (by decide +kernel)
def b14_Z : List SliceD := [(0xff00,4,[0, 1, 2])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0xe800e800e800e800e800e800e800e800000000000000000000000000000000006800680068006800680068006800680000000000000000000000000000000000480048004800480048004800480048000000000000000000000000000000000028002800280028002800280028002800))
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := []
def b14_P : List Nat := [0]
noncomputable def b14_D4 : List StD := ([
([c8,c7,c6,b0],0x1010100100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
def b14_D3 : List StD := []
theorem b14_I3 : LevelN true b14_T 3 b14_D3 := by intro s h; cases h
theorem b14_C4x0:lv true b14_T b14_t 3 b14_D3 b14_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I4 : LevelN true b14_T 4 b14_D4 := levelStep b14_B b14_W b14_I3 (chunks 24 b14_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C4x0
  ))
theorem b14_L : LowN true b14_R b14_T 5 := lowSearch b14_B b14_I4 (by decide +kernel)
def b15_T : Nat := 0xffa0c000ffa0c000ffa0c000ffa0c000
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b15_B b6_B b6_L (by decide +kernel)
def b15_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fa000003fa000003fa000003fa00000000000000000000000000000000000005f20c0005f20c0005f20c0005f20c0000000000000000000000000000000000005a0c00005a0c00005a0c00005a0c000000000000000000000000000000000000120c0000120c0000120c0000120c0000000000000000000000000000000000000a0400000a0400000a0400000a04000))
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := []
def b15_P : List Nat := [0]
noncomputable def b15_D5 : List StD := ([
([c8,c7,c6,b0,c0],0x10000101010101010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
def b15_D4 : List StD := []
theorem b15_I4 : LevelN true b15_T 4 b15_D4 := by intro s h; cases h
theorem b15_C5x0:lv true b15_T b15_t 4 b15_D4 b15_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I5 : LevelN true b15_T 5 b15_D5 := levelStep b15_B b15_W b15_I4 (chunks 24 b15_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C5x0
  ))
theorem b15_L : LowN true b15_R b15_T 6 := lowSearch b15_B b15_I5 (by decide +kernel)
def b16_T : Nat := 0xfffffac0fffffac0fffffac0fffffac0
def b16_R : List Nat := [0, 1, 2, 3, 4]
def b16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
def b16_Z : List SliceD := []
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  intro s h; cases h
def b16_C : List (Nat × List (Nat × Nat × Nat)) := []
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x53f0000053f0000053f0000053f00000000000000000000000000000000000000053a0000053a0000053a0000053a0000000000000000000000000000000000000052c0000052c0000052c0000052c000000000000000000000000000000000000010c0000010c0000010c0000010c00000000000000000000000000000000000000a4000000a4000000a4000000a40))
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_d : List Nat := []
def b16_P : List Nat := []
noncomputable def b16_D4 : List StD := ([
([c8,c7,c6,b0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
def b16_D3 : List StD := []
theorem b16_I3 : LevelN true b16_T 3 b16_D3 := by intro s h; cases h
theorem b16_C4x0:lv true b16_T b16_t 3 b16_D3 b16_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I4 : LevelN true b16_T 4 b16_D4 := levelStep b16_B b16_W b16_I3 (chunks 24 b16_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C4x0
  ))
theorem b16_L : LowN true b16_R b16_T 5 := lowSearch b16_B b16_I4 (by decide +kernel)
def b17_T : Nat := 0xffffffffff80cc80fff00000f0000000
def b17_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b17_E : List (Nat × Nat × Nat) := [(0,70,71),(1,69,71),(2,24,28),(3,20,28),(4,12,28),(5,20,52),(6,7,71)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN false b17_R b17_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=1) b17_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b17_S1 : SliceN false b17_R b17_T (0x11111111111111111111111111111111,7,[2, 3, 6, 4, 5]) := mkSlice (w:=0) b17_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b17_S2 : SliceN false b17_R b17_T (0x5050505050505050505050505050505,7,[1, 4, 3, 5, 6]) := mkSlice (w:=0) b17_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b17_S3 : SliceN false b17_R b17_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0, 1, 3, 5, 6, 4]) := mkSlice (w:=4) b17_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b17_S4 : SliceN false b17_R b17_T (0xffffffff00000000ffffffff,8,[0, 1, 2, 4, 6, 3]) := mkSlice (w:=0) b17_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b17_S5 : SliceN false b17_R b17_T (0x1111111111111111,5,[2, 3, 5, 4]) := mkSlice (w:=0) b17_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b17_S6 : SliceN false b17_R b17_T (0x22222222222222222222222222222222,7,[2, 3, 6, 4, 5]) := mkSlice (w:=1) b17_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b17_S7 : SliceN false b17_R b17_T (0x88888888888888888888888888888888,8,[2, 3, 5, 4, 6]) := mkSlice (w:=3) b17_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b17_S8 : SliceN false b17_R b17_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,7,[1, 4, 3, 5, 6]) := mkSlice (w:=1) b17_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b17_S9 : SliceN false b17_R b17_T (0xaa00aa00aa00aa00aa00aa00aa00aa,6,[1, 4, 2, 5, 6]) := mkSlice (w:=1) b17_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b17_S10 : SliceN false b17_R b17_T (0xaaaa0000aaaa0000aaaa0000aaaa0000,8,[1, 2, 6, 3, 5]) := mkSlice (w:=17) b17_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b17_S11 : SliceN false b17_R b17_T (0x2222222222222222,5,[2, 3, 5, 4]) := mkSlice (w:=1) b17_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b17_S12 : SliceN false b17_R b17_T (0xaaaaaaaaaaaaaaaa0000000000000000,5,[2, 4, 3, 1, 5]) := mkSlice (w:=65) b17_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b17_S13 : SliceN false b17_R b17_T (0x10101010101010101010101010101010,4,[3, 6, 5, 4]) := mkSlice (w:=4) b17_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b17_S14 : SliceN false b17_R b17_T (0x4040404040404040404040404040404,5,[4, 3, 5, 6]) := mkSlice (w:=2) b17_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b17_S15 : SliceN false b17_R b17_T (0x11001100110011001100110011001100,5,[2, 5, 6, 4]) := mkSlice (w:=8) b17_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b17_S16 : SliceN false b17_R b17_T (0xcc00cc00cc00cc00cc00cc00cc00cc,6,[0, 4, 2, 5, 6]) := mkSlice (w:=2) b17_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b17_S17 : SliceN false b17_R b17_T (0xcccc0000cccc0000cccc0000cccc0000,8,[0, 2, 6, 3, 5]) := mkSlice (w:=18) b17_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b17_S18 : SliceN false b17_R b17_T (0xcccccccc00000000cccccccc,6,[0, 4, 2, 3, 6]) := mkSlice (w:=2) b17_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b17_S19 : SliceN false b17_R b17_T (0x4444444444444444,5,[2, 3, 5, 4]) := mkSlice (w:=2) b17_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b17_S20 : SliceN false b17_R b17_T (0x5000500050005000500050005000500,5,[1, 4, 5, 6]) := mkSlice (w:=8) b17_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b17_S21 : SliceN false b17_R b17_T (0x1010000010100000101000001010000,4,[3, 5, 6]) := mkSlice (w:=16) b17_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b17_S22 : SliceN false b17_R b17_T (0xf0f0f0f0f0f0f0f00000000000000000,5,[0, 4, 3, 1, 5]) := mkSlice (w:=68) b17_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b17_S23 : SliceN false b17_R b17_T (0x550055000000000055005500,4,[1, 2, 4, 6]) := mkSlice (w:=8) b17_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b17_S24 : SliceN false b17_R b17_T (0x1111000011110000,4,[2, 3, 5]) := mkSlice (w:=16) b17_B b0_B (lower_down b0_L) (by decide +kernel)
def b17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6]),(0x11111111111111111111111111111111,7,[2, 3, 6, 4, 5]),(0x5050505050505050505050505050505,7,[1, 4, 3, 5, 6]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0, 1, 3, 5, 6, 4]),(0xffffffff00000000ffffffff,8,[0, 1, 2, 4, 6, 3]),(0x1111111111111111,5,[2, 3, 5, 4]),(0x22222222222222222222222222222222,7,[2, 3, 6, 4, 5]),(0x88888888888888888888888888888888,8,[2, 3, 5, 4, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,7,[1, 4, 3, 5, 6]),(0xaa00aa00aa00aa00aa00aa00aa00aa,6,[1, 4, 2, 5, 6]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,8,[1, 2, 6, 3, 5]),(0x2222222222222222,5,[2, 3, 5, 4]),(0xaaaaaaaaaaaaaaaa0000000000000000,5,[2, 4, 3, 1, 5]),(0x10101010101010101010101010101010,4,[3, 6, 5, 4]),(0x4040404040404040404040404040404,5,[4, 3, 5, 6]),(0x11001100110011001100110011001100,5,[2, 5, 6, 4]),(0xcc00cc00cc00cc00cc00cc00cc00cc,6,[0, 4, 2, 5, 6]),(0xcccc0000cccc0000cccc0000cccc0000,8,[0, 2, 6, 3, 5]),(0xcccccccc00000000cccccccc,6,[0, 4, 2, 3, 6]),(0x4444444444444444,5,[2, 3, 5, 4]),(0x5000500050005000500050005000500,5,[1, 4, 5, 6]),(0x1010000010100000101000001010000,4,[3, 5, 6]),(0xf0f0f0f0f0f0f0f00000000000000000,5,[0, 4, 3, 1, 5]),(0x550055000000000055005500,4,[1, 2, 4, 6]),(0x1111000011110000,4,[2, 3, 5])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN false b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,b17_S1,b17_S2,b17_S3,b17_S4,b17_S5,b17_S6,b17_S7,b17_S8,b17_S9,b17_S10,b17_S11,b17_S12,b17_S13,b17_S14,b17_S15,b17_S16,b17_S17,b17_S18,b17_S19,b17_S20,b17_S21,b17_S22,b17_S23,b17_S24,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(15,[]),(5,[]),(1,[]),(24,[]),(20,[]),(2,[]),(23,[]),(3,[]),(21,[]),(13,[]),(12,[]),(0,[]),(7,[]),(17,[]),(10,[]),(9,[]),(4,[]),(0,[(0,0,5)]),(8,[]),(14,[]),(0,[(1,1,2)]),(7,[(1,0,1)]),(10,[(1,1,3)]),(0,[(1,1,4)]),(7,[(1,0,2)]),(17,[(1,1,4)]),(0,[(1,1,5)]),(7,[(1,0,4)]),(17,[(1,1,2)]),(0,[(0,2,4)]),(16,[]),(17,[(0,3,4)]),(0,[(1,2,4)]),(7,[(1,1,2)]),(10,[(1,3,4)]),(0,[(0,2,5)]),(0,[(1,2,5)]),(7,[(1,1,4)]),(10,[(1,2,3)]),(11,[]),(0,[(0,4,5)]),(18,[]),(0,[(1,4,5)]),(7,[(1,2,4)]),(17,[(1,2,4)]),(17,[(0,0,1)]),(17,[(0,0,2)]),(17,[(1,1,3)]),(17,[(1,3,4)]),(7,[(0,1,4)]),(17,[(1,2,3)]),(7,[(0,2,4)]),(2,[(0,3,4)]),(4,[(0,0,2)]),(10,[(1,1,4)]),(19,[]),(7,[(0,1,2)]),(10,[(0,3,4)]),(2,[(1,3,4)]),(4,[(0,0,4)]),(10,[(1,2,4)]),(7,[(0,0,1)]),(4,[(0,2,5)]),(17,[(0,1,3)]),(3,[(1,1,3)]),(7,[(0,0,4)]),(17,[(0,1,2)]),(4,[(0,2,4)]),(20,[(1,0,2)]),(4,[(1,2,4)]),(17,[(0,2,3)]),(4,[(0,4,5)]),(4,[(0,1,4)]),(6,[]),(0,[(0,0,5),(1,4,6)]),(8,[(0,0,4)]),(0,[(0,0,5),(1,1,2)]),(20,[(0,0,3)]),(0,[(0,0,5),(1,1,4)]),(0,[(0,0,5),(1,1,5)]),(10,[(0,0,2)]),(0,[(0,0,5),(0,2,4)]),(0,[(0,0,5),(1,2,4)]),(0,[(0,0,5),(1,2,5)]),(0,[(0,0,5),(1,4,5)]),(8,[(0,1,3)]),(9,[(0,1,3)]),(8,[(0,3,4)]),(0,[(1,1,2),(0,0,6)]),(0,[(1,1,2),(1,1,4)]),(7,[(1,0,1),(1,0,2)]),(10,[(1,1,3),(1,1,4)]),(0,[(1,1,2),(1,1,5)]),(7,[(1,0,1),(1,0,4)]),(22,[]),(4,[(0,3,5)]),(0,[(1,1,2),(1,2,4)]),(10,[(1,1,3),(1,3,4)]),(0,[(1,1,2),(0,3,6)]),(0,[(1,1,2),(1,4,6)]),(10,[(1,1,3),(1,4,5)]),(0,[(1,1,2),(1,5,6)]),(10,[(1,1,3),(1,2,5)]),(4,[(0,3,4)]),(4,[(0,2,3)]),(9,[(0,1,2)]),(8,[(0,2,4)]),(8,[(0,1,2)]),(17,[(0,1,4)]),(8,[(0,1,4)]),(0,[(1,1,4),(1,1,5)]),(7,[(1,0,2),(1,0,4)]),(10,[(1,1,4),(1,1,2)]),(7,[(1,0,2),(1,1,2)]),(10,[(1,1,4),(1,3,4)]),(10,[(1,1,4),(0,3,5)]),(0,[(1,1,4),(1,5,6)]),(7,[(1,0,2),(1,4,5)]),(10,[(1,1,4),(1,2,5)]),(0,[(1,1,5),(0,0,6)]),(10,[(1,1,2)]),(0,[(1,1,5),(1,2,4)]),(10,[(1,1,2),(0,3,5)]),(0,[(1,1,5),(0,4,6)]),(10,[(0,2,4)]),(17,[(0,2,4)]),(0,[(0,2,4),(1,1,6)]),(17,[(0,3,4),(1,1,5)]),(0,[(0,2,4),(1,5,6)]),(10,[(0,3,4),(1,2,5)]),(0,[(1,2,4),(1,2,5)]),(10,[(1,3,4),(1,2,3)]),(0,[(1,2,4),(0,3,6)]),(0,[(1,2,4),(1,4,5)]),(7,[(1,1,2),(1,2,4)]),(10,[(1,3,4),(1,2,4)]),(0,[(1,2,4),(0,5,6)]),(0,[(1,2,4),(1,5,6)]),(10,[(1,3,4),(1,2,5)]),(0,[(0,2,5),(1,1,6)]),(0,[(0,2,5),(1,4,6)]),(10,[(0,2,3)]),(0,[(1,2,5),(0,0,6)]),(0,[(0,4,5),(1,1,6)]),(0,[(0,4,5),(1,2,6)]),(0,[(1,4,5),(0,0,6)]),(10,[(1,2,4),(0,3,5)]),(17,[(0,0,1),(1,3,5)]),(17,[(0,0,1),(1,4,5)]),(17,[(0,0,2),(1,4,5)]),(17,[(1,1,3),(1,1,4)]),(17,[(1,1,3),(1,1,2)]),(7,[(1,0,1),(0,3,5)]),(17,[(1,1,4),(1,1,2)]),(17,[(1,1,4),(1,2,5)]),(7,[(1,1,2),(0,3,5)]),(7,[(0,1,4),(1,0,5)]),(7,[(0,1,4),(1,2,5)]),(7,[(0,2,4),(1,0,5)]),(4,[(0,0,2),(0,1,4)]),(4,[(0,0,2),(0,2,3)]),(4,[(0,0,2),(1,2,4)]),(17,[(0,0,1),(0,2,5)]),(17,[(0,0,1),(1,1,3)]),(16,[(0,0,2)]),(17,[(0,0,1),(1,1,4)]),(17,[(0,0,1),(1,1,2)]),(17,[(0,0,1),(1,3,4)]),(17,[(0,0,1),(1,2,3)]),(17,[(0,0,1),(1,2,4)]),(15,[(1,0,2)]),(10,[(0,3,4),(1,1,5)]),(2,[(1,3,4),(0,1,5)]),(10,[(1,2,3),(1,0,4)]),(17,[(0,0,2),(1,3,5)]),(10,[(1,2,3),(1,3,4)]),(10,[(1,2,3),(1,4,5)]),(4,[(0,0,4),(0,1,4)]),(10,[(1,2,4),(1,3,4)]),(17,[(0,0,2),(1,1,3)]),(16,[(0,0,4)]),(17,[(0,0,2),(1,1,4)]),(17,[(0,0,2),(1,1,2)]),(17,[(0,0,2),(1,3,4)]),(17,[(0,0,2),(1,2,3)]),(17,[(0,0,2),(1,2,4)]),(7,[(1,1,2),(1,0,2)]),(7,[(1,1,2),(1,4,5)]),(8,[(1,0,3)]),(17,[(0,1,3),(1,4,5)]),(17,[(0,1,3),(1,2,5)]),(17,[(1,1,3),(0,0,5)]),(17,[(1,1,3),(1,3,4)]),(16,[(0,1,2)]),(17,[(1,1,3),(1,4,5)]),(17,[(1,1,3),(1,2,5)]),(17,[(1,1,4),(0,0,5)]),(17,[(1,1,4),(1,3,4)]),(17,[(0,1,2),(1,3,5)]),(17,[(0,1,2),(1,4,5)]),(17,[(1,1,2),(0,0,5)]),(3,[(1,1,3),(0,4,6)]),(4,[(1,2,4),(0,1,4)]),(4,[(1,2,4),(0,1,6)]),(17,[(1,3,4),(1,2,3)]),(16,[(0,1,3)]),(17,[(1,3,4),(1,2,4)]),(17,[(1,3,4),(1,2,5)]),(17,[(0,2,3),(1,1,5)]),(4,[(0,4,5),(1,2,6)]),(17,[(0,2,3),(1,4,5)]),(4,[(0,4,5),(0,1,4)]),(17,[(1,2,3),(0,0,5)]),(17,[(1,2,4),(0,0,5)]),(4,[(0,1,4),(0,0,6)]),(10,[(0,0,2),(0,3,4)]),(6,[(0,1,3)]),(4,[(0,1,4),(1,3,6)]),(0,[(0,0,5),(1,4,6),(0,2,7)]),(6,[(0,3,4)]),(8,[(0,0,4),(1,3,5)]),(0,[(0,0,5),(1,4,6),(1,1,2)]),(20,[(0,0,3),(1,2,4)]),(0,[(0,0,5),(1,4,6),(1,1,4)]),(0,[(0,0,5),(1,4,6),(1,1,7)]),(0,[(0,0,5),(1,4,6),(1,1,5)]),(10,[(0,0,2),(1,4,5)]),(4,[(0,1,4),(0,3,5)]),(0,[(0,0,5),(1,4,6),(1,2,4)]),(17,[(1,2,4),(1,3,4)]),(0,[(0,0,5),(1,4,6),(1,2,7)]),(17,[(1,2,4),(1,3,5)]),(0,[(0,0,5),(1,4,6),(1,2,5)]),(15,[(1,0,1)]),(10,[(0,0,2),(1,1,3)]),(0,[(0,0,5),(1,1,2),(0,3,7)]),(4,[(0,1,4),(1,2,4)]),(10,[(0,0,2),(1,1,4)]),(10,[(0,0,2),(1,1,2)]),(10,[(0,0,2),(1,3,5)]),(10,[(0,0,2),(1,3,4)]),(17,[(0,3,4),(1,2,5)]),(0,[(0,0,5),(0,2,4),(1,6,7)]),(0,[(0,0,5),(0,2,4),(1,1,7)]),(0,[(0,0,5),(1,2,4),(0,3,7)]),(10,[(0,0,2),(1,2,3)]),(4,[(0,1,4),(0,4,5)]),(10,[(0,0,2),(1,2,4)]),(10,[(1,1,3),(0,0,5)]),(0,[(1,1,2),(0,0,6),(0,3,6)]),(10,[(1,1,3),(1,1,4),(1,3,4)]),(3,[(1,2,3)]),(0,[(1,1,2),(1,1,4),(0,3,6)]),(0,[(1,1,2),(1,1,5),(1,2,4)]),(10,[(1,1,3),(1,1,2)]),(0,[(1,1,2),(1,2,4),(0,3,6)]),(0,[(1,1,2),(0,3,6),(1,4,7)]),(0,[(1,1,2),(0,3,6),(1,5,7)]),(0,[(1,1,2),(1,4,6),(0,3,7)]),(0,[(1,1,2),(1,5,6),(0,3,7)]),(17,[(1,1,2),(1,1,4)]),(17,[(1,1,2),(1,2,4)]),(17,[(0,1,4),(1,3,5)]),(4,[(1,2,4),(0,3,6)]),(10,[(1,1,4),(1,3,4),(0,3,5)]),(0,[(1,1,4),(1,2,4),(0,3,7)]),(4,[(1,2,4),(0,5,6)]),(10,[(1,1,4),(1,2,5),(0,3,6)]),(0,[(1,1,4),(1,5,6),(0,3,7)]),(0,[(1,1,5),(0,0,6),(1,4,7)]),(10,[(1,1,2),(0,0,5)]),(0,[(1,1,5),(0,0,6),(0,4,6)]),(17,[(1,1,2),(1,2,3)]),(0,[(1,1,5),(1,2,4),(0,3,7)]),(0,[(1,1,5),(1,2,4),(0,6,7)]),(10,[(1,1,2),(0,3,5),(1,4,6)]),(17,[(1,1,2),(1,4,5)]),(10,[(1,1,2),(1,4,5)]),(17,[(1,2,3),(1,3,4)]),(17,[(1,2,3),(1,2,4)]),(11,[(0,1,3)]),(4,[(0,3,5),(0,4,5)]),(10,[(0,2,4),(1,1,5)]),(17,[(0,2,4),(1,1,5)]),(10,[(0,2,4),(1,3,5)]),(17,[(0,2,4),(1,3,5)]),(4,[(0,3,5),(0,1,4)]),(20,[(1,0,1)]),(18,[(0,1,3)]),(0,[(1,2,4),(0,3,6),(0,5,6)]),(0,[(1,2,4),(0,3,6),(1,1,7)]),(0,[(1,2,4),(0,3,6),(0,5,7)]),(0,[(1,2,4),(0,3,6),(1,5,7)]),(0,[(1,2,4),(0,3,6),(1,4,5)]),(2,[(1,3,4),(0,2,5)]),(10,[(1,3,4),(1,2,4),(0,3,6)]),(0,[(1,2,4),(0,5,6),(1,1,7)]),(0,[(1,2,4),(1,5,6),(0,3,7)]),(10,[(0,2,3),(1,1,5)]),(0,[(0,2,5),(1,1,6),(0,4,7)]),(10,[(0,2,3),(1,4,5)]),(10,[(1,2,3),(0,0,5)]),(17,[(1,2,3),(1,4,5)]),(10,[(1,2,4),(0,0,5)]),(10,[(1,2,4),(0,3,5),(1,1,6)]),(17,[(0,0,1),(0,3,4),(1,1,6)]),(7,[(1,0,2),(1,4,5),(0,3,6)]),(17,[(0,3,4),(1,1,5),(0,0,6)]),(17,[(0,0,1),(1,3,5),(1,1,2)]),(7,[(1,0,1),(1,1,2)]),(17,[(0,0,1),(1,3,5),(1,3,4)]),(17,[(0,0,1),(1,3,5),(1,4,6)]),(17,[(0,0,1),(1,4,5),(1,1,2)]),(17,[(0,0,1),(1,4,5),(1,3,4)]),(17,[(0,0,1),(1,4,5),(1,2,4)]),(4,[(0,0,2),(1,2,4),(0,3,7)]),(17,[(0,0,1),(1,4,5),(1,3,6)]),(17,[(0,0,1),(0,2,5),(1,3,6)]),(17,[(0,0,1),(0,2,5),(1,4,6)]),(4,[(0,0,2),(1,2,4),(0,1,4)]),(17,[(0,0,1),(1,1,2),(1,2,4)]),(17,[(0,0,1),(1,1,2),(1,3,5)]),(17,[(0,0,1),(1,1,2),(1,2,3)]),(4,[(0,0,2),(1,2,4),(0,5,7)]),(17,[(0,0,1),(1,3,4),(1,5,6)]),(7,[(1,1,4),(1,1,2)]),(17,[(0,0,2),(1,4,5),(1,3,4)]),(17,[(0,0,2),(1,4,5),(1,3,6)]),(17,[(0,0,2),(1,3,5),(1,3,4)]),(17,[(0,0,2),(1,3,4),(1,5,6)]),(7,[(0,0,1),(1,2,5)]),(7,[(0,0,1),(1,4,5)]),(17,[(1,1,3),(1,1,4),(1,3,4)]),(3,[(1,1,3),(1,2,3)]),(17,[(1,1,4),(0,0,5),(1,3,6)]),(17,[(1,3,4),(0,0,2)]),(4,[(0,4,5),(1,2,6),(0,1,4)]),(4,[(0,1,4),(0,0,6),(1,3,6)]),(10,[(0,0,2),(0,3,4),(1,5,6)]),(10,[(0,0,2),(0,3,4),(1,1,6)]),(0,[(0,0,5),(1,4,6),(0,2,7),(1,1,8)]),(0,[(0,0,5),(1,4,6),(1,1,2),(0,3,8)]),(0,[(0,0,5),(1,4,6),(1,1,2),(0,7,8)]),(10,[(0,0,2),(1,4,5),(1,3,4)]),(10,[(0,0,2),(1,4,5),(1,3,6)]),(0,[(0,0,5),(1,4,6),(1,2,4),(0,3,8)]),(0,[(0,0,5),(1,4,6),(1,2,4),(0,2,7)]),(0,[(0,0,5),(1,4,6),(1,2,7),(0,3,8)]),(15,[(0,0,3)]),(20,[(0,0,3),(1,1,4)]),(4,[(0,1,4),(1,2,4),(0,5,7)]),(4,[(0,1,4),(1,2,4),(0,3,7)]),(10,[(0,0,2),(1,3,5),(1,3,4)]),(4,[(0,1,4),(0,3,5),(1,6,7)]),(4,[(0,1,4),(0,0,2)]),(10,[(0,0,2),(1,3,4),(1,5,6)]),(0,[(0,0,5),(1,2,4),(0,3,7),(1,6,8)]),(4,[(0,1,4),(0,4,5),(1,2,7)]),(6,[(0,0,3)]),(0,[(1,1,2),(1,1,5),(1,2,4),(0,7,8)]),(10,[(1,1,3),(1,1,2),(0,3,6),(1,4,7)]),(8,[(0,2,4),(0,1,2)]),(4,[(0,4,5),(0,3,5)]),(8,[(0,1,2),(1,0,5)]),(8,[(0,1,2),(0,2,4)]),(17,[(1,1,2),(0,0,5),(1,3,6)]),(0,[(1,1,5),(0,0,6),(1,4,7),(0,4,6)]),(17,[(1,2,4),(0,0,5),(1,3,6)]),(0,[(1,2,4),(0,3,6),(0,5,6),(1,1,8)]),(7,[(1,1,2),(0,3,5),(1,4,6)]),(0,[(1,2,4),(0,3,6),(0,5,7),(1,1,8)]),(10,[(1,3,4),(1,2,4),(0,3,6),(1,1,7)]),(9,[(0,0,2),(0,1,2)]),(4,[(1,2,4),(0,1,4),(0,5,6)]),(4,[(0,3,5),(0,1,4),(1,6,7)]),(4,[(0,3,5),(0,1,4),(0,4,5)]),(8,[(0,0,4),(0,1,2),(1,5,6)]),(0,[(0,0,5),(1,2,4),(0,3,7),(1,6,8),(0,1,9)]),(4,[(0,0,2),(1,2,4),(0,1,4),(0,5,7)])]
def b17_t : Tabs := (b17_C.map (mkCut false b17_Z),[(74,77),(52,23),(96,83)],[(52,77,47,28,85,96),(74,23,83,28,47,71),(71,51,83,52,47,96),(96,23,77,52,47,71),(52,27,51,28,23,56),(56,77,47,28,27,96),(74,85,77,71,83,28),(52,83,51,71,85,96),(96,27,77,56,47,74),(28,51,27,52,23,56),(88,23,83,28,27,71),(74,85,86,28,77,71),(74,85,83,88,77,71),(96,23,86,52,47,71),(74,51,83,56,47,96),(28,83,27,71,86,74),(88,51,83,56,27,96),(52,83,51,71,86,96),(88,47,77,28,27,96),(96,27,77,56,47,88),(88,47,77,56,27,71),(56,85,51,28,27,96),(56,83,51,74,27,96),(71,27,83,28,47,74),(96,27,77,56,51,74),(71,51,86,56,47,96),(52,27,51,28,47,56),(96,85,77,71,86,52),(56,86,51,28,27,96),(88,47,77,56,27,96),(74,51,86,56,27,96),(71,27,83,28,23,74),(52,27,23,56,47,74),(71,51,27,52,23,56),(56,86,51,74,27,96),(88,23,85,28,27,71),(56,23,51,28,27,52),(96,85,83,52,47,71),(28,47,77,56,27,71),(28,47,27,52,23,56),(52,77,51,28,85,96),(56,86,51,74,27,71),(28,47,77,56,27,52),(52,77,47,28,51,96),(88,51,23,56,27,52),(71,51,83,52,86,56),(71,27,83,28,86,56),(56,86,51,74,47,28),(88,86,27,74,77,28),(56,86,51,74,27,52),(28,51,27,52,86,56)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(57,0),(0,19),(0,24),(33,0),(19,0),(12,0),(0,5),(0,27),(34,0),(0,9),(0,49),(0,3),(49,0),(58,0),(0,10),(0,47),(0,48)],0x337f000fff800c80fff00000000000000000000000000000000000000000000099bf8007ff808480fff00000000000000000000000000000000000000000000000000001fc80cc003ff00000f00000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000380888000700000700000000000000000000000000000000000000066fe001fff800c80fff00000000000000000000000000000000000000000000000000000fe00cc001ff00000f00000000000000000000000000000000000000000000000004000030000000000000000000000000000000000000000000000000003f99bf8004c80f8700000f000000000000000000000000000000000000000000000000f804c8001f00000f000000000000000000000000000000000000000000000000048037f00000f0000000000000000000000000000000000000000000000000000073300000780000000000000000000000000000000000000000000000000000060000100000000000000000000000000000000000000000000000000007f337f000c80ff000000f000000000000000000000000000000000000000000003f99b800000fff00000f0000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000fffff0f80cc80000000000000000000000000000000000000000000000000007f337f0000cc800ff0000000000000000000000000000000000000000000000000007f33000000fff00000f000000000000000000000000000000000000000000000007f004c000ff00000f000000000000000000000000000000000000000000000000780048000f00000f000000000000000000000000000000000000000000000000180cc8000300000300000000000000000000000000000000000000000000000008044800010000010000000))
theorem b17_W : TabsP false b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_d : List Nat := [0,1,2,3,4,382,5,6,7,8,9,10,433]
def b17_P : List Nat := [384,388,15,30,16,385,383,72,387,19,393,12,55,64,95,27,396,34,43,389,386,59,14,53,37,44,21,94,404,22,13,86,24,48,155,390,60,397,395,400,54,68,28,71,39,104,77,18,38,147,62,201,47,69,25,50,161,251,41,33,164,170,399,214,11,180,103,402,105,391,156,188,58,73,120,398,239,42,205,209,75,80,171,174,152,93,111,159,157,408,177,226,26,52,394,107,411,160,216,17,45,281,240,233,227,97,166,203,23,127,65,46,98,310,74,67,405,49,85,36,308,407,150,148,220,20,349,369,154,392,100,149,61,134,132,117,263,91,31,348,222,114,208,56,167,126,183,139,420,416,193,406,403,140,425,306,207,355,113,151,206,217,412,262,57,172,118,135,337,409,138,189,410,353,197,219,40,87,143,106,145,32,29,311,421,313,169,153,236,266,218,363,175,195,210,109,88,119,131,142,298,287,319,317,426,338,339,423,315,190,191,192,202,215,343,238,288,129,63,196,200,212,213,413,102,112,269,123,284,300,51,35,136,418,419,431,312,314,168,334,286,344,430,415,90,158,92,110,176,194,401,282,285,291,296,66,70,144,280,381,374,422,424,163,326,331,332,246,211,223,340,231,356,429,361,362,370,162,179,182,184,185,198,204,229,241,254,271,277,278,289,292,293,299,133,372,323,351,432,357,305,186,307,380,417,316,318,294,178,330,333,272,427,428,336,230,345,352,354,359,364,366,275,368,165,173,181,199,379,224,225,237,242,243,244,247,248,252,256,257,414,261,265,268,270,273,274,122,276,290,302,303,304,78,79,81,84,89,115,116,124,128,141,146,378,373,375,376,377,309,320,321,322,324,325,327,328,329,335,341,342,346,347,350,358,360,365,367,371,187,221,228,232,234,235,245,249,250,253,255,258,259,260,264,267,279,283,295,297,301,76,82,83,96,99,101,108,121,125,130,137]
noncomputable def b17_D11 : List StD := ([
([c8,c7,c6,b0,c0,a0,c5],0x1003f03f0003f0003f001c01c01c3f01c01c018901890189018901890189)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
noncomputable def b17_D10 : List StD := ([
([e9,c7,c6,b0,c0,a0,c5],0x1003f03f0003f0003f001c01c01c01c01c01c01c01c01c00),
([d2,c7,c6,b0,c0,a0,c5],0x1002f02f0002f0002f001c01c01c01c01c0002f000),
([c8,d0,c6,b0,c0,a0,c5],0x1003f03f0003f0003f00003f0001cc01cc01cc01c1cc01c0),
([d6,c7,c6,b0,c0,a0,c5],0x1002f02f0002f0002f001c01c01c01c01c0002f000),
([c8,c6,b0,c0,a0,d3,c5],0x101c05003f01c03f001c0503f001c0503f001c01c01c01c01c01c),
([c8,r7,c7,c6,b0,c0,a0,c5],0x10003f0003f0000001c01c001c0002f000001c001c000),
([c8,n6,c7,c6,b0,c0,a0,c5],0x10003f00303f0000001c001c00002f000001c001c000189),
([c8,B0,c7,c6,b0,c0,a0,c5],0x10500500503f00500001c0000002f000001c001c000189),
([c8,d0,c7,c6,b0,c0,a0,c5],0x10003f0003f000001c01c01c01c01c0002f000001c001c000),
([c8,c7,k8,c6,b0,c0,a0,c5],0x100003030300000002f0001a01a00001c00680068001890),
([c8,c7,e5,c6,b0,c0,a0,c5],0x1002f02f0002f00000000001a03f00001c00680068000),
([c8,c7,n4,c6,b0,c0,a0,c5],0x1050050050005000002f0001a0500001c0050068001890),
([c8,c7,l8,c6,b0,c0,a0,c5],0x100000000000002f00001a00001c00680068000),
([c8,c7,c6,d1,b0,c0,a0,c5],0x1002f02f030302f03053000002f030303f03f02f03f03f03f02f02f02f02f02f02f03f),
([c8,c7,c6,f2,b0,c0,a0,c5],0x105029b0503050329b050052f0005029b030504050429b04051c0402ef02ef02ef02ef02ef02ef032ef),
([c8,c7,c6,f7,b0,c0,a0,c5],0x10000030300502f000003000400401c04003d8003d801893d8030),
([c8,c7,c6,b0,d9,c0,a0,c5],0x1003e03e00502f00000000003b03b03b01c0001fe01fe01fe018901fe00),
([c8,c7,c6,b0,e7,c0,a0,c5],0x10502f05050000502f0500502f05003f0502f03f03f03f02f0502f02f02f02f03f),
([c8,c7,c6,b0,g4,c0,a0,c5],0x10002f00500002f00002f00003f001c03f03f002f0018902f02f03f),
([c8,c7,c6,b0,c0,h8,a0,c5],0x10500005052f005050005050000501c5007b07b002e902e9005d2e905d0),
([c8,c7,c6,b0,c0,a0,d8,c5],0x1005006f02f056f000506f00050004901c05490496f049001dd018901dd01dd0681dd0068),
([c8,c7,c6,b0,c0,a0,d4,c5],0x1005002a02f052a0005000002a007c01c07c07c007c02ee02ee02ee02ee02ee00),
([c8,c7,c6,b0,c0,a0,c5,c9],0x1005002f05b05b00005b0000001c0280280285b0280018901bd01bd01bd01bd01bd068),
([c8,c7,c6,b0,c0,a0,c5,f4],0x1005002f0690690000000069001c0390390390039018901f801f801f801f800),
([c8,c7,c6,b0,c0,a0,c5,d5],0x1000503a03a053a000503a000503a002b02b052b02b3a02b02b019e019e019e019e019e019e019e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
noncomputable def b17_D9 : List StD := ([
([c8,c7,c6,b0,e8,a0,c5],0x1000000000006d06d06d0001e901e901e901e900),
([c8,c7,c6,b0,e4,a0,c5],0x101f001f001f0000004a04a04a004a028f028f028f028f00),
([d2,c7,e5,b0,c0,a0,c5],0x10002f0002f0000001cd000000000),
([e9,n6,c6,b0,c0,a0,c5],0x10003f00303f00000002f00001c001c00189),
([c8,k9,c6,b0,c0,a0,c5],0x10000000000000000038d0038d00),
([r8,c7,c6,b0,c0,a0,c5],0x10001cd0001cd0000001c01c00000000),
([g5,d0,c6,b0,c0,a0,c5],0x100000000000001e800000000),
([e9,d0,c6,b0,c0,a0,c5],0x10003f0003f00000002f00001c001c00),
([g5,c7,c6,b0,c0,a0,c5],0x10001e80001e80000001c01c00000000),
([d2,d0,c6,b0,c0,a0,c5],0x1000000000000000000000),
([n7,c7,c6,b0,c0,a0,c5],0x1000000000000000000000),
([j3,c7,c6,b0,c0,a0,c5],0x100000000000000000001fe00),
([k7,c7,c6,b0,c0,a0,c5],0x10003800380000000000001dd0000),
([d6,d0,c6,b0,c0,a0,c5],0x1000000000000000000000),
([c8,i7,c6,b0,c0,a0,c5],0x10000000000000000038e0038e00),
([c8,k2,c6,b0,c0,a0,c5],0x1000000000000000003980039800),
([j4,c7,c6,b0,c0,a0,c5],0x1000000000000000000000),
([j7,c7,c6,b0,c0,a0,c5],0x100000000000000000001f800),
([c8,i5,c6,b0,c0,a0,c5],0x102ed001800180000000000002ed002ed00),
([j5,c7,c6,b0,c0,a0,c5],0x1019e002e002e00000000000019e0000),
([c7,c6,b0,d7,c0,a0,c5],0x1003e03e00000000003e0003b03b03b0003b),
([c7,c6,b0,f9,c0,a0,c5],0x1006906901f8000000000690003903903900039),
([c8,c7,c6,k1,c0,a0,c5],0x10500500500050001a05000005006800),
([c8,c7,b0,f6,c0,a0,c5],0x10501de0500500305031de030405041de00402aa02aa02aa02aa02aa02aa),
([c8,c7,b0,f5,c0,a0,c5],0x100000000303030040004002ac0002ac0),
([c8,d0,c6,b0,g8,a0,c5],0x10003f0003f0003f0000000019a0019a00),
([c7,c6,b0,c0,a0,e6,c5],0x1003800590590385900038059001dd01dd0590049049049049049049),
([c7,c6,b0,c0,a0,g0,c5],0x1019e019e2e004d04d02e4d0002e04d00004d002b02b02b02b02b02b),
([c8,c6,b0,c0,a0,e0,c5],0x100003f03f0180001803f0001803f00001c001c01c),
([c8,c6,b0,c0,a0,e3,c5],0x101c018003a03a0183a0001803a0001803a001eb01eb01eb01eb019a1eb019a),
([d2,c6,b0,c0,a0,d3,c5],0x101c038001cd01c01cd01d01c03801cd01a01c03801cd01a01d01c001cd00),
([d6,c6,b0,c0,a0,d3,c5],0x101c02e001e801c01e801d01c02e01e801a01c02e01e801a001c001e8001a),
([c8,c7,b0,c0,a0,i0,c5],0x1005050005000500005007b0002eb002eb0),
([c8,c7,c6,c0,a0,m8,c5],0x1005050005000500005007b0048a048a000),
([d2,c7,b0,c0,a0,c5,c9],0x10000000000000280028000000),
([c8,c7,e5,c6,d1,b0,a0,c5],0x1018c00018d018d000000000003f03f003f00002f002f000),
([c8,c7,c6,b0,e8,d9,a0,c5],0x100003c01b0000000000000000001e900000),
([c8,c7,c6,d1,b0,e7,a0,c5],0x101f01f004801f01f04801f01f005801f01f0480485803f01f01f03f03f03f04801f01f02f02f04803f),
([c8,d0,k8,c6,b0,c0,a0,c5],0x101bf00000000000000000000001a9001a9001cc0),
([c8,d0,e5,c6,b0,c0,a0,c5],0x1020005f025f0000000000000000001a9001a9000),
([c8,d0,n4,c6,b0,c0,a0,c5],0x101800019018000180000000001800000018001a9001cc0),
([c8,d0,l8,c6,b0,c0,a0,c5],0x1000005f0000000000000000001a9001a9000),
([c8,c7,c6,O4,b0,c0,a0,c5],0x1000000000000000003b0000003b003b000),
([c8,c7,c6,O6,b0,c0,a0,c5],0x100000000000000000500000050049000),
([c8,d0,c6,t8,b0,c0,a0,c5],0x10000000000000000000000019a0019a000),
([c8,c7,c6,t8,b0,c0,a0,c5],0x10000000000000000028000000280028000),
([c8,c7,c6,d1,f7,c0,a0,c5],0x10000000303002f002b96000300400030003000300),
([c8,c7,c6,P0,b0,c0,a0,c5],0x1000003000000070000040001c0003003018900),
([d2,c7,c6,d1,b0,c0,a0,c5],0x1002f02f003002d038300060602f006001cd0001cd00060006001cd),
([c8,d0,c6,d1,b0,c0,a0,c5],0x102c01aa01aa004002d018400000003fb007f01aa002d0001aa001aa01cc1aa00),
([d6,c7,c6,d1,b0,c0,a0,c5],0x102c02f02f003002d02e300000004c001e80001e80002c02f002d001e8),
([e9,c7,c6,f2,b0,c0,a0,c5],0x10029b029b007b03000400000040040403029b0007b029b0401c400),
([d2,c7,c6,f2,b0,c0,a0,c5],0x1002cd0380038030003800000038003802a8001c38000380003800),
([c8,d0,c6,f2,b0,c0,a0,c5],0x1018029b01800180400018000180200180018029b00180005cc005cc01cc1800),
([d6,c7,c6,f2,b0,c0,a0,c5],0x1002cd02e002e030002e0000002e002e02a8001c2e0002e02cd002e00),
([c8,c7,c6,p5,b0,c0,a0,c5],0x106b05cf06b5cf030030030300000305300404001c000300301893004),
([e9,c7,c6,f7,b0,c0,a0,c5],0x1000000000000000001ee0000001ee00401c00),
([d2,c7,c6,f7,b0,c0,a0,c5],0x1000000000000000001d00000000000),
([c8,d0,c6,f7,b0,c0,a0,c5],0x100000000000019000000000005d005d01cc00),
([d6,c7,c6,f7,b0,c0,a0,c5],0x1000000000000000001d00000000018900),
([c8,c7,c6,g9,b0,c0,a0,c5],0x1005bc0100303003030000030300404001c000300301893004),
([c8,c7,c6,k3,b0,c0,a0,c5],0x105c05dc05c5dc003030503030005c06030300404001c000300301893004),
([d2,c7,c6,b0,d7,c0,a0,c5],0x1000003800000000000000000003e0000),
([d6,c7,c6,b0,f9,c0,a0,c5],0x1000002e0000000000000000000690000),
([c8,c7,c6,b0,B1,c0,a0,c5],0x100000506d000000000003b03b000003b00000),
([c8,c7,c6,b0,O7,c0,a0,c5],0x100000504a00504a000000005000000500189000),
([c8,d0,c6,b0,t9,c0,a0,c5],0x10004e00180000000000000780000019a00000),
([c8,c7,c6,b0,t9,c0,a0,c5],0x10000050780000000000039039000003900000),
([c8,c7,c6,b0,e8,c0,a0,c5],0x10203e03e020750060703e03e0000006d06d03e06d0001e901e901e901e901e9006d),
([c8,c7,c6,b0,p6,c0,a0,c5],0x107003e00503e0003030003e003006d0000003e0003e006d),
([c8,c7,c6,b0,B5,c0,a0,c5],0x100000503e000000000006d0000006800000),
([c8,c7,c6,b0,f6,c0,a0,c5],0x10503c0500500050303005000300504000002aa0002aa02aa0),
([c8,c7,c6,b0,k1,c0,a0,c5],0x105019000500050000500000500000050018906800),
([c8,c7,k8,b0,d9,c0,a0,c5],0x100000003000000000040000006800000),
([c8,c7,e5,b0,d9,c0,a0,c5],0x101b03e03e00000000000001a06d0000006800000),
([c8,c7,c6,b0,w2,c0,a0,c5],0x1000000000000000001d0000005d0005d00),
([c8,c7,c6,b0,f5,c0,a0,c5],0x10001b00500003030000030040000002ac0002ac00),
([c8,c7,c6,b0,w3,c0,a0,c5],0x10000050000000000000000006800000),
([c8,k9,c6,b0,d9,c0,a0,c5],0x10000000000000000000000038d00000),
([e9,c7,c6,b0,d9,c0,a0,c5],0x1000007b06d000000000003b03b000003b00000),
([d2,c7,c6,b0,d9,c0,a0,c5],0x1000003800000000000000000000000),
([j3,c7,c6,b0,d9,c0,a0,c5],0x10000000000000000000000000000),
([c8,d0,c6,b0,d9,c0,a0,c5],0x101b001b00180000000000000000006bb00000),
([d6,c7,c6,b0,d9,c0,a0,c5],0x1000002e00000000000000000000000),
([c8,c7,f7,b0,f5,c0,a0,c5],0x10000019000300000000040000002ac0002ac02ac0),
([d2,c7,c6,b0,e7,c0,a0,c5],0x103800038000002f0380703802f03800038001cd00003800380001cd),
([c8,d0,c6,b0,e7,c0,a0,c5],0x101800018000201801aa01802018001801b001801aa01804e00018001aa01aa00),
([d6,c7,c6,b0,e7,c0,a0,c5],0x102e0002e000002f02e0202e002e0002e001e800002e002e0001e8),
([c8,c7,c6,b0,l9,c0,a0,c5],0x105e1059059020590012010590130000006f06f05906f06f001ef059001ef059006f),
([c8,c7,c6,b0,e4,c0,a0,c5],0x101f102a02a1f03d02a00101f02a02a03d02902a04c004a04a02a04a004a02a02a02a02a02a004a),
([d2,c7,c6,b0,g4,c0,a0,c5],0x100000000190000000001cd00000000000),
([c8,d0,c6,b0,g4,c0,a0,c5],0x100000000190000000000000001aa0001aa00),
([d6,c7,c6,b0,g4,c0,a0,c5],0x100000000190000000001e800000000000),
([c8,c7,c6,b0,h9,c0,a0,c5],0x102019b019b019b075002074c019b06300000005b005b05b00019b0038c019b005b),
([c8,c7,c6,b0,m7,c0,a0,c5],0x101069069069015000106906906060060007800780078006900690690078),
([c8,c7,c6,b0,j8,c0,a0,c5],0x104d0018b04d04d0020104d013070704d07011b003a003a03a03a004d004d04d04d03a),
([c8,c7,c6,b0,c0,t7,a0,c5],0x1050050050590050305900500590005000000500059006f),
([c8,c7,c6,b0,c0,p8,a0,c5],0x100050019b019b001903019b00000005b00000019b00019b005b),
([c8,c7,c6,b0,c0,P1,a0,c5],0x10500502a0502a005002a00000005000000501890000),
([c8,c7,c6,b0,c0,B7,a0,c5],0x100050006900000000000780000006900000),
([e9,c7,c6,b0,c0,h8,a0,c5],0x10000002f0000007b0001be003cf01c000003cf01c003cf00),
([d2,c7,c6,b0,c0,h8,a0,c5],0x10000002f000000380001be003801c000003800000),
([c8,d0,c6,b0,c0,h8,a0,c5],0x1018000001aa00180000180001bf1b001801c000001801cc005d00),
([d6,c7,c6,b0,c0,h8,a0,c5],0x10000002f0000002e0001be002e01c000002e01890000),
([d2,c7,c6,b0,c0,a0,e6,c5],0x10000000000600000000000000059000),
([d6,c7,c6,b0,c0,a0,g0,c5],0x1019e0000000002c0000000000000004d000),
([c8,c7,c6,b0,c0,a0,B2,c5],0x107018e0006f06f003707b06f0000000490490490000049004900),
([c8,c7,c6,b0,c0,a0,n8,c5],0x101010004a04a007c0304a0018e028a00007c07c007c0007c07c007c00),
([c8,d0,c6,b0,c0,a0,e3,c5],0x1018e018e00018e018007f01807f0019c019c0000003a0000019a0019a00),
([c8,c7,c6,b0,c0,a0,e3,c5],0x102b02b0003a018003101803a0010290002b02b02b02b02b02b0002b002b00),
([c8,k8,c6,b0,c0,a0,d3,c5],0x1028d06b1003bb028d06b04028d040401a028d01a00401a028d01a01a3f0001a028d01a28d00401a01c1a),
([c8,l8,c6,b0,c0,a0,d3,c5],0x101df01d0001df01ec01d01df01ec5a048801d01df01a01a01a001df01a01a3f01a001a01df01df005d1df01a01a),
([c8,c6,f7,b0,c0,a0,d3,c5],0x101ee01d0001ee05c0401ee0404001ee040489001d01ee04f5c0489040401d01ee01ee001ee01ee01d),
([c8,c6,b0,d9,c0,a0,d3,c5],0x103b01b006d03b06d01d1b03b0506d0403b004001e1a03b01e06d00403b03b03b03b01c03b03b),
([c8,c7,c6,b0,c0,a0,n9,c5],0x101bf06b10010106b030306b030000001a01a01a0000068068006800),
([c8,c7,c6,b0,c0,a0,s9,c5],0x10705e1005905905e0103105e0590000001a01a06f00000068006800),
([c8,c7,c6,b0,c0,a0,B6,c5],0x100000000019000501be000001d0000005d005d00),
([c8,c7,c6,b0,c0,a0,i0,c5],0x100050005003050600050000050000002eb002eb00),
([c8,c7,e5,b0,c0,a0,d8,c5],0x10202005905905e060605e0590000001a006f00000068006800),
([c8,c7,c6,b0,c0,a0,r9,c5],0x1050000201ec0030000000001c01a00000068006800),
([e9,c7,c6,b0,c0,a0,d8,c5],0x1007b0006f06f004006f00000001c0490490000049004900),
([d2,c7,c6,b0,c0,a0,d8,c5],0x100380000380000600000000490000001dd0000),
([k7,c7,c6,b0,c0,a0,d8,c5],0x100380000380000600000000490000001dd0000),
([c8,d0,c6,b0,c0,a0,d8,c5],0x100180002018000580000180000019c000001cc05ca005ca00),
([d6,c7,c6,b0,c0,a0,d8,c5],0x1002e000202e000000000001c0490000000000),
([c8,c7,b0,d9,c0,a0,d8,c5],0x1000029a0029a00505000300600003ed03ed000005ce0005ce0),
([c8,c6,b0,c0,a0,d3,d8,c5],0x1021d049049050006f06f04905024f01e41bf0490506f01e1a00490506f01e1a04904904905049049049),
([c8,c7,c6,b0,c0,a0,f3,c5],0x101ed01f1002a02a02a031ed02a032a02a02902902902a0304a04a04a02a0404a02a02a02a02a02a02a04a),
([c8,c7,c6,b0,c0,a0,j6,c5],0x100000000500000000001d0000018903d9003d900),
([c8,c7,c6,b0,c0,a0,m8,c5],0x100050000005000000000500000189048a0048a00),
([c8,c7,c6,d1,c0,a0,d4,c5],0x1001f1002a02a01f2a03001f2a000002a04c04004a02a04a040302a02a0302a004a),
([c8,c7,c6,b0,e4,a0,d4,c5],0x1001002b80010001f0000000000000028f028f028f000),
([c8,c7,c6,b0,c0,a0,g6,c5],0x105101000105c003101030005c0030040400404002ba02ba002ba02ba0),
([e9,c7,c6,b0,c0,a0,d4,c5],0x1001004a04a02a0007b04a000000007c07c00001c07c0000),
([d2,c7,c6,b0,c0,a0,d4,c5],0x100002a19002a000380000000000000000000),
([c8,d0,c6,b0,c0,a0,d4,c5],0x10018004a1900184a000180019005804a5f0000000001cc06bc0000),
([d6,c7,c6,b0,c0,a0,d4,c5],0x100002a19002a0002e0000000000000000000),
([c8,c7,c6,d9,c0,a0,d4,c5],0x1001b001da19001da00050000000000000006be0000),
([c8,c6,b0,c0,a0,d3,d4,c5],0x101d07c07c050004a04a07c0504007c0504a05a01a5a07c0504a0407c07c07c0507c07c07c),
([c8,c7,c6,b0,c0,a0,B3,c5],0x1000028b0028b0000000000000000006bf0000),
([c8,c7,c6,b0,c0,a0,p9,c5],0x104d04d0004d018b020130104d07070704d011b003a03a003a03a004d04d004d04d03a),
([d2,c7,c6,b0,c0,a0,c5,w1],0x1000000000001bd00000001d0000000000),
([c8,c7,c6,b0,c0,a0,c5,O3],0x10000000000000000002800000028002800),
([c8,c7,c6,b0,c0,a0,c5,O5],0x10000000000000000003900000039003900),
([c8,c7,c6,b0,c0,a0,c5,O8],0x1005000000000000000050000005002b00),
([c8,c7,c6,b0,c0,a0,c5,q6],0x1005202020020300030000001c001a00000068006800),
([c8,c7,c6,b0,c0,a0,c5,f8],0x10052005b005b031900205b0000001c005b00000068006800),
([c8,c7,c6,b0,c0,a0,c5,u3],0x1005050190050300000050001c0050000005006800),
([c8,r7,c7,b0,c0,a0,c5,c9],0x100700000000000280000000000028002800),
([e9,c7,c6,b0,c0,a0,c5,c9],0x1007b7005b005b040005b0000001c00280280000028002800),
([d2,c7,c6,b0,c0,a0,c5,c9],0x10038000070000600000000280000000000),
([c8,c7,l8,b0,c0,a0,c5,c9],0x100200000000000000001d00000068006800),
([c8,d0,c6,b0,c0,a0,c5,c9],0x1001820020020001900000000000001cc005cb005cb00),
([c8,i7,c6,b0,c0,a0,c5,c9],0x10000007000190600000000700000038e0038e00),
([d6,c7,c6,b0,c0,a0,c5,c9],0x1002e200200200000000001c00280000000000),
([j4,c7,c6,b0,c0,a0,c5,c9],0x100000070000600000000280000000001bd0),
([c8,c7,b0,d9,c0,a0,c5,c9],0x10001b003c01b000003000600001ae01ae000003ef0003ef0),
([c8,c6,b0,c0,a0,d3,c5,c9],0x1002802806e1e02005b05b02805b04f401d202806e05b001d02801e1a05b01e1a028028028028028028028),
([c8,c7,b0,c0,a0,d8,c5,c9],0x100500506e0003ca006e3ca00000600001af01af000003f8003f80),
([c8,c7,c6,b0,c0,a0,c5,i3],0x1005200690069069030030002069001c00780000189006900690078),
([c8,c7,c6,b0,c0,a0,c5,p7],0x100505003ba050300503000502001c00504000189005da005da00),
([e9,c7,c6,b0,c0,a0,c5,f4],0x1007b0078000000000000003903900000390000),
([d2,c7,c6,b0,c0,a0,c5,f4],0x1003800000000000000000000000000),
([c8,d0,c6,b0,c0,a0,c5,f4],0x100180000200000005f05f00000000006bd0000),
([c8,k2,c6,b0,c0,a0,c5,f4],0x10000000000000000000000003980000),
([d6,c7,c6,b0,c0,a0,c5,f4],0x1002e00000000000000000000000000),
([j7,c7,c6,b0,c0,a0,c5,f4],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,c5,B4],0x100500003c90000000000000000006c80000),
([c8,c6,b0,c0,a0,d3,c5,f4],0x100390390502007807803907800403900401a5a02039020780401c039039039039039039),
([c8,c7,c6,b0,c0,a0,c5,i4],0x10050504d005032c00504d03c00504d03c2c01c005003a03a0189005004d003a),
([e9,c7,c6,b0,c0,a0,c5,d5],0x100003a003a0400103a0007b03a001c002b02b0001c002b002b00),
([d2,c7,c6,b0,c0,a0,c5,d5],0x100002003800000001990199001c002b0000000000),
([c8,d0,c6,b0,c0,a0,c5,d5],0x10001802001800002c0001802000018e00001cc005cd005cd00),
([d6,c7,c6,b0,c0,a0,c5,d5],0x100002002e00002c0001990199001c002b00000019e0000),
([c8,i5,c6,b0,c0,a0,c5,d5],0x100001001800010100018020000100002ed002ed002ed00),
([j5,c7,c6,b0,c0,a0,c5,d5],0x100001002e0001010001990199002b002b0000019e019e0000),
([c8,c7,c6,b0,c0,a0,c5,m0],0x10006e0006e2cf0300101000000002980298000005d8005d800),
([c8,c7,c6,b0,c0,a0,c5,w4],0x10000002db0000000000000000006cd0000),
([c8,c7,c6,c0,a0,d4,c5,f4],0x10050050200038f190038f0000000000000006cc000),
([c8,c6,b0,c0,a0,d3,c5,d5],0x1002b02b005003a03a02b0501401d202b0503a021a0202b0503a011b02b02b02b0502b02b02b),
([c8,c7,n4,c6,d1,b0,c0,a0,c5],0x100002b9000201f00001f000000004c0001f0001a6c9004001f000681c80030),
([c8,c7,l8,c6,d1,b0,c0,a0,c5],0x100058000002900000000002f002d00048800048800001c80001c8000),
([c8,r7,c7,c6,f2,b0,c0,a0,c5],0x1000000000000000002a802a8001c02a8007b02cd0000000001c000),
([c8,d0,c7,c6,f2,b0,c0,a0,c5],0x1000000000000000001802a8001c0001802cd0000000001cc000),
([c8,c7,e5,c6,f2,b0,c0,a0,c5],0x100000002005e0005e0005e0205e0005e00205e00029b002a8005e0002cd000),
([c8,c7,l8,c6,f2,b0,c0,a0,c5],0x10000000000000000002cd000001ec0001df00000001df000),
([c8,c7,e5,c6,f7,b0,c0,a0,c5],0x1000000000000600000100000048900000002ec00068000),
([c8,c7,n4,c6,f7,b0,c0,a0,c5],0x10000002b9005c070005c000190000019001905c0001a001ee005c0002ec003d80),
([c8,c7,c6,d1,b0,p6,c0,a0,c5],0x1003e0580601f6060304c00300000060603e0030303fb04004006d004c030060303e0604),
([c8,c7,c6,d1,b0,d9,c0,a0,c5],0x1003e0001f03e03000000000606000000400006d00030003e03e00),
([c8,c7,c6,f7,b0,f5,c0,a0,c5],0x1000005c000000000000190000004000000000002ac00),
([c8,c7,c6,f2,b0,d9,c0,a0,c5],0x100000070000000000000000000003b00000001fe00),
([c8,c7,c6,f7,b0,d9,c0,a0,c5],0x1000005c0600030000000000030004000000000001fe00),
([c8,c7,c6,b0,e8,d9,c0,a0,c5],0x1003e03e01b07003c01b0000000000000006d00000003e000000),
([c8,c7,c6,b0,u2,d9,c0,a0,c5],0x100001b007000000000000000000003b00000001fe000),
([c8,c7,c6,b0,w2,d9,c0,a0,c5],0x1000001b01b000000000000000001b0000000000000),
([c8,c7,k8,c6,b0,e7,c0,a0,c5],0x106b0002c00000480000000206b006b00006b003bb000006b001ef01ef002f0),
([c8,c7,l8,c6,b0,e7,c0,a0,c5],0x100000000058000000001ec001ec00001ec00488000001ec001ef01ef000),
([c8,c7,c6,f7,b0,e7,c0,a0,c5],0x1000000000480005c005c00000001b005c00489000005c005db05db02f00),
([c8,c7,k8,c6,b0,g4,c0,a0,c5],0x100000100000000000010000003bb0000000000002f0),
([c8,c7,n4,c6,b0,g4,c0,a0,c5],0x10000018b0000070018b000000001900018b000003f0018b00038c002f0),
([c8,c7,c6,f2,b0,g4,c0,a0,c5],0x10000018b00018b00000000000000018b00003f00000002f00),
([c8,c7,c6,b0,d9,e7,c0,a0,c5],0x100003c000003e050000001b003e00001b0003b00000001fe0000),
([c8,c7,c6,b0,d9,g4,c0,a0,c5],0x1000001b00018b03e000190000003e000006d0000000000000),
([c8,c7,c6,b0,g4,c0,p8,a0,c5],0x100018b0000070000000000000005b0000000000000),
([c8,c7,c6,b0,g4,c0,B7,a0,c5],0x10000000010000100000000000780000000000000),
([c8,c7,k8,c6,b0,c0,h8,a0,c5],0x1000006b06b0006b00006b000201be6b06b01be0001bf06b028d6b00003cf01be06b02ea002ea01be02e91be01be),
([c8,c7,e5,c6,b0,c0,h8,a0,c5],0x1000000000018c005e0001b005e01be001be0005e01a0000005e068002ea000),
([c8,c7,c6,d1,b0,c0,h8,a0,c5],0x1000001f02f001f00001f02d000006018c001be7001f040003cf6cb0001f03005d902e95d900),
([c8,c7,c6,b0,d9,c0,h8,a0,c5],0x10000003e0050070000001b0001b0001b003b00000001fe00000),
([c8,n6,c7,c6,b0,c0,a0,d8,c5],0x10000000000000000004900000028a0000000000001dd),
([c8,O9,c7,c6,b0,c0,a0,d8,c5],0x100000000000000000049000000000000000000),
([c8,d0,c7,c6,b0,c0,a0,d8,c5],0x1000000000000000001c0490000002905900000000000),
([c8,c7,c6,d1,b0,c0,a0,d8,c5],0x101000590601f060300006306290006001f059060600406f0006f000605900590590606f),
([c8,c7,c6,p5,b0,c0,a0,d8,c5],0x100000100001bf00000600006b06000001bf00000000001dd00),
([c8,c7,c6,f7,b0,c0,a0,d8,c5],0x10000010003006000000005c06000004f00000000001dd00),
([c8,c7,c6,b0,l9,c0,a0,d8,c5],0x102000005903c0050001006060005e059059002006f0590490002005900059006f),
([c8,c7,c6,b0,g4,c0,a0,d8,c5],0x100000590000700000000018b059000006f000000000000),
([c8,c7,c6,b0,c0,a0,B6,d8,c5],0x10000005002000000000001ec0200000200000000000),
([c8,c7,c6,d1,b0,c0,a0,f3,c5],0x10101002a0101f2a0302a032a003003000060600030040400304a00030300302a004),
([c8,c7,c6,d1,b0,c0,a0,d4,c5],0x100002a02a003001f003002a0000000000040004a000303002a02a00),
([c8,c7,c6,f7,b0,c0,a0,g6,c5],0x100000000000000000000000040000002ba02ba002ba02ba00),
([c8,c7,c6,f7,b0,c0,a0,d4,c5],0x100000100005c030001032a0000000300040000003d8030002ee300),
([c8,c7,c6,b0,e4,c0,a0,d4,c5],0x100002a1002a012b8002a00001f02a02a0000000004a004a00002a02a002a000),
([c8,c7,c6,b0,g4,c0,a0,d4,c5],0x100000100010100190018b02a01000001901901903f04a007c0001902a02a002ee02a01904a),
([c8,c7,c6,b0,c0,a0,d8,d4,c5],0x10019100500002901029e0001bf050000000058007c052bf000001dd0050000),
([c8,c7,c6,b0,c0,a0,j6,d4,c5],0x100000010001000005c0000190000000000003d903d903d90000),
([c8,c7,c6,b0,g4,c0,a0,p9,c5],0x10000000000000100100000700003a00000004d0004d00),
([c8,n6,c7,c6,b0,c0,a0,c5,c9],0x1007b0000000000000000280000000000000000001bd),
([c8,B0,c7,c6,b0,c0,a0,c5,c9],0x1000000000000000000280000000000000000001bd),
([c8,d0,c7,c6,b0,c0,a0,c5,c9],0x10018000000000000001c002800000005b00000000000),
([c8,i7,c7,c6,b0,c0,a0,c5,c9],0x10070000000000000000280000007000000000000),
([c8,c7,c6,d1,b0,c0,a0,c5,c9],0x1001f1006019b00360000630600000060060606005b0005b0060019b0019b01bd19b0605b),
([c8,c7,c6,f2,b0,c0,a0,c5,c9],0x10050070003006e00500000000000006e0002800000001bd00),
([c8,c7,c6,f7,b0,c0,a0,c5,c9],0x1005c00000000000000000000001d00000000001bd00),
([c8,c7,c6,g9,b0,c0,a0,c5,c9],0x10000600000060000600000000004f00000000001bd00),
([c8,c7,c6,b0,e7,c0,a0,c5,c9],0x1006e0070006e06e000100000006e006e01b070206e005b00070206e0019b019b0705b),
([c8,c7,c6,b0,g4,c0,a0,c5,c9],0x10018b000000070000000000000005b000000000000),
([c8,c7,c6,b0,h9,c0,a0,c5,c9],0x100700007000700600060600000000205b002800002019b00019b005b),
([c8,c7,c6,b0,c0,h8,a0,c5,c9],0x1006e0000000019b000000006e0001b0006e0280000006e01bd005d00),
([c8,c7,c6,b0,c0,j0,a0,c5,c9],0x100000007006e06e00006e00020000070206e0286e000700203cc03cc003cc03cc07),
([c8,c7,c6,b0,c0,a0,d4,c5,c9],0x100190010004c003d000006e0000000019019000000001bd06ca0000),
([c8,c7,c6,d1,b0,c0,a0,c5,i3],0x1001f10106906900303000000006060000302d02d0400078002d02d0300306902d04),
([c8,c7,c6,d1,b0,c0,a0,c5,f4],0x1001f0069069000000001ed00000000000400078000030006900),
([c8,c7,c6,f2,b0,c0,a0,c5,f4],0x100001000000000000000000000003900000001f800),
([c8,c7,c6,f7,b0,c0,a0,c5,f4],0x1005c0000000000000000000000400000000001f800),
([c8,c7,c6,b0,e7,c0,a0,c5,f4],0x100500690005000000000000000020003900000001f8000),
([c8,c7,c6,b0,g4,c0,a0,c5,f4],0x10018b000000020000190000000000078000000000000),
([c8,c7,c6,b0,m7,c0,a0,c5,f4],0x1002000000020000000000000007800000006900000),
([c8,c7,c6,b0,c0,h8,a0,c5,f4],0x10000000000690000001be0000000003900000001f80000),
([c8,c7,c6,b0,c0,w5,a0,c5,f4],0x1000000020000000000000000003900000001f80000),
([c8,r7,c7,c6,b0,c0,a0,c5,d5],0x10000000000000000002b0002b00018e000000000000),
([c8,n6,c7,c6,b0,c0,a0,c5,d5],0x10000000000000000002b000000100000000000019e),
([c8,d0,c7,c6,b0,c0,a0,c5,d5],0x100000000000000001c002b0000002b04d00000000000),
([c8,i5,c7,c6,b0,c0,a0,c5,d5],0x100000000000000002b002b0000002b000000000000),
([c8,c7,k8,c6,b0,c0,a0,c5,d5],0x100001000300000000000101990000010000000000019e0),
([c8,c7,e5,c6,b0,c0,a0,c5,d5],0x10000200060000199002001b0199019901991001990020203a00002b0199019904d004d019900199),
([c8,c7,l8,c6,b0,c0,a0,c5,d5],0x10000000000000000000000001d000000000000),
([c8,c7,u4,c6,b0,c0,a0,c5,d5],0x100002000000000019900001990199000002000000000000),
([c8,c7,c6,d1,b0,c0,a0,c5,d5],0x10000104d01f031001003101010001000001990102c03a0003a00102c04d004d04d003a),
([c8,c7,c6,f7,b0,c0,a0,c5,d5],0x100000000000001000000000001d000000000019e00),
([c8,c7,c6,k3,b0,c0,a0,c5,d5],0x100001000001010001000000000001000000000019e00),
([c8,c7,c6,b0,d9,c0,a0,c5,d5],0x100001b000005020001b0000001b000001b000000000000),
([c8,c7,c6,b0,g4,c0,a0,c5,d5],0x10000000004d0000000000000003a000000000000),
([c8,c7,c6,b0,j8,c0,a0,c5,d5],0x10000000004d0010001002000201990010203a0000010204d0004d0203a),
([c8,c7,c6,b0,c0,a0,d8,c5,f4],0x10000500060020000000000000000200000000000),
([c8,c7,c6,b0,c0,a0,c5,c9,f4],0x100006e00060200000000000000000200000000000),
([c8,c7,c6,b0,c0,a0,d8,c5,d5],0x100000007001000000000050200000500000000000),
([c8,c7,c6,b0,c0,a0,d4,c5,d5],0x1001000500100102d801020050101001990001b01002b0528e00001004cf04cf004cf001),
([c8,c7,c6,b0,c0,a0,c5,c9,d5],0x10000050070200000000000000000200000000000),
([c8,c7,c6,b0,c0,a0,c5,f4,d5],0x1050000500201000000200000000000200000000000),
([c8,c7,c6,b0,c0,a0,c5,d5,m0],0x1000000010700000000000000000100000000000),
([c8,c7,c6,b0,c0,a0,c5,d5,w4],0x1000000010100000000000000000100000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
noncomputable def b17_D8 : List StD := ([
([g7,c6,b0,c0,a0,c5],0x1000000000000000),
([k4,c6,b0,c0,a0,c5],0x1000000000000000),
([g5,c6,b0,g8,a0,c5],0x10001aa0001aa0001aa000000),
([c8,c6,f7,b0,c0,a0,e0],0x100000400000004f49d0040001ee001ee00),
([c8,d0,c6,b0,c0,a0,j6],0x1000000005f0000000005d0000),
([d6,c7,c6,b0,c0,a0,j6],0x10000000000001d000018900000),
([c8,c7,c6,b0,c0,a0,R2],0x10000000000001d000005d0000),
([d2,c7,e5,d1,b0,a0,c5],0x100002d018d00000001cd001cd0000000),
([c8,c7,c6,b0,m6,a0,c5],0x101f01901f000001f00001f000001f01c8000),
([c8,k9,c6,b0,e8,a0,c5],0x1003c01b0000000000000069d0000),
([e9,c7,c6,b0,e8,a0,c5],0x1004e070000000001ad01ad00001ad0000),
([d2,c7,c6,b0,e8,a0,c5],0x1003c07000000000000000000),
([j3,c7,c6,b0,e8,a0,c5],0x1003c07000000000000000000),
([c8,d0,c6,b0,e8,a0,c5],0x10203c020000000000000069b0000),
([d6,c7,c6,b0,e8,a0,c5],0x1003c02000000000000000000),
([c8,c7,c6,b0,e8,a0,c5],0x1003c070000000006d000001c80000),
([c8,c7,c6,m6,k1,a0,c5],0x101f0001901f0001f00001f000001f001c800),
([e9,c7,c6,b0,e4,a0,c5],0x10103d04a0000000004b04b00004b04b000),
([d2,c7,c6,b0,e4,a0,c5],0x102903d029000000000000000000),
([c8,d0,c6,b0,e4,a0,c5],0x101d903d01d900001905805f190000000059f059f000),
([d6,c7,c6,b0,e4,a0,c5],0x102903d029000000000000000000),
([c8,c7,c6,b0,e4,a0,c5],0x101f03d01f0000000001f04a00001f02a000),
([c8,c7,c6,b0,x4,a0,c5],0x1003c07000000000000006a90000),
([c8,k9,e5,b0,c0,a0,c5],0x1000000000000000005a90000),
([d2,d0,e5,b0,c0,a0,c5],0x1000005f20000000000000000),
([c8,c7,c6,b0,x5,a0,c5],0x10007000000000000006aa0000),
([c8,c7,c6,b0,l4,a0,c5],0x1029900700101000000289028900005b8005b800),
([c8,c7,c6,b0,v3,a0,c5],0x10001000000000000006b90000),
([c8,c7,c6,q4,c0,a0,c5],0x102fe002fe6ad0030300000040400003003004),
([c8,c6,Q2,b0,c0,a0,c5],0x1018000190180000000180000018001a900),
([c7,c6,b0,B8,c0,a0,c5],0x10000000006a000000003b03b000),
([d0,c6,b0,u5,c0,a0,c5],0x1000580000000000000001ac000),
([c7,c6,b0,u5,c0,a0,c5],0x10000000000000000039039000),
([c7,c6,b0,o0,c0,a0,c5],0x10003e0003e000300003e00006a0000),
([c7,c6,b0,s2,c0,a0,c5],0x1001ab038000003803000002aa0003807d000),
([c7,c6,d1,d7,c0,a0,c5],0x1003e03e00603e02d0300060603e003e006a0006a0),
([c7,e5,b0,d7,c0,a0,c5],0x10003e0000003e000000006a0000),
([c7,c6,b0,C1,c0,a0,c5],0x1000000000000000001d0000),
([c7,c6,b0,P2,c0,a0,c5],0x1000000000000000001d0000),
([g7,c6,b0,d7,c0,a0,c5],0x1000000000000000000000),
([c7,c6,b0,u6,c0,a0,c5],0x1000000000000000000000),
([d0,c6,b0,d7,c0,a0,c5],0x100058000000000000000000),
([c7,c6,b0,q0,c0,a0,c5],0x100069000690003000000001ac0000),
([c7,c6,b0,x2,c0,a0,c5],0x10002e000002e03000000002e03ba000),
([c7,c6,b0,s6,c0,a0,c5],0x1000000000000000000000),
([k4,c6,b0,f9,c0,a0,c5],0x1000000000000000000000),
([d0,c6,b0,f9,c0,a0,c5],0x10002000000000000000000),
([c7,c6,b0,u9,c0,a0,c5],0x1000000000000000000000),
([c7,c6,b0,y1,c0,a0,c5],0x1000000000000000000000),
([c8,c6,b0,h7,c0,a0,c5],0x102c019d019d07804e019d004019d019d00004c00019d001cb019d0),
([c8,c6,b0,m9,c0,a0,c5],0x101804be018001804be0018040001802000059d00059d0),
([c8,c7,b0,T6,c0,a0,c5],0x10000000030000400000300030),
([c8,d0,c6,k1,c0,a0,c5],0x101800000001800001800000180000),
([c8,c6,b0,m5,c0,a0,c5],0x101b06d06d019028a06d0400403b01e1a01e06d03b0403b03b03b03b03b01e),
([e9,c7,b0,f6,c0,a0,c5],0x1001de01de0001de007b03000404003007b01de0040),
([d2,c7,b0,f6,c0,a0,c5],0x1001ab0380000038030003801ab0000380000),
([x7,c7,b0,f6,c0,a0,c5],0x1001ab0380000038030003801ab0000380000),
([c8,d0,b0,f6,c0,a0,c5],0x101801de0180018020018040001801de000059e00059e0),
([d6,c7,b0,f6,c0,a0,c5],0x1001ab02e0002002e030002e01ab00002e01ab000),
([c8,U7,b0,f5,c0,a0,c5],0x1000000007e0000000005d0005d0),
([e9,c7,b0,f5,c0,a0,c5],0x10000019000000018f0000018f00018f0),
([d2,c7,b0,f5,c0,a0,c5],0x10000000000001d000000000),
([U6,c7,b0,f5,c0,a0,c5],0x10000000000001d000000000),
([c8,d0,b0,f5,c0,a0,c5],0x100000190007e0000000005d0005d0),
([d6,c7,b0,f5,c0,a0,c5],0x1000001900000001d000000000),
([c8,c7,b0,f5,c0,a0,c5],0x1000000000000400000300030),
([c8,c7,g9,d9,c0,a0,c5],0x101b03c010000030300040400003000304),
([c8,c7,b0,q5,c0,a0,c5],0x101a805c901a85c90000030300040400003000304),
([d2,c7,b0,h9,c0,a0,c5],0x100000700074c006001db000000000),
([c8,d0,c6,b0,c0,a0,f8],0x1020001905f20000000000001a9001a900),
([c7,c6,b0,c0,u7,a0,c5],0x1000000000059000059000380000),
([c7,c6,b0,c0,u8,a0,c5],0x100000000004d002e000002e0000),
([c8,c6,b0,t9,g8,a0,c5],0x1000780007800078000078000019a0000),
([c8,c6,b0,c0,q3,a0,c5],0x1018018018001801bc0201807f01bc0201802001b001802e8001bc0),
([c8,c6,b0,e4,o6,a0,c5],0x103b9104b04b03d04a0019f019f04b019f03d02904b04c019f04b04b04b04b04b04b),
([d2,c7,b0,c0,p8,a0,c5],0x1000000001900001db000000000),
([c7,c6,b0,c0,a0,w6,c5],0x107018e00001fc00001fc00000004904904900),
([d0,c6,b0,c0,a0,l0,c5],0x1018e018e00018e0188004e018800019c019c00001eb01eb028c00),
([c7,c6,b0,c0,a0,l0,c5],0x102b02b0000000028c00000002b02b02b00),
([c7,c6,b0,c0,a0,C5,c5],0x10000000000000000001d000),
([c7,c6,b0,c0,a0,P3,c5],0x100000000000000000038000),
([c7,e5,b0,c0,a0,e6,c5],0x107020005901ca00701ca05900000001a01fc000),
([c7,c6,b0,c0,a0,s1,c5],0x1000000000000000000000),
([d0,c6,b0,c0,a0,e6,c5],0x100000201b8000000000000000),
([c7,c6,b0,c0,a0,s4,c5],0x10000000000600000000000),
([d0,c6,b0,c0,a0,g0,c5],0x100000201bb00002c00000000000),
([c7,c6,b0,c0,a0,v0,c5],0x10000000000100000000000),
([c7,c6,b0,c0,a0,x9,c5],0x10000000000100000000000),
([e9,c6,b0,c0,a0,n8,c5],0x101010004a04a007c0304a0018e028a00007c07c007c0),
([c8,c6,b0,c0,a0,s5,c5],0x102d018e0002d0002d002d01e01e01e0000019a0019a0),
([c8,c6,b0,e8,a0,d3,c5],0x101ad0200201ad0702af01ad006d01e5a01ad01e06d05a01ad01ad01ad01ad01ad01e),
([d2,c6,b0,c0,a0,e0,c5],0x10000000001b800002001a1b000000),
([q2,c6,b0,c0,a0,e0,c5],0x1000001e8000018800001a001a000000),
([d6,c6,b0,c0,a0,e0,c5],0x10000000001bb00002001a1b000000),
([c8,c6,b0,c0,a0,o5,c5],0x1028020705b05b05b01d2028a05805b01e1a02801e1dc05b01e1a028028028028028028),
([c8,c6,b0,c0,a0,q1,c5],0x10390204e078078078040390040205a20207804039039039039039039),
([c8,c6,b0,e4,a0,d3,c5],0x104b01f003d04b01f019f04b001f03d04b01f02905a04b04b01f04b04b04b),
([g5,c6,b0,c0,a0,e3,c5],0x1018e018e00018e0188007f018807f0029029000001eb000),
([e9,c6,b0,c0,a0,e3,c5],0x102b02b0003a03a003107b03a001029000002b002b0),
([d2,c6,b0,c0,a0,e3,c5],0x10202000201b8005801b8002020200000000),
([x3,c6,b0,c0,a0,e3,c5],0x1010100010188001018801001029000001eb000),
([d6,c6,b0,c0,a0,e3,c5],0x10202000201bb007f01bb07f02020200000000),
([c8,c6,b0,c0,a0,e3,c5],0x10180180003a01800101803a020101800000180019a0),
([c8,c6,b0,c0,a0,v1,c5],0x10701000701dc00101dc0103cb01e01e000003cb003cb0),
([c8,c6,b0,c0,a0,E2,c5],0x10101000100010010201020000019a0019a0),
([n7,c6,b0,c0,a0,d3,c5],0x101df01d0001df0001df004ae01d01df01a01a0000000),
([j3,c6,b0,c0,a0,d3,c5],0x103b01d0003b0003b007d01d01e01e01a0000003b0),
([k7,c6,b0,c0,a0,d3,c5],0x10490380004900049003bc01d01e01e01a000038000),
([j4,c6,b0,c0,a0,d3,c5],0x102801d0002800028003bd01e01e01e00000000),
([j7,c6,b0,c0,a0,d3,c5],0x103901d00039000390018a01a03901a0000000390),
([j5,c6,b0,c0,a0,d3,c5],0x102b02e0002b0002b003bf01a02b02e000002e000),
([c6,b0,d7,c0,a0,d3,c5],0x103b0006a03b06a01d03b006a01d03b006a001a4f03b04f06a03b01a),
([c6,b0,f9,c0,a0,d3,c5],0x103901001ac039058e039039001ac01d039001ac0020390201ac01a01a),
([c8,b0,f5,c0,a0,d3,c5],0x1018f01d00018f01a801e018f01e1a8029f04018f04040401d018f018f001d018f),
([c8,c6,b0,g8,a0,e3,c5],0x103a03a0003a02ca007f02ca03a0019c019c03a000019a0019a0),
([c6,b0,c0,a0,e6,d3,c5],0x104901d70490380001fc04901fc03801d0490001fc01a704903803801fc01a),
([c6,b0,c0,a0,g0,d3,c5],0x102b02e02b02e00028c02b028c02e01d02b00028c0202b01a102e028c01a),
([c8,c6,b0,c0,a0,e0,c9],0x1006c3ad005b05b03ad04f4003ad05b006c06c1a01a01a6c02800280028028),
([c8,c6,b0,c0,a0,e0,d5],0x10001803a03a01801402c01803a020201803a011b02b0018002b02b),
([c8,c7,c6,b0,c0,x6,c5],0x100000300070000400000300300),
([c8,c6,b0,c0,d3,n9,c5],0x101bf01a019802dc02dc01a040401a0401980198019800401a019801a001980198),
([c8,c7,b0,e8,a0,d8,c5],0x100003c007000060001fb01fb00005aa005aa0),
([e9,c7,b0,c0,a0,i0,c5],0x100000000000003ee000003ee003ee0),
([d2,c7,b0,c0,a0,i0,c5],0x10000000000000380000038000),
([V5,c7,b0,c0,a0,i0,c5],0x10000000000000380000038000),
([c8,d0,b0,c0,a0,i0,c5],0x100018000000180000180000018005d0),
([d6,c7,b0,c0,a0,i0,c5],0x100000000000002e000002e000),
([c8,c7,c6,e8,a0,d4,c5],0x10020020070000000000006a8000),
([e9,c7,c6,c0,a0,m8,c5],0x100000000000007b000007b000),
([d2,c7,c6,c0,a0,m8,c5],0x10000000000000380000038000),
([c8,d0,c6,c0,a0,m8,c5],0x1000000000180000180000018000),
([d6,c7,c6,c0,a0,m8,c5],0x100000000000002e000002e000),
([c7,c6,d7,c0,a0,d4,c5],0x1001fa001da19001da000000000000000),
([c7,c6,f9,c0,a0,d4,c5],0x100100389100389000000000000000),
([c8,c6,b0,c0,d3,g6,c5],0x101d01b901b90038b01b9040401b90401d04f2dd01b9038b0401d01b901b9001b901d),
([c8,c6,b0,c0,e3,d4,c5],0x1007f004bd100100000190029d104bd29d0000000),
([c7,c6,b0,c0,a0,s0,c5],0x1000028b0028b000000000000000),
([c7,c6,b0,c0,a0,w9,c5],0x10189000003f9000000000000000),
([c8,c7,b0,c0,a0,q7,c5],0x100000000000001d000003ff003ff0),
([d2,c7,b0,c0,a0,c5,f8],0x1002000001900200001db00000000),
([c8,k9,b0,c0,a0,c5,c9],0x10000000000000000005d005d0),
([r8,c7,b0,c0,a0,c5,c9],0x1007000000000002800000000),
([d2,d0,b0,c0,a0,c5,c9],0x100200000007e000000000000),
([d2,i7,b0,c0,a0,c5,c9],0x10000000007e000000000000),
([n7,c7,b0,c0,a0,c5,c9],0x1002000000000001d00000000),
([j3,c7,b0,c0,a0,c5,c9],0x100000000000001d00000003ef0),
([k7,c7,b0,c0,a0,c5,c9],0x100000000000001d000003f8000),
([c7,b0,d7,c0,a0,c5,c9],0x10000600000060000600001ae000),
([c7,b0,c0,a0,e6,c5,c9],0x1000079000700707900000600001af00),
([d2,b0,c0,a0,d3,c5,c9],0x1002802801e7901d001db002807904f01d02807901db001d02801d001d),
([c8,c7,e5,c6,d1,f7,a0,c5],0x1000018d000060018d000018d0002af0018d000018d0018d000),
([c8,d0,e5,c6,d1,b0,a0,c5],0x10005f000001c905f03fb01900000018c004c00001aa01aa01aa000),
([c8,c7,c6,d1,b0,e8,a0,c5],0x1003c80018d00001ed00006000002af0006d0001c80001c800),
([c8,c7,c6,f2,b0,e8,a0,c5],0x10000000003e000000000001ad0000001e900),
([c8,c7,c6,f7,b0,e8,a0,c5],0x100000018d0003e000000002af0000000001e900),
([c8,c7,c6,b0,R0,e8,a0,c5],0x100003c00000000000020001ad0000001e9000),
([c8,c7,c6,b0,R1,e8,a0,c5],0x10000070007000000000700000000000),
([c8,c7,e5,d1,b0,p6,a0,c5],0x10006018d000000019000003fb02af00018d0001c80001c800),
([c8,c7,c6,b0,e8,u2,a0,c5],0x10000003e0000000000001ad0000001e90000),
([c8,c7,c6,b0,e8,w2,a0,c5],0x100003c003e000000000001b00000000000),
([c8,c7,c6,d1,f7,e7,a0,c5],0x1000001ce01ce04804804804800000001ce01ce00480001ce01ce004800),
([d2,c7,c6,d1,b0,e7,a0,c5],0x1000000001ba000000005800001cd0000005800),
([c8,d0,c6,d1,b0,e7,a0,c5],0x1002c0001d901d9001ba01d9000000001d901d97f004e005801d901d901aa01aa058058),
([d6,c7,c6,d1,b0,e7,a0,c5],0x1002c0000001ba000000005800001e800000000),
([c8,c7,c6,d1,b0,l9,a0,c5],0x1002c00101000100000010102c06f0006f002c05900590590606f),
([c8,c7,c6,d1,b0,e4,a0,c5],0x1002c00480004801f0000000001f019f004a0001f048002a00),
([c8,c7,c6,f7,b0,e4,a0,c5],0x100000480480010482a000000480019f019f00000480480028f4800),
([c8,c7,e5,c6,b0,j8,a0,c5],0x1000000007001b000702ce00203a000002ce04d004d02ce002ce),
([c8,c7,c6,d1,b0,h9,a0,c5],0x1000004c0000000600606005b0005b004c019b0019b019b0605b),
([c8,k9,c6,d1,b0,c0,a0,c5],0x1000000002cb0000000002d0006d0001cb001cb01cb00),
([c8,c7,c6,d1,b0,j8,a0,c5],0x1001f00010001010000002ce02c03a0003a002c04d004d04d003a),
([g5,d0,c6,d1,b0,c0,a0,c5],0x100058000000000000007f01aa002d0000002d00),
([d2,d0,c6,d1,b0,c0,a0,c5],0x100058000000000000000002d0000002d00),
([n7,c7,c6,d1,b0,c0,a0,c5],0x100000000290000000004ae0004ae0000002d00),
([T4,c7,c6,d1,b0,c0,a0,c5],0x100000000290000000007d0003ab0006003e03e00),
([j3,c7,c6,d1,b0,c0,a0,c5],0x100000000290000000007d0003ab0006003e03e00),
([k7,c7,c6,d1,b0,c0,a0,c5],0x100000000290000000003bc0003bc00059000600),
([d6,d0,c6,d1,b0,c0,a0,c5],0x100058000000000000007f0002d0002c0002d00),
([c8,i7,c6,d1,b0,c0,a0,c5],0x10001000001000000000100010001cb0001cb00),
([c8,D9,c6,d1,b0,c0,a0,c5],0x100058000002cb0000000001000780001cb0001cb00),
([c8,k2,c6,d1,b0,c0,a0,c5],0x10000000010000000001000780001cb0001cb00),
([j4,c7,c6,d1,b0,c0,a0,c5],0x10000000010000000003bd0003bd0001000100),
([D8,c7,c6,d1,b0,c0,a0,c5],0x1000000002900000000018a0003be00010006900),
([j7,c7,c6,d1,b0,c0,a0,c5],0x100000000100000000018a0003be00010006900),
([c8,i5,c6,d1,b0,c0,a0,c5],0x10003e90000010000000003a00010001cb0001cb00),
([j5,c7,c6,d1,b0,c0,a0,c5],0x10000000010000000003bf0003bf0004d000100),
([d2,c7,e5,f2,b0,c0,a0,c5],0x100000002001ca00200001ca0201ca0001a1ca0001ca0001ca00),
([c8,k9,c6,f2,b0,c0,a0,c5],0x1000000000000000000003b00000038d00),
([r8,c7,c6,f2,b0,c0,a0,c5],0x10000000000000000002a8001c00000000),
([g5,d0,c6,f2,b0,c0,a0,c5],0x10000000000000000018803ae0000018800000),
([e9,d0,c6,f2,b0,c0,a0,c5],0x1000000000000000007b02cd000002a80001c00),
([g5,c7,c6,f2,b0,c0,a0,c5],0x10000000000000000002a8001c00000000),
([d2,d0,c6,f2,b0,c0,a0,c5],0x10000000000000200001b800000000000),
([n7,c7,c6,f2,b0,c0,a0,c5],0x1000000000000000000001df00000000),
([j3,c7,c6,f2,b0,c0,a0,c5],0x1000000000000000000003b0000001fe00),
([d6,d0,c6,f2,b0,c0,a0,c5],0x1000000000000000001bb00000000000),
([c8,i7,c6,f2,b0,c0,a0,c5],0x1000000000000000001dc00000000038e00),
([c8,k2,c6,f2,b0,c0,a0,c5],0x1000000000000000000003900000039800),
([j4,c7,c6,f2,b0,c0,a0,c5],0x1000000000000000000002800000000),
([j7,c7,c6,f2,b0,c0,a0,c5],0x100000000000000000000390000001f800),
([d2,c7,c6,C2,b0,c0,a0,c5],0x1000000000000000000000000003800),
([d6,c7,c6,C7,b0,c0,a0,c5],0x1000000000000000000000000002e00),
([c8,d0,c6,s3,b0,c0,a0,c5],0x10000004000000000002ff000180000001cc00),
([d2,c7,c6,p5,b0,c0,a0,c5],0x10000000003000000007d00000000000),
([k7,c7,c6,p5,b0,c0,a0,c5],0x10000000006000000001bf0000000001dd00),
([c8,d0,c6,p5,b0,c0,a0,c5],0x1000001bf00004000000180010000000001cc00),
([d6,c7,c6,p5,b0,c0,a0,c5],0x100000000030000002e0018a00000000000),
([d2,c7,c6,g9,b0,c0,a0,c5],0x100000030003000000007d00000000000),
([d2,c7,c6,k3,b0,c0,a0,c5],0x100000030000000600007d00000000000),
([c8,d0,c6,g9,b0,c0,a0,c5],0x1000000400040000000010000000001cc00),
([c8,i7,c6,g9,b0,c0,a0,c5],0x100000010010100000000100000000038e00),
([d6,c7,c6,g9,b0,c0,a0,c5],0x1000000300030000000018a0000000006800),
([j4,c7,c6,g9,b0,c0,a0,c5],0x10000001001010000000010000000001bd00),
([c8,d0,c6,k3,b0,c0,a0,c5],0x1049c0000040000000000010000000001cc00),
([d6,c7,c6,k3,b0,c0,a0,c5],0x100000030000000000018a00000000000),
([c8,i5,c6,k3,b0,c0,a0,c5],0x1000001010000000000010000000002ed00),
([j5,c7,c6,k3,b0,c0,a0,c5],0x10000010100000000000100000000019e00),
([d2,c7,c6,b0,w7,c0,a0,c5],0x10000070000000000006a0000007003e000),
([d2,c7,c6,b0,o0,c0,a0,c5],0x1000000000000000006a00000000000),
([c7,c6,d1,b0,o0,c0,a0,c5],0x1003e0580060004c003e0000006003e00002d07d00006a0),
([d2,c7,c6,b0,s2,c0,a0,c5],0x10000000000000000000000000000),
([d2,c7,c6,d1,d7,c0,a0,c5],0x100000000290000000006a0006a00060003e00),
([c7,c6,d1,b0,d7,c0,a0,c5],0x1003e000000300000000600000006a00006a0),
([c7,c6,f2,b0,d7,c0,a0,c5],0x100000000030000000000000000003b0),
([c7,c6,f7,b0,d7,c0,a0,c5],0x1000000000000000000000001d00000),
([c7,c6,b0,w7,d7,c0,a0,c5],0x1003e0000002d000003e003e0600000006a00000),
([c7,c6,b0,C0,d7,c0,a0,c5],0x10000000000000600000000000003b00),
([c7,c6,b0,C1,d7,c0,a0,c5],0x1000000000000000000000001d00000),
([d6,c7,c6,b0,w8,c0,a0,c5],0x10000020000000000001ac0000001069069000),
([d6,c7,c6,b0,q0,c0,a0,c5],0x1000000000000000001ac00000000000),
([c7,c6,d1,b0,q0,c0,a0,c5],0x100690001069004c000000000000002d018a00001ac0),
([d6,c7,c6,b0,x2,c0,a0,c5],0x10000000000000000000000000000),
([c7,c6,d1,b0,f9,c0,a0,c5],0x1006900000000001000000000001ac00001ac0),
([c7,c6,f2,b0,f9,c0,a0,c5],0x1000000000000000000000000000390),
([c7,c6,f7,b0,f9,c0,a0,c5],0x10000000000001000000000001d00000),
([c7,c6,b0,w8,f9,c0,a0,c5],0x10000000010000000000000001ac00000),
([c7,c6,b0,C6,f9,c0,a0,c5],0x1000000000000000000000000003900),
([c8,c7,c6,b0,P7,c0,a0,c5],0x100000000000000000404050040000000),
([c8,d0,c6,b0,Q0,c0,a0,c5],0x10004e004e000000000000107807800001cb00000),
([c8,d0,c6,b0,h7,c0,a0,c5],0x10004e004e0000000000004e078000001cb00000),
([c8,c6,d1,b0,h7,c0,a0,c5],0x10019d0001019d004c0019d078040000004c0004c02d019d002d019d01cb419d02d),
([c8,d0,c6,b0,m9,c0,a0,c5],0x1000000000000000001804be0000000000),
([c8,c7,c6,b0,m9,c0,a0,c5],0x100000000000000000180405000000000),
([c8,c7,c6,b0,e8,e7,a0,c5],0x1003c000000000000002001ad0000001e90000),
([c8,c7,c6,b0,v2,c0,a0,c5],0x10005e000005e018d030200000205e01ab01c001de0205e0001ab01ab01de),
([c8,c7,c6,b0,m6,c0,a0,c5],0x100190001f002b9000001f000001f002cc00001f001c8000),
([c8,c7,c6,b0,e8,g4,a0,c5],0x100070000070000000006d00000000000),
([c8,c7,c6,b0,E0,c0,a0,c5],0x10007007000018d03000000029f00000039900039900),
([c8,c7,c6,b0,S7,c0,a0,c5],0x10000010000000000004bb0000001c800000),
([c8,k9,c6,b0,e8,c0,a0,c5],0x100003c02d0000000000001b0000005a900000),
([d2,c7,c6,b0,e8,c0,a0,c5],0x100003c07000000000000498000000700000),
([j3,c7,c6,b0,e8,c0,a0,c5],0x100003c070000000000003ab000000700000),
([c8,d0,c6,b0,e8,c0,a0,c5],0x1000200182d0000000200000200000069a00000),
([d6,c7,c6,b0,e8,c0,a0,c5],0x1000002d00000002000004af000000200000),
([c8,c7,c6,b0,S1,c0,a0,c5],0x1000001f002b9000001f000001f002cc00001f001c8000),
([c8,c7,c6,b0,S9,c0,a0,c5],0x1000000000000000004bb00000000000),
([c8,d0,c6,b0,p6,c0,a0,c5],0x1000001800019000000000200000000000),
([d6,c7,c6,b0,p6,c0,a0,c5],0x1000000000000000004af00000000000),
([c8,c7,c6,b0,D5,c0,a0,c5],0x10000000000005e005e00205e001c00005e00000),
([c8,c7,c6,b0,R7,c0,a0,c5],0x100000000000060000029f0000002ec00000),
([c8,k9,c6,b0,u2,c0,a0,c5],0x100000000000000000003b00000038d000),
([j3,c7,c6,b0,u2,c0,a0,c5],0x100000000000000000003b0000001fe000),
([c8,c7,c6,d1,k1,c0,a0,c5],0x10000000201f00001f000001f0001a2cc0001f0001c800),
([c8,r7,c7,b0,f6,c0,a0,c5],0x10000001de00000040400007b01ab0000000000),
([c8,T8,c7,b0,f6,c0,a0,c5],0x10000001de001d8000040400007b01ab0000000000),
([c8,d0,c7,b0,f6,c0,a0,c5],0x100000000180000180400001801ab0000000000),
([c8,c7,e5,b0,f6,c0,a0,c5],0x1000000000003c05e0000205e00004005e00000),
([c8,c7,c6,b0,T0,c0,a0,c5],0x1000000000000000001ec00000000000),
([e9,c7,c6,b0,f6,c0,a0,c5],0x10000001de00000000000404000007b00000),
([c8,c7,l8,b0,f6,c0,a0,c5],0x1000000200000001ab00001ec00000000000),
([c8,d0,c6,b0,f6,c0,a0,c5],0x1000000200180000180200001800000000000),
([d6,c7,c6,b0,f6,c0,a0,c5],0x10000002000000000002e00000000000),
([c8,c7,c6,b0,S2,c0,a0,c5],0x100000070002b90005c0019001905c001c00005c002ec000),
([c8,c7,c6,f7,k1,c0,a0,c5],0x10000002b9005c070005c00019005c0000005c0002ec00),
([c8,c7,e5,b0,f5,c0,a0,c5],0x100000000000010000029f0000002ec00000),
([c8,d0,e5,b0,d9,c0,a0,c5],0x1000005f05f005f05f003c01b000001b0000001a90001a900),
([c8,c7,n4,b0,f5,c0,a0,c5],0x100000000000000001901a8000018f001a800002ac0),
([e9,c7,c6,b0,f5,c0,a0,c5],0x10000000000000000018f00000018f00000),
([c8,d0,c6,b0,f5,c0,a0,c5],0x10000018000000019000001b00000000000),
([d6,c7,c6,b0,f5,c0,a0,c5],0x1000000000000000001d00000000000),
([c8,c7,c6,b0,R4,c0,a0,c5],0x10000007001b000001b00001b00000000000),
([c8,c7,b0,v2,f6,c0,a0,c5],0x10005e020003c05e00005e018d0030205e01ab01de0400205e001ab001ab01de),
([c8,c7,c6,m6,k1,c0,a0,c5],0x10019002b9000201f00001f000001f0002cc0001f0001c800),
([c8,c7,b0,E0,f5,c0,a0,c5],0x10001b000001a810000018d0030029f00000039900003990),
([c8,c7,b0,T9,f6,c0,a0,c5],0x100000020001ab0001ec000001ec00000000000),
([c8,c7,c6,D6,k1,c0,a0,c5],0x10000002b9005c070005c00019005c0000005c0002ec00),
([c8,c7,b0,U8,f5,c0,a0,c5],0x10000000001a80000001a801901a800018f1a8001904ce0004ce04ce019),
([c8,c6,b0,m5,d9,c0,a0,c5],0x1000019006d00000000001e006d0000000000),
([c8,c7,c6,b0,U5,e4,a0,c5],0x10000010000010000190019010104b10001903fe03fe03fe03fe01901),
([c8,c7,c6,b0,e7,h9,a0,c5],0x1000000299000480002990029901b020299002990002029900299019b0705b),
([c8,c7,c6,b0,e7,m7,a0,c5],0x100000000000000002000000000000),
([c8,k9,c6,b0,e7,c0,a0,c5],0x1000000000000000000000000038d000),
([g5,d0,c6,b0,e7,c0,a0,c5],0x1000000000580000000018801aa018800001880018805800),
([d2,d0,c6,b0,e7,c0,a0,c5],0x100000000058000000001b8001b800001b8001b805800),
([n7,c7,c6,b0,e7,c0,a0,c5],0x100000000000000000001df000000000),
([j3,c7,c6,b0,e7,c0,a0,c5],0x100000000000000000003b000000000),
([d6,d0,c6,b0,e7,c0,a0,c5],0x100000000058000000001bb001bb00001bb001bb0200),
([c8,i7,c6,b0,e7,c0,a0,c5],0x10000000001000000001dc001dc00001dc002e802e800),
([c8,k2,c6,b0,e7,c0,a0,c5],0x10000000000000000000000000398000),
([j4,c7,c6,b0,e7,c0,a0,c5],0x1000000000000000000028000000000),
([j7,c7,c6,b0,e7,c0,a0,c5],0x1000000000000000000039000000000),
([d2,c7,c6,b0,C3,c0,a0,c5],0x1000000000000000000000000038000),
([d6,c7,c6,b0,C8,c0,a0,c5],0x100000000000000000000000002e000),
([c8,d0,c6,b0,D1,c0,a0,c5],0x10000000007f000000003a03a03a00002e80002e800),
([c8,c7,c6,b0,Q3,c0,a0,c5],0x101bf0100000004803000001002dc002dc00001ef001ef01ef00),
([c8,c7,c6,b0,l9,g4,a0,c5],0x10007000000000000006f00000000000),
([c8,c7,c6,b0,E3,c0,a0,c5],0x100000000060300000005e0000005e0003fc00),
([d2,c7,c6,b0,l9,c0,a0,c5],0x100003c00000603000000058d00000059000600),
([c8,c7,c6,b0,S8,c0,a0,c5],0x10000000001000000005980000001ef0001ef00),
([k7,c7,c6,b0,l9,c0,a0,c5],0x100003c0000060600000003bc00000059000600),
([c8,d0,c6,b0,l9,c0,a0,c5],0x10000000002c04000002c00100000059c00059c00),
([d6,c7,c6,b0,l9,c0,a0,c5],0x10000000002c03000002c0058f0000001000100),
([c8,c7,c6,b0,e4,g4,a0,c5],0x100010001000480000190001904a04b04a0001902a028f02a02a01904a),
([c8,c7,c6,b0,E4,c0,a0,c5],0x1000001f0000000000001f003fd00001f003cd000),
([d2,c7,c6,b0,e4,c0,a0,c5],0x1002a1902a03c02a0000003d0000002a9002a9000029004c000),
([c8,c7,c6,b0,V1,c0,a0,c5],0x10000000004800007000038b0038b00003ce003ce03ce00),
([c8,d0,c6,b0,e4,c0,a0,c5],0x1001cf1901d91cf001cf000000001cf5f00001004c00001cf001cf000),
([d6,c7,c6,b0,e4,c0,a0,c5],0x1002a1902a002a0000000000002ab002ab00001004c000),
([c8,c7,c6,b0,x4,c0,a0,c5],0x10028b028b0028b0000000000003fa00000028b00000),
([c8,c7,c6,b0,Q6,c0,a0,c5],0x10001001000003000001003aa00000038c00038c00),
([d2,c7,c6,b0,h9,c0,a0,c5],0x10007007000060300000001db0000007000600),
([c8,c7,c6,b0,S0,c0,a0,c5],0x10000000001900018b0000018b00000018b00038c00),
([c8,d0,c6,b0,h9,c0,a0,c5],0x100020020000040020001b0020000003b80003b800),
([c8,i7,c6,b0,h9,c0,a0,c5],0x100070070000601000000070000005b90005b900),
([d6,c7,c6,b0,h9,c0,a0,c5],0x1000200200004c030020004c004b80000002000200),
([j4,c7,c6,b0,h9,c0,a0,c5],0x10007007000060100000003bd0000007000700),
([d2,c7,c6,b0,m7,c0,a0,c5],0x10000020000000000003df000000600000),
([c8,c7,c6,b0,U2,c0,a0,c5],0x100005000018b00000000018b00000000000),
([c8,d0,c6,b0,m7,c0,a0,c5],0x10002002000000005f0000100000069c00000),
([c8,k2,c6,b0,m7,c0,a0,c5],0x100000100000000000010000006ba00000),
([d6,c7,c6,b0,m7,c0,a0,c5],0x10000020000000000004b9000000100000),
([j7,c7,c6,b0,m7,c0,a0,c5],0x10000010000000000003be000000100000),
([c8,c7,c6,b0,x5,c0,a0,c5],0x10003c900700000000000038a0000003c900000),
([d2,c7,c6,b0,j8,c0,a0,c5],0x100000000000002ce00002fb000000700000),
([c8,d0,c6,b0,j8,c0,a0,c5],0x10000000002c0000200003a0000005a80005a800),
([d6,c7,c6,b0,j8,c0,a0,c5],0x10000000002c00002ce00004ba0000004d000100),
([c8,i5,c6,b0,j8,c0,a0,c5],0x100000000010000200003a0000005c80005c800),
([j5,c7,c6,b0,j8,c0,a0,c5],0x1000000000100002ce00003bf0000004d000100),
([c8,c7,c6,b0,l4,c0,a0,c5],0x10002992cf002cf00001030000002028902cf01c000202cf0002cf00289),
([c8,c7,c6,b0,v3,c0,a0,c5],0x10002db002db0000000000002bd0000002db00000),
([c7,c6,b0,d7,e7,c0,a0,c5],0x100000000000003e000003e0000580003b000),
([c7,c6,b0,f9,e7,c0,a0,c5],0x10000000000000000000000200039000),
([c7,c6,b0,d7,g4,c0,a0,c5],0x100000000000019000000000006a00000),
([c7,c6,b0,f9,g4,c0,a0,c5],0x100000100000001000000000001ac00000),
([c8,c7,b0,f5,e7,c0,a0,c5],0x10000000001b01a80004800001a80029f00001a800399003990),
([c8,c7,b0,d9,l9,c0,a0,c5],0x100029a03c0000000010103002c01fb029a00002c029a000029a01fb),
([c8,c7,c6,k1,g4,c0,a0,c5],0x10000018b000019070018b0000018b00000018b00038c00),
([c8,c7,b0,f6,g4,c0,a0,c5],0x10000018b000000018b0000018b00000000000),
([c8,c7,b0,d9,h9,c0,a0,c5],0x1004bf01b00100000004c0603001b02c8000004c04bf00004bf02c8),
([d2,c7,c6,b0,c0,u7,a0,c5],0x10000000000000000000000000000),
([d6,c7,c6,b0,c0,u8,a0,c5],0x10000000000000000000000000000),
([c8,d0,c6,f2,b0,g8,a0,c5],0x10000003ae00000003ae00002ca00000000019a00),
([c8,d0,c6,b0,c0,q3,a0,c5],0x100000000007f000000018001bc04e000180002e800),
([c8,c7,c6,b0,c0,Q7,a0,c5],0x106b00000000000000006b0000006b01ef001ef00),
([c8,c7,c6,b0,c0,Q8,a0,c5],0x1000000000000000003aa00000000000),
([c8,c7,c6,b0,c0,T1,a0,c5],0x100000000005800000001ec0000001ec0001ef00),
([c8,d0,c6,b0,c0,t7,a0,c5],0x1000000000000000001800000000000),
([d6,c7,c6,b0,c0,t7,a0,c5],0x1000000000000000002e00000000000),
([c8,c7,c6,b0,e4,U4,a0,c5],0x100190190000000019000001902904b04c00005be005be000),
([c8,c7,c6,b0,c0,S3,a0,c5],0x10000000000000000018b00000000000),
([c8,d0,c6,b0,c0,p8,a0,c5],0x10001800000000000000200000000000),
([d6,c7,c6,b0,c0,p8,a0,c5],0x1000000000000000004b800000000000),
([c8,c7,c6,b0,c0,E1,a0,c5],0x100000000004800000005c0000005c03ce003ce00),
([c8,c7,c6,b0,c0,U3,a0,c5],0x10000000018b00000000018b00000000000),
([c8,c7,c6,b0,e8,h8,a0,c5],0x1000000700000000002001ad0000001e90000),
([c8,i7,c6,b0,c0,j0,a0,c5],0x1000001dc01dc0001dc00000007b070281dc0000204c804c8004c8007),
([j4,c7,c6,b0,c0,j0,a0,c5],0x10000000000000000200280000001bd0000),
([c8,k2,c6,b0,c0,w5,a0,c5],0x1000000000000000000390000003980000),
([j7,c7,c6,b0,c0,w5,a0,c5],0x1000000000000000000390000001f80000),
([c7,c6,b0,d7,c0,h8,a0,c5],0x10000003e000000000000002e900003b0000),
([c7,c6,b0,f9,c0,h8,a0,c5],0x100000069000000000000001be0000390000),
([c8,d0,c6,b0,c0,h8,a0,c9],0x102fd000000000002fd0001b00028000002fd0005d00),
([c7,c6,d1,b0,c0,a0,e6,c5],0x100005900006000060629000600059000001fc0001fc0),
([c7,c6,C2,b0,c0,a0,e6,c5],0x10000000000000000000700380000000),
([c7,c6,f7,b0,c0,a0,e6,c5],0x1000000000000018e000000000001d0000),
([c7,c6,b0,d7,c0,a0,e6,c5],0x100000000380070000600000000000000),
([c7,c6,b0,d9,c0,a0,e6,c5],0x10000000038007000000000000000000),
([c7,c6,b0,C3,c0,a0,e6,c5],0x1000000020000000007000590002000000),
([c7,c6,b0,g4,c0,a0,e6,c5],0x100000000070000000000000001fc0000),
([c7,c6,b0,c0,a0,C5,e6,c5],0x1000000000000000000380000000000),
([c7,c6,b0,d9,c0,a0,s4,c5],0x1000000001fe007000000000000000000),
([c7,c6,d1,b0,c0,a0,g0,c5],0x100004d0000010001010000000002c0028c00028c0),
([c7,c6,C7,b0,c0,a0,g0,c5],0x10000000000000000000000000000),
([c7,c6,f7,b0,c0,a0,g0,c5],0x100000000000019e01000000000001d0000),
([c7,c6,b0,f9,c0,a0,g0,c5],0x1000000002e001000000000000000000),
([c7,c6,b0,d9,c0,a0,g0,c5],0x100000000002000000000000000000),
([c7,c6,b0,C8,c0,a0,g0,c5],0x100000000000000000000002000000),
([c7,c6,b0,g4,c0,a0,g0,c5],0x10000000004d00000000000000028c0000),
([c8,c6,b0,d9,c0,a0,s5,c5],0x101b00000003b28a001b0000001e0005a000000000),
([c8,c6,b0,e8,d9,a0,d3,c5],0x101b0001b01ad000000000001e00006d00000000),
([c8,k8,c6,b0,c0,a0,e0,c5],0x1001003bb03bb00400001a0000401a202c01bf01a0001a01a028d0028d01a028d),
([c8,c6,b0,d9,c0,a0,e0,c5],0x1001b006d06d001b020182d01b04001b0001b01b01b06d00401b003b001b03b01b),
([c8,k8,c6,b0,c0,a0,e3,c5],0x1028d000000000000000201010000001fd001fd001eb),
([c8,e5,c6,b0,c0,a0,e3,c5],0x100000000029d018c0002001b0201010000001fd001fd00),
([c8,D2,c6,b0,c0,a0,e3,c5],0x101a000000058029d000159902900018000000001fd001fd00),
([c8,l8,c6,b0,c0,a0,e3,c5],0x100000000029d000000002b020000001fd001fd00),
([c8,c6,t8,b0,c0,a0,e3,c5],0x1000000000002010100000200000019a0019a00),
([c8,c6,d1,b0,c0,a0,e3,c5],0x100001bc0101d900101002010100000018c00207f0101bc001bc01eb1bc0),
([c8,c6,s3,b0,c0,a0,e3,c5],0x10400000000101018001010005800001b107f0102ff002ff02ff058),
([c8,c6,f7,b0,c0,a0,e3,c5],0x10000000000002b01000000001b0005d005d01eb0),
([d2,c6,b0,d7,c0,a0,d3,c5],0x1000000003b006a00006a001d0001a0001d03b006a000),
([d6,c6,b0,f9,c0,a0,d3,c5],0x10000000039001ac0000000000000390058e0001a),
([c8,c6,b0,t9,c0,a0,e3,c5],0x10000000018018010000000000000019a0000),
([c8,c6,b0,d9,c0,a0,e3,c5],0x103b000000058018020000001b0101b01b0000068f0000),
([d2,c6,b0,d9,c0,a0,d3,c5],0x101b00000003b004980000001e0001a000000000),
([c8,c6,b0,f5,c0,a0,d3,c5],0x1018f0000001e01e18f01e029f00000401e018f01e1a8029f00401d018f018f001e018f01d),
([c8,c6,b0,w3,c0,a0,d3,c5],0x1000000001a004bb0000001d000198000000000),
([j3,c6,b0,d9,c0,a0,d3,c5],0x101b00000003b003ab0000001e0001a000000000),
([d6,c6,b0,d9,c0,a0,d3,c5],0x101b00000003b004af0000001b0001a000000000),
([c8,c6,b0,D1,c0,a0,e3,c5],0x100000001800180000101010000010020101bc001eb01bc02),
([c8,c6,b0,g4,c0,a0,e3,c5],0x1000000002b03a000010000000200001bc0001bc0),
([d2,c6,b0,c0,a0,e6,d3,c5],0x1001d000000000000001d001e001a001d0490001fc00),
([d6,c6,b0,c0,a0,g0,d3,c5],0x1002e00000000000000001a000002b00028c001a),
([c8,c6,b0,c0,a0,e0,e3,c5],0x101800018000003a00044e007f0001a202000000018002b0),
([c8,c7,c6,d1,b0,e7,f3,c5],0x1002c004801f01f01ba001f0000004801ba019f01f048048001ba04801f04804801ba019f),
([c8,c7,c6,b0,c0,a0,Q9,c5],0x100000100000000000006b0000018900000),
([c8,c7,c6,b0,c0,h8,n9,c5],0x1000001bf06b0006b00006b0001bf001a6b00001be02ea06b002ea01be01be),
([c8,d0,c6,b0,c0,a0,n9,c5],0x1001bf00000000000001d80001000001a901a9001a900),
([c8,c7,b0,d9,c0,a0,n9,c5],0x10000010000003000001d8004000006800000),
([c8,c6,b0,c0,a0,d3,n9,c5],0x10101bf01c06b100002dc006b006b0040001e019801980001a019801a019800401a),
([c8,c7,e5,d1,b0,a0,d8,c5],0x1000060000606000000601c9006f006f00001c8001c800),
([c8,c7,c6,b0,c0,a0,R8,c5],0x10000000030018c0005e001b0005e0000005e002ea00),
([c8,d0,c6,b0,c0,a0,s9,c5],0x100000000405f0000001b00010000001a9001a900),
([c8,c7,b0,d9,c0,a0,s9,c5],0x100000000000000001b001fb000000680000),
([c8,c7,k8,b0,c0,a0,i0,c5],0x100000000000006b01be00006b0000000002eb0),
([c8,c7,e5,b0,c0,a0,i0,c5],0x1000000000060005e001be0005e0000005e002ea00),
([e9,c7,c6,b0,c0,a0,i0,c5],0x10000000000000000007b0000007b0000),
([c8,d0,c6,b0,c0,a0,i0,c5],0x10001800000000001800000180000000000),
([d6,c7,c6,b0,c0,a0,i0,c5],0x10000000000000000002e0000000000),
([c8,c7,d1,b0,c0,a0,i0,c5],0x100000600001f000601f000001f0003ee6af0001f003fc02eb3fc0),
([c8,c7,V6,b0,c0,a0,i0,c5],0x100000000000006b0600006b0000000002eb0),
([c8,c7,c6,b0,c0,a0,S5,c5],0x1000001000000000000020000000000),
([c8,c7,c6,b0,e4,a0,d8,c5],0x1019101f00011902900000000005804b01f029000005af05af000),
([c8,d0,e5,b0,c0,a0,d8,c5],0x1000000005f001c903c000000020000001a9001a900),
([c8,d0,c6,b0,c0,a0,r9,c5],0x100000000000000000020000000000),
([e9,n6,c6,b0,c0,a0,d8,c5],0x100000000000000000028a0000004900001dd),
([g5,d0,c6,b0,c0,a0,d8,c5],0x10000000000000000002900000019c0000),
([e9,d0,c6,b0,c0,a0,d8,c5],0x10000000000000000002905900000490000),
([d2,d0,c6,b0,c0,a0,d8,c5],0x100000000000000000020000000000),
([k7,d0,c6,b0,c0,a0,d8,c5],0x100000000000000000020000000000),
([d6,d0,c6,b0,c0,a0,d8,c5],0x100000000000000000020000000000),
([c8,k2,c6,b0,c0,a0,d8,c5],0x100000000000000000020000000000),
([c8,i5,c6,b0,c0,a0,d8,c5],0x1000000000000000000180000000000),
([c8,d0,t8,b0,c0,a0,d8,c5],0x100000000000000000020000000000),
([c8,c7,b0,E3,c0,a0,i0,c5],0x10000000005e000006060005e0000005e0003fc0),
([c7,c6,b0,d7,c0,a0,d8,c5],0x1000006000000000600000000004f0000),
([c7,c6,b0,s6,c0,a0,d8,c5],0x10000060001dd000000600000000004f0000),
([c7,c6,b0,f9,c0,a0,d8,c5],0x1000001000000000000000000020000),
([c8,c7,b0,e8,c0,a0,d8,c5],0x1000029a0029a03c000000706002001fb029a00020029a00029a01fb),
([c8,c7,b0,B5,c0,a0,d8,c5],0x10000000000000000000000000000),
([e9,c7,b0,d9,c0,a0,d8,c5],0x1000001fb0004001fb0000000003ed000000000),
([c8,d0,b0,d9,c0,a0,d8,c5],0x1000002c00018018020001d8000001b0000000000),
([d6,c7,b0,d9,c0,a0,d8,c5],0x1000002c0002e002000000000000000000),
([c8,c7,b0,h9,c0,a0,d8,c5],0x100003ca00299000000006002002fc00002003ca0003ca02fc),
([c8,d0,c6,b0,g8,a0,d8,c5],0x100000000000000000019c0000000000),
([c7,c6,b0,c0,a0,g0,d8,c5],0x1000000001000000000000000002e000),
([c8,c7,c6,b0,c0,n8,d8,c5],0x10000000000000000004de0000000000),
([c8,c6,b0,c0,a0,e0,d8,c5],0x102002018001806f06f06f004f042d002da00200201806f01b02020018004902),
([c8,c6,b0,c0,a0,d3,r9,c5],0x105001c0000059800004005a001d01e000198001a01a01a0198001980198),
([c8,c6,b0,c0,a0,e3,d8,c5],0x1010180100000100001005800200290180201b0202029049e0049e02),
([d2,c6,b0,c0,a0,d3,d8,c5],0x101e0201e0000058d00007d005a001e0049001a001a0049038004f0),
([k7,c6,b0,c0,a0,d3,d8,c5],0x101e0201e000003bc00001bf005a001e0049001a001a0049038004f01e),
([d6,c6,b0,c0,a0,d3,d8,c5],0x1020201c0000058f000018a005a0020049001a0001a04902e00201a),
([c8,b0,d9,c0,a0,d3,d8,c5],0x101e01b0000001fb0000503ed001fb0000000000000),
([c7,c6,b0,c0,a0,g0,P5,c5],0x1000000001000000000000000001000),
([c8,d0,c6,b0,c0,a0,D0,c5],0x100000000000000000010000000000),
([c8,c6,b0,c0,a0,e0,P9,c5],0x1028000202020000004200006c0002001b00002800280),
([c8,c6,b0,c0,a0,e3,D0,c5],0x10102000000100001001000059910001020101059a0059a02),
([c8,c7,c6,b0,c0,a0,T7,c5],0x10001f0001f0001f0000018c0001c3fd01f000003cd01f003cd00),
([c8,c7,c6,b0,e4,a0,f3,c5],0x101ed01002cb001f001f01f0001902900004a01f04a0002902a01f02a02a02904a),
([c8,c7,c6,b0,c0,a0,x6,c5],0x100000000030000700004040000030300300),
([d2,c7,c6,b0,c0,a0,f3,c5],0x10029002a02902a0003000290602a0002a902a90000290290290029002a9),
([c8,d0,c6,b0,c0,a0,f3,c5],0x101ed02c001cf001cf0004000000004e107f101cf00001cf01cf001cf00),
([d6,c7,c6,b0,c0,a0,f3,c5],0x1002c002a02902a000300002900002ab02ab00000102c102a0102902ab),
([c8,c7,c6,b0,c0,d8,f3,c5],0x100103029e0290600030060290029e06002df0000029029e060029e0602df),
([c8,c7,c6,b0,e4,a0,j6,c5],0x1000102b80100001ce00019000000000004cb04cb04cb000),
([c8,c7,c6,b0,c0,a0,i8,c5],0x10003004c00002fe0001900001901c0000005bb05bb0000),
([c8,c7,c6,d1,c0,a0,m8,c5],0x10000000001f0000000001f003fd00001f003cd00),
([c8,c7,c6,d1,e4,a0,d4,c5],0x100002b8000000000000001f04a04a00001f02a02a00),
([c8,c7,c6,d1,c0,a0,g6,c5],0x100000101ce030303000000000400300030300300),
([d2,c7,c6,d1,c0,a0,d4,c5],0x100002a0002000000000002a9002a90000004c00),
([c8,d0,c6,d1,c0,a0,d4,c5],0x100001cf001d9020018000005f0190001004c00001cf001cf00),
([d6,c7,c6,d1,c0,a0,d4,c5],0x100002a0002000000000002ab002ab00001004c00),
([c8,c7,c6,p5,c0,a0,d4,c5],0x1006b00006ac020003000006b01bf0040000006b00300),
([e9,c7,c6,b0,c0,a0,g6,c5],0x10000000000000000001b9000001b901b900400),
([d2,c7,c6,b0,c0,a0,g6,c5],0x10000000000000000001d0000018e018e0000),
([c8,d0,c6,b0,c0,a0,g6,c5],0x10000000000000000001000005d05d005d00),
([d6,c7,c6,b0,c0,a0,g6,c5],0x10000000000000000001d0000010100100),
([c8,c7,c6,b0,c0,a0,g6,c5],0x1000000000000000000400000305c00300),
([c8,c7,c6,b0,c0,a0,l5,c5],0x1000001058b020302fe03000007a3001c0400000303003004),
([c8,c7,c6,k3,c0,a0,d4,c5],0x1005c000106b8050003004ec0007a3000400000305c003004),
([c8,c7,c6,e8,c0,a0,d4,c5],0x100001da7001da020000007000003ac0000001da0000),
([c8,c7,c6,p6,c0,a0,d4,c5],0x100000007a00007a007a00019003ac0000001da0000),
([c8,c7,b0,f5,c0,a0,g6,c5],0x10000000019000000000040000030300030),
([c8,c7,b0,f5,c0,a0,d4,c5],0x100000100019000001a803007e004007e0002ac030000),
([c8,c7,c6,E4,c0,a0,m8,c5],0x10000000001f0000000001f003fd00001f003cd00),
([c8,c7,c6,m7,c0,a0,d4,c5],0x1000038f00038f000000000004bc00000038f0000),
([c8,c6,b0,e4,o6,a0,d4,c5],0x100001904b04b02b80000003b904b04a0039a004b00004b04b004b00),
([c7,c6,b0,c0,a0,e6,d4,c5],0x100000000290029e000000000000000000),
([c7,c6,b0,c0,a0,g0,d4,c5],0x1000000001004ed0000010000000000000),
([c8,c6,b0,c0,a0,e0,d4,c5],0x102004e0182c007f04a04a04a018042004e01804a001a2d002da001b007c0018007c0),
([c8,c6,b0,c0,a0,d3,g6,c5],0x10501b901c01d000038b005c005c00404001e005c4f0001d01b901b901b9001b901d),
([c8,c6,b0,e4,a0,d3,d4,c5],0x10004b01000004b00004b01f01f005a005a00004b0004b00),
([c8,c6,b0,c0,a0,e3,d4,c5],0x10018001810000100184bd00010180100005800001eb0018698000),
([d2,c6,b0,c0,a0,d3,d4,c5],0x1000000002a9000007c03802a9001a005a05a00000000),
([d6,c6,b0,c0,a0,d3,d4,c5],0x101d0007f00002ab000007c02e02ab00005a000000000),
([c8,c6,d9,c0,a0,d3,d4,c5],0x1001b001b00000000503ac0503ac01b0005a05a00000000),
([c8,c7,d9,c0,a0,d8,d4,c5],0x1007a00000001069e000500701d80001d8000000000),
([c8,c6,b0,c0,d3,d8,d4,c5],0x10010198402da02bf0005a02df005a0041bf02bf02df04f05a002bf05a05a05a02bf05a02bf002bf05a),
([c7,c6,b0,c0,a0,e6,s0,c5],0x1000000007000000060000000000000),
([c7,c6,b0,c0,a0,g0,w9,c5],0x1019e0000000100000000000000000000),
([c8,c6,b0,c0,a0,e0,C9,c5],0x100002c04e000078000004e0001a2000000003900390),
([c8,c6,b0,c0,a0,e3,Q1,c5],0x102b04e000000104a800000000000000004fc000),
([c8,c7,c6,b0,e8,a0,D3,c5],0x1070002000018d0700007000201ad0700002005ab005ab0707),
([c8,c7,c6,b0,c0,a0,D3,c5],0x1000028b07000000000002d01c03fa00002d0028b0028b0703fa),
([c8,c7,c6,b0,c0,a0,R3,c5],0x10000000000000000001d0000000000),
([c8,c6,b0,c0,a0,d3,B3,c5],0x101d02d0000003fa000000001e00005a00000000),
([c8,c7,b0,c0,a0,d4,q7,c5],0x1000190000002ae000001a8007e07e00000003ff03ff000),
([d2,c7,c6,b0,c0,a0,p9,c5],0x1000000000190000000002fb00000070000),
([c8,d0,c6,b0,c0,a0,p9,c5],0x1000000000190000000003a0000005d005d00),
([d6,c7,c6,b0,c0,a0,p9,c5],0x1000000000190000000004ba0000004d00100),
([c8,c7,c6,b0,c0,a0,T3,c5],0x100004c90700030100000010201c05bd00002004c9004c90705bd),
([c8,c7,c6,b0,c0,a0,V2,c5],0x100003f90100000000000201c05bf00002003f9003f90205bf),
([c8,c7,c6,b0,c0,d4,p9,c5],0x10003000101907002d8000001901900000019002d8002d801902c9),
([c7,c6,b0,d7,c0,a0,c5,w1],0x100000000000000003ef000000001d0000),
([c7,c6,b0,c0,a0,e6,c5,w1],0x100000000000000003f80000000001d000),
([c8,c7,c6,d1,b0,a0,c5,f8],0x10000190003c805ad00000001901901905b005b00001c8001c800),
([c8,c7,c6,d1,b0,a0,c5,i4],0x1001f002c001f02c02c02c00000002c02c01f003a002c02c01f04d04d003a),
([c8,d0,c6,b0,c0,a0,c5,q6],0x100180200000000000000020000000000),
([c8,Q5,c6,b0,c0,a0,c5,q6],0x1002d000000000000000020000000000),
([c8,c7,b0,d9,c0,a0,c5,q6],0x1000010000000000000040000000000),
([c8,d0,c6,b0,c0,a0,c5,f8],0x1001800000000190003c003c00020000000000),
([c8,R6,c6,b0,c0,a0,c5,f8],0x100200000000190003c003c00020000000000),
([c8,c7,b0,d9,c0,a0,c5,f8],0x10003c0000000033c000003c03c02c8000000680000),
([c8,d0,c6,b0,c0,a0,c5,u3],0x10018018000000000000000180000000000),
([c8,R9,c6,b0,c0,a0,c5,u3],0x100180000000000000000180000000000),
([c8,c7,c6,b0,e4,a0,c5,c9],0x1001004c03d00000000019001901903d03d000005ba05ba000),
([e9,n6,c6,b0,c0,a0,c5,c9],0x10000000000000000000000002800001bd),
([g5,d0,c6,b0,c0,a0,c5,c9],0x10018800000000000000000000000000),
([e9,d0,c6,b0,c0,a0,c5,c9],0x1007b0000000000000000019b00000280000),
([T2,i7,c6,b0,c0,a0,c5,c9],0x10070000000000000000700000070000),
([e9,i7,c6,b0,c0,a0,c5,c9],0x100700000000000000007000000280000),
([d2,d0,c6,b0,c0,a0,c5,c9],0x1001b8000000000000000020000000000),
([d6,d0,c6,b0,c0,a0,c5,c9],0x1001bb000000000000000020000000000),
([j4,d0,c6,b0,c0,a0,c5,c9],0x1002000000000000000020000000000),
([c8,d0,c6,b0,c0,a0,c5,c9],0x10018000000000000000020000000000),
([d6,i7,c6,b0,c0,a0,c5,c9],0x1002000000000000000020000000000),
([c8,k2,c6,b0,c0,a0,c5,c9],0x100000000000000000020000000000),
([c8,i5,c6,b0,c0,a0,c5,c9],0x10018000000000000000020000000000),
([d2,c7,d1,b0,c0,a0,c5,c9],0x100006000600006060000001db0001db0006006060),
([d2,c7,f2,b0,c0,a0,c5,c9],0x100007000007900000000079000280000000),
([d2,c7,g9,b0,c0,a0,c5,c9],0x10000600000060000600004f0000000000),
([d2,c7,b0,d7,c0,a0,c5,c9],0x10000000000000000001d0000000000),
([c7,c6,b0,d7,c0,a0,c5,c9],0x1000060000000000600000000004f0000),
([c7,c6,b0,f9,c0,a0,c5,c9],0x100002000680000000000000000020000),
([c7,c6,b0,u9,c0,a0,c5,c9],0x1000070001bd0000000000000000070000),
([c8,c7,b0,B1,c0,a0,c5,c9],0x10000000000000000001ae0000000000),
([e9,c7,b0,d9,c0,a0,c5,c9],0x100002c80000000400000001ae01ae000001ae0000),
([c8,c7,b0,w3,c0,a0,c5,c9],0x10000000000000000001d0000000000),
([c8,d0,b0,d9,c0,a0,c5,c9],0x10001b01b0000000007e000001b0000000000),
([d6,c7,b0,d9,c0,a0,c5,c9],0x100004c000000000000001b0000000000),
([d2,c7,b0,e7,c0,a0,c5,c9],0x1007900700079079000000000079001db000079007900),
([d2,c7,b0,h9,c0,a0,c5,c9],0x10070000700070060006060001db000000700060),
([c8,c6,b0,c0,a0,d3,c5,q6],0x1001a201a2010003aa00004000001e00198000401a01a01a0198001980198),
([c8,d0,c6,b0,g8,a0,c5,c9],0x1002ca00000000000000000000000000),
([d2,c7,b0,c0,j0,a0,c5,c9],0x1000000070079079000079000207902879000020790790007),
([d2,c7,b0,c0,a0,e6,c5,c9],0x100000000000000000001d000000000),
([c7,c6,b0,c0,a0,e6,c5,c9],0x10038003800070000000000000000007000),
([c7,c6,b0,c0,a0,g0,c5,c9],0x1002e002e00020000000000000000002000),
([c7,c6,b0,c0,a0,v0,c5,c9],0x1001bd0000070000000000000000007000),
([c8,c7,b0,c0,a0,B2,c5,c9],0x1001d007000000000000001af01af0000001af001af0),
([c8,c6,b0,c0,a0,e0,c5,c9],0x100002020200000420200000002001b00002800280),
([c8,c6,b0,c0,a0,o5,c5,c9],0x10002801e1dc001e05b00004f0000001d02801e001e01e280207028002801e28),
([c8,c6,b0,c0,a0,e3,c5,c9],0x100182028021800020000100019000002001b02020059b0059b02),
([c8,c6,b0,c0,a0,v1,c5,c9],0x100728028701e1dc000700001000190000701e001e01e020703cb003cb01e),
([d2,c6,b0,c0,a0,d3,c5,c9],0x1001e2802801e0001db00007d00000002801e7901a01e1a001a02807004f0),
([d6,c6,b0,c0,a0,d3,c5,c9],0x100282028020004b8000018a00000002802001b000280200201d),
([j4,c6,b0,c0,a0,d3,c5,c9],0x1001e2802801e0003bd0000100000002801e001e002802807007028),
([c8,b0,d9,c0,a0,d3,c5,c9],0x1001e01ae1b01e0002c800001e4001e1ae01e01e041e0001b0001e01b01ae01ae001e1d01ae),
([c8,c7,b0,c0,a0,d8,c5,f8],0x1003c03c053c03c000000000003c03c006ab0000006800680),
([c8,c7,b0,c0,a0,r9,c5,c9],0x100000000000000000001d000000000),
([e9,c7,b0,c0,a0,d8,c5,c9],0x100007b0002fc0000000000001af01af000001af000),
([c8,d0,b0,c0,a0,d8,c5,c9],0x100001802fd0020000000000002000000000),
([d6,c7,b0,c0,a0,d8,c5,c9],0x100002e00020000000000002000000000),
([c8,b0,c0,a0,d3,d8,c5,c9],0x1006e001e1af01af201af06e00002fc00000001e004f001e0201e1d01af06e001af),
([c8,c7,c6,c0,a0,m8,c5,c9],0x100000000000000000006e000000000),
([c8,c7,c6,c0,a0,D7,c5,c9],0x100007a000700000007a007a019006e0000006e000),
([d2,c7,b0,c0,a0,d4,c5,c9],0x10019000004c003d0000079007e07e00000000000),
([c8,c7,d9,c0,a0,d4,c5,c9],0x1007a007a0004c0000000007a07e001b00000069f000),
([c8,c7,c6,b0,e8,a0,c5,D4],0x1003c03c000203e3c00203c803c003c0003c03c02038a0003c03c05ac005ac03c04e),
([c8,c7,c6,b0,e8,a0,c5,d5],0x10000703c0000200000000020000000000),
([d2,c7,c6,b0,c0,a0,c5,i3],0x100000000020000000003df0000000000),
([c8,d0,c6,b0,c0,a0,c5,i3],0x100180000000200000000020000000000),
([c8,D9,c6,b0,c0,a0,c5,i3],0x10020000000200000000020000000000),
([d6,c7,c6,b0,c0,a0,c5,i3],0x100000000020000000004b90000000000),
([D8,c7,c6,b0,c0,a0,c5,i3],0x100000000020000000003be0000000000),
([c8,c7,c6,b0,c0,a0,c9,i3],0x1000000003020000000004f80000000000),
([e9,c7,c6,b0,c0,a0,c5,p7],0x1000003ba00007b000000000403ba000007b0000),
([d2,c7,c6,b0,c0,a0,c5,p7],0x1000003ba0000380000020000380000000000),
([c8,d0,c6,b0,c0,a0,c5,p7],0x10001800000018000000000180000000000),
([c8,U1,c6,b0,c0,a0,c5,p7],0x100000000018000000000180000000000),
([d6,c7,c6,b0,c0,a0,c5,p7],0x10000000002e0000000002e0000000000),
([U0,c7,c6,b0,c0,a0,c5,p7],0x10000000002e0000000002e0000000000),
([c8,c7,c6,b0,c0,a0,c5,S4],0x10000100000200000000040000000000),
([c8,c7,c6,g9,c0,a0,c5,f4],0x1002fe00100000200000000040000000000),
([c8,c7,b0,f6,c0,a0,c5,f4],0x100001000000000000000000000000),
([c8,c7,b0,f5,c0,a0,c5,f4],0x1001a8000000000000000040000000000),
([c7,c6,b0,c0,a0,e6,c5,f4],0x100000006000000000000000000000),
([c7,c6,b0,c0,a0,g0,c5,f4],0x1002e000001000000000000000000000),
([c7,c6,b0,c0,a0,x9,c5,f4],0x1001f8000001000000000000000000000),
([c8,c7,c6,b0,c0,a0,c5,D4],0x100500003c9000203c80003c0000038a03c9000000003c038a),
([c8,c6,b0,c0,a0,e0,c5,f4],0x10000202000000000200202000000003900390),
([c8,c6,b0,c0,a0,q1,c5,f4],0x10000000780000000005a000000000000),
([c8,c6,b0,c0,a0,e3,c5,f4],0x1001800180001000000000000000000699000),
([c8,c6,b0,c0,a0,E2,c5,f4],0x100394e000001000000000000000000000),
([d2,c6,b0,c0,a0,d3,c5,f4],0x10039000003df00000000001d0005a00000000),
([d6,c6,b0,c0,a0,d3,c5,f4],0x10039000004b9000000000000000000000),
([j7,c6,b0,c0,a0,d3,c5,f4],0x10039000003be000000000000000000000),
([d2,c7,c6,b0,c0,a0,c5,i4],0x10000000000003c00000038000000380000),
([c8,d0,c6,b0,c0,a0,c5,i4],0x100000000002c00000000180000000000),
([c8,V4,c6,b0,c0,a0,c5,i4],0x100000000002c00000000180000000000),
([d6,c7,c6,b0,c0,a0,c5,i4],0x100000000002c000000002e0000000000),
([V3,c7,c6,b0,c0,a0,c5,i4],0x100000000002c000000002e0000000000),
([c8,c7,c6,b0,e4,a0,c5,x8],0x1003d1f00002cb02a3d0002c03d03d00003d03d03d03d0003d03d04cc04cc04cc03d03d),
([c8,c7,c6,b0,c0,a0,c5,S6],0x10000002cf030002c000003c00028902cf000000003c0289),
([c8,c7,c6,b0,c0,a0,c5,x8],0x10000002db00002c000000002bd02db000000003c02bd),
([c8,c7,c6,b0,c0,a0,c9,i4],0x1000500000000006e003c0006e0000000003c05ae),
([c8,c7,c6,b0,c0,a0,f4,i4],0x105000000000000000000000000000),
([c8,c7,c6,b0,e4,a0,c5,d5],0x10001f010010100001000001001f01000102904cd04cd04cd02901),
([d2,c7,e5,b0,c0,a0,c5,d5],0x1000020006000019901990000002fb00000020000),
([e9,n6,c6,b0,c0,a0,c5,d5],0x100000000000000000010000002b000019e),
([c8,k9,c6,b0,c0,a0,c5,d5],0x100000000000000000018e0000000000),
([r8,c7,c6,b0,c0,a0,c5,d5],0x10000000000000000002b00000018e0000),
([g5,d0,c6,b0,c0,a0,c5,d5],0x100000000000000000018e00000018e0000),
([e9,d0,c6,b0,c0,a0,c5,d5],0x10000000000000000002b04d000002b0000),
([g5,c7,c6,b0,c0,a0,c5,d5],0x10000000000000000002b0000002b0000),
([B9,i5,c6,b0,c0,a0,c5,d5],0x1000000000000000000100000010000),
([e9,i5,c6,b0,c0,a0,c5,d5],0x10000000000000000002b0000002b0000),
([B9,c7,c6,b0,c0,a0,c5,d5],0x10000000000000000002b0000002b0000),
([d2,d0,c6,b0,c0,a0,c5,d5],0x100000000000000000020000000000),
([n7,c7,c6,b0,c0,a0,c5,d5],0x10000000000000000001d0000000000),
([d2,i5,c6,b0,c0,a0,c5,d5],0x100000000000000000020000000000),
([P4,c7,c6,b0,c0,a0,c5,d5],0x10000000000000000001d0000000000),
([j3,c7,c6,b0,c0,a0,c5,d5],0x10000000000000000001d0000000000),
([c8,c7,c6,b0,l4,a0,c5,d5],0x1000070000000000000010000000000),
([c8,c7,c6,b0,v3,a0,c5,d5],0x1000010000000000000010000000000),
([k7,c7,c6,b0,c0,a0,c5,d5],0x1000000000000000000380000000000),
([c8,c7,c6,q4,c0,a0,c5,d5],0x1000070000000000000010000000000),
([d6,d0,c6,b0,c0,a0,c5,d5],0x100000000000000000020000000000),
([j5,d0,c6,b0,c0,a0,c5,d5],0x100000000000000000010000000000),
([c8,d0,c6,b0,c0,a0,c5,d5],0x1000000000000000000180000000000),
([c8,i7,c6,b0,c0,a0,c5,d5],0x100000000000000000010000000000),
([c8,k2,c6,b0,c0,a0,c5,d5],0x100000000000000000010000000000),
([c8,c7,W2,b0,c0,a0,c5,d5],0x1000010000000000000010000000000),
([d6,i5,c6,b0,c0,a0,c5,d5],0x100000000000000000020000000000),
([j4,c7,c6,b0,c0,a0,c5,d5],0x10000000000000000001d0000000000),
([j7,c7,c6,b0,c0,a0,c5,d5],0x10000000000000000001d0000000000),
([j5,i5,c6,b0,c0,a0,c5,d5],0x100000000000000000010000000000),
([c8,V8,c6,b0,c0,a0,c5,d5],0x100000000000000000010000000000),
([c8,W0,c6,b0,c0,a0,c5,d5],0x100000000000000000010000000000),
([V7,c7,c6,b0,c0,a0,c5,d5],0x10000000000000000001d0000000000),
([V9,c7,c6,b0,c0,a0,c5,d5],0x10000000000000000001d0000000000),
([d2,c7,c6,b0,c0,a0,c5,C4],0x10000000000000000001d0000000000),
([c8,c7,c6,b0,c0,a0,c5,P6],0x10000000000000000002980000000000),
([c8,c7,c6,b0,c0,a0,c5,P8],0x100000000000000000068e0000000000),
([c8,c7,c6,b0,c0,a0,c5,Q4],0x1000010000000000000010000000000),
([c8,c7,c6,b0,c0,a0,c5,R5],0x100000003000000000002890000000000),
([e9,c7,c6,b0,c0,a0,c5,m0],0x100002890004000000000002980298000002980000),
([c8,d0,c6,b0,c0,a0,c5,m0],0x10002fd020000000000000010000000000),
([c8,c7,u4,b0,c0,a0,c5,m0],0x1000010000000000000010000000000),
([d6,c7,c6,b0,c0,a0,c5,m0],0x1000020000000000000020000000000),
([c8,i5,c6,b0,c0,a0,c5,m0],0x1000010000000000000010000000000),
([j5,c7,c6,b0,c0,a0,c5,m0],0x1000010000000000000010000000000),
([c8,c7,c6,b0,c0,a0,c5,T5],0x10000000000000000002bd0000000000),
([c7,c6,b0,d7,c0,a0,c5,d5],0x100000000000001fa000000000000000),
([c7,c6,b0,f9,c0,a0,c5,d5],0x10000100000000010000000000010000),
([c7,c6,b0,y1,c0,a0,c5,d5],0x10000100019e0000000000000000010000),
([c8,c7,b0,f5,c0,a0,c5,d5],0x10000000000000000001d0000000000),
([c8,c7,b0,q5,c0,a0,c5,d5],0x10000100000000010000010000000000),
([c8,c7,c6,b0,c0,a0,f8,d5],0x100000000000003c003c0005ae0000000001990199),
([c8,c7,c6,b0,c0,a0,i3,d5],0x1050000000010000000006ae0000000000),
([c8,d0,c6,b0,g8,a0,c5,d5],0x10000000000000000003a0000000000),
([c8,c7,b0,c0,a0,i0,c5,f4],0x10000000000000000000000000000),
([c8,c7,b0,c0,a0,y0,c5,f4],0x100000006000000000000000000000),
([c8,c7,c6,c0,a0,d4,c5,i3],0x1001ed03ec052010000007a020000202004ca0002020389038900204ca),
([c8,c6,c0,a0,d3,d4,c5,f4],0x1005004bc02005020004bc0000000005a00000000),
([d2,c7,b0,c0,a0,c5,c9,f4],0x10000790000000000000001d000000000),
([c7,c6,b0,c0,a0,e6,c5,d5],0x100000007000000000000020000038000),
([c7,c6,b0,c0,a0,e6,c5,C4],0x10000000700000000000007000007000),
([c8,c7,c6,b0,c0,n8,c5,d5],0x100000000000000000028e0000000000),
([c8,c6,b0,c0,a0,d3,c5,B4],0x10038a020500038a000000000000000000000),
([c8,c6,b0,c0,a0,e0,c5,d5],0x100000018000004202002c002020000000018002b0),
([c8,c6,b0,c0,a0,e3,c5,d5],0x10001800003a00001000100100000010201018002b02),
([d2,c6,b0,c0,a0,d3,c5,d5],0x100202b00002fb00007d000001e01d0002fb001d01d02b038000),
([d6,c6,b0,c0,a0,d3,c5,d5],0x100202b00004ba000018a0007f002000000002b02e00101d),
([j5,c6,b0,c0,a0,d3,c5,d5],0x100102b00003bf00001000100100000002e02b02e00101d),
([c8,c6,b0,c0,a0,d3,c5,m0],0x1001e0298200001e289000041e000100002980001e01e02029806e0029801e),
([c8,c6,b0,c0,a0,d3,c5,w4],0x1000200002bd000000000198000000000000),
([c8,c7,c6,b0,c0,f3,c5,d5],0x1003002d802d8010310000100000102c02c90000102c02d8002d802902c9),
([c8,c6,b0,c0,d3,d4,c5,d5],0x10041d001028e2c028e02c90010041020028e02c901000001b0107f028e028e0028e0),
([d2,c7,b0,c0,a0,c5,c9,d5],0x100000000000000000001d000000000),
([c8,c7,c6,g9,b0,c0,h8,a0,c5],0x10000005bc000000000000001b0000400000000002e900),
([c8,c7,c6,g9,b0,c0,j0,a0,c5],0x1000000000000000000000000400000000003cc00),
([c8,c7,c6,d1,b0,c0,a0,r9,c5],0x10000010000000029000000000000001a000000000),
([c8,d0,c6,d1,b0,c0,a0,d8,c5],0x1000002c0000000400000001c900000000000000000),
([d6,c7,c6,d1,b0,c0,a0,d8,c5],0x1000002c000000030290000000000000049000000000),
([c8,c7,e5,c6,d1,b0,a0,f3,c5],0x100000000018d00060600000001ed0002af00000001c8000000),
([d2,c7,c6,d1,b0,c0,a0,f3,c5],0x10000001ba0000000300000000007d00002a900060600000),
([c8,d0,c6,d1,b0,c0,a0,f3,c5],0x10000001ba0000000400000000001010000001cb00001cf00),
([d6,c7,c6,d1,b0,c0,a0,f3,c5],0x10000001ba00000003000000000018a00002ab00010100000),
([c8,c7,c6,b0,p6,c0,a0,f3,c5],0x10000000001f01ed000000006000004000000000029000),
([c8,c7,c6,b0,d9,c0,a0,f3,c5],0x10000000001f01ed000000006000003b0002cb00000002901da00),
([c8,c7,c6,b0,e4,c0,a0,j6,c5],0x1000001002b802a0000000002ae0000000001d000028f000000),
([c8,c7,e5,c6,b0,c0,a0,g6,c5],0x10000070000000000000100000038b00000068000000),
([c8,c7,U9,c6,b0,c0,a0,g6,c5],0x10000000000001b000000005c00002dd00000068000002ba0),
([c8,c7,c6,b0,f5,c0,a0,g6,c5],0x10000000000000000000000004000000000000),
([c8,c7,c6,b0,d9,c0,a0,g6,c5],0x1000000005c000000000000030004000000000000),
([c8,c7,c6,d1,c0,a0,d8,d4,c5],0x1000000000100003000000007a00002df00000000000),
([c8,c7,c6,b0,c0,a0,d8,g6,c5],0x1000000000000030000000000004f00000000000),
([c8,c7,c6,d1,c0,a0,j6,d4,c5],0x10000000002a003ec001ed0000000000000000048b0300000),
([c8,c6,b0,c0,a0,d3,j6,d4,c5],0x10000000004000000000005c00000000005d07c00000),
([c8,c7,c6,b0,c0,a0,g6,V0,c5],0x1000000001000030000001b00000004f00000000000),
([c8,c7,e5,c6,d1,b0,a0,c5,i3],0x10000018d000000000003c805ad00000000078000000002d00),
([c8,c7,e5,c6,d1,b0,a0,c5,d5],0x1000018d00000000000000000000000000000000),
([c8,c7,c6,d1,b0,e7,a0,c5,c9],0x100000004800004800000000000100000000000000),
([c8,c7,c6,d1,b0,c0,a0,c5,u3],0x10000190003000000000000000000001a000000000),
([c8,d0,c6,d1,b0,c0,a0,c5,c9],0x100000004000040000000000000000000000000),
([d6,c7,c6,d1,b0,c0,a0,c5,c9],0x100004c000300003000000000000000028000000000),
([c8,c7,c6,b0,c0,a0,n8,c5,c9],0x10028a00000000000000000000006e000000000000),
([c8,d0,c6,b0,c0,a0,e3,c5,c9],0x10018001800000000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,e3,c5,c9],0x1001800180000000000000000002b006e000000000000),
([c8,c7,c6,b0,c0,a0,f3,c5,c9],0x1000010000000000000006000100280000010000000),
([c8,c7,c6,d1,c0,a0,d4,c5,c9],0x100000004c00007a020000000007a000000000000000),
([c8,c7,c6,b0,c0,a0,g6,c5,c9],0x100005c0000000000000000000001d00000000000),
([c8,c7,c6,b0,c0,a0,l5,c5,c9],0x1000000000007a00000000007a010004f000010000000),
([c8,c6,b0,c0,a0,d3,d4,c5,c9],0x100005800010000003d00000006e00001e004f001b0002800000),
([c8,c7,b0,c0,a0,d8,d4,c5,c9],0x1000000000000000000000000004f0000000000),
([c8,c7,c6,d1,b0,e7,a0,c5,i3],0x100002c02c0048048000001ba000000000580000078000000000),
([d2,c7,c6,d1,b0,c0,a0,c5,d5],0x10000000300000029000000000000002b000000000),
([c8,c7,c6,b0,c0,a0,f3,c5,i3],0x100001f01002a0001ba0303038f0000000002cb00400000290000000),
([c8,c7,c6,d1,c0,a0,d4,c5,i3],0x100001f0002a000000000000000000004ca000000038900),
([c8,c7,c6,b0,c0,a0,d4,c5,i3],0x100000000000303000000000000000000000038900),
([c8,c7,c6,b0,c0,a0,g6,c5,f4],0x100005c000000000000000000000400000000000),
([d2,c7,c6,b0,c0,a0,d4,c5,d5],0x10000000002900000000019900000000000000001fa00),
([c8,d0,c6,b0,c0,a0,d4,c5,d5],0x1000001800000000000000000000100000000000),
([d6,c7,c6,b0,c0,a0,d4,c5,d5],0x10000000002900000000000000007f000000000100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
noncomputable def b17_D7 : List StD := ([
([c8,b0,f5,c0,a0,e0],0x1000006c4fb00040040018f00018f),
([c8,c6,b0,c0,e0,g6],0x1000040002dd4f000401b90001b90),
([c7,c6,b0,c0,a0,E5],0x10000000000001d000),
([c7,e5,d1,d7,a0,c5],0x102f90002d018d00000006a006a0),
([g7,c6,d1,c0,a0,c5],0x1000007d0000000006a0),
([g7,e5,b0,c0,a0,c5],0x1000000000000000),
([c7,c6,d7,e4,a0,c5],0x102903d029000000000000),
([c6,b0,q8,c0,a0,c5],0x1006a06a002d06a0006a00006a00),
([c6,b0,v5,c0,a0,c5],0x1001ac01ac00101ac00018a00001a00),
([d2,d0,b0,c0,a0,f8],0x1020001905f20000000000),
([c8,c6,b0,s7,a0,c5],0x104e04e04e000019019c01ff190004a9000),
([c6,b0,u5,g8,a0,c5],0x100019d00019d00019d000019d00),
([c6,b0,g8,a0,l0,c5],0x1018e018e0001bc01bc004e02d901bc0019c019c01bc0),
([c6,b0,c0,a0,n0,c5],0x102d018e0002d0002d002d03da02d028a00),
([c6,b0,c0,a0,y4,c5],0x101010001000100102010200),
([c6,b0,c0,e6,e3,c5],0x100000202000000000),
([c6,b0,c0,s1,d3,c5],0x1000001a000004eb01d0001980),
([d2,b0,c0,a0,e0,c9],0x1006c39b000004f0039b000000),
([g7,b0,c0,a0,c5,c9],0x1000000000000000),
([c8,c6,b0,f5,c0,a0,e0],0x1000006c000004006c4fb00040018f00018f0),
([c8,c6,b0,c0,a0,e0,g6],0x1000000049d004006c0049d4f0001b9001b9001b90),
([c7,c6,b0,c0,a0,e6,E5],0x1000000000000000000000),
([d2,d0,e5,d1,b0,a0,c5],0x10005f00000000018c002d0001c905f02d00),
([c8,d0,c6,d1,b0,a0,f8],0x1001905f000001c905f0190018c004c0003b803b803b800),
([c7,e5,d1,b0,o0,a0,c5],0x10006000000002d000002d06a00018d0),
([c8,e5,c6,b0,h7,a0,c5],0x1000001ff0001c90029c01900000019d0019d00),
([c8,c7,c6,f7,m6,a0,c5],0x1003eb0004ac0004ac0019004ac02dd00004ab04ab04ab00),
([c8,c7,c6,b0,e8,a04,c5],0x1000000000003c0000000000),
([c8,c7,c6,b0,e8,a0,a03],0x1000000000003c0000000000),
([c8,c6,b0,e8,m5,a0,c5],0x1000000000001e0006d0000000),
([c8,c7,c6,m6,D6,a0,c5],0x10001ce03eb00001ce0190001ce002dd0001ce0589058900),
([c8,c6,b0,m6,F0,a0,c5],0x1001902cc04e0002dd002cc0003b9038800003880038800),
([c8,c6,m6,k1,F0,a0,c5],0x1001902cc02dd002cc04e000003b9038800003880003880),
([c8,c7,c6,b0,q9,a0,c5],0x103dc00480000000480019f019f00029048048048029019f),
([c8,c7,c6,k3,e4,a0,c5],0x101ce004800000004804aa01ce019f0002901ce048048029019f),
([d2,c7,e5,b0,j8,a0,c5],0x10000000000002fb0000070048e00),
([e9,c7,c6,b0,l4,a0,c5],0x10000000000002bc02bc00002bc0000),
([c8,c7,c6,b0,a00,a0,c5],0x10000000000001000000000),
([c8,d0,c6,b0,l4,a0,c5],0x104da000000000001000000000),
([c8,c7,u4,b0,l4,a0,c5],0x10000000000001000000000),
([d6,c7,c6,b0,l4,a0,c5],0x10000000000002000000000),
([c8,i5,c6,b0,l4,a0,c5],0x10000000000001000000000),
([j5,c7,c6,b0,l4,a0,c5],0x10000000000001000000000),
([c8,d0,c6,q4,c0,a0,c5],0x10688000000000001000000000),
([c8,c7,u4,q4,c0,a0,c5],0x10000000000001000000000),
([d6,c7,c6,q4,c0,a0,c5],0x100000000000018a000000000),
([c8,i5,c6,q4,c0,a0,c5],0x10000000000001000000000),
([j5,c7,c6,q4,c0,a0,c5],0x10000000000001000000000),
([d2,c7,d1,b0,h9,a0,c5],0x1000004c00000001db0001db006006060),
([g7,c6,d1,b0,c0,a0,c5],0x1000007d0000000000002d0006a0),
([k4,c6,d1,b0,c0,a0,c5],0x100000000100000000010001ac0),
([g7,c6,f2,b0,c0,a0,c5],0x10000007d000000000000003b0),
([k4,c6,f2,b0,c0,a0,c5],0x100000000000000000000390),
([g5,c6,s3,b0,c0,a0,c5],0x100000018a000000000002ff0000),
([x3,c6,s3,b0,c0,a0,c5],0x10000001000000000002ff0001eb0),
([c7,c6,b0,W3,c0,a0,c5],0x10000000000000000007d000),
([d0,c6,b0,Z0,c0,a0,c5],0x1000580019c0000000000007f019d019d00),
([d0,c6,b0,y2,c0,a0,c5],0x100000000000000000188039e000),
([c7,c6,b0,y2,c0,a0,c5],0x100000000000000000018a000),
([c7,c6,d1,d7,e7,a0,c5],0x1000000001ba000000005800006a0),
([g7,c6,b0,w7,c0,a0,c5],0x1000002d0000000000002d0000),
([c7,c6,b0,X2,c0,a0,c5],0x10000000000000000039c0000),
([d0,c6,b0,o0,c0,a0,c5],0x10000000000000000020000),
([g7,c6,b0,C0,c0,a0,c5],0x10000000006000000004e8003b00),
([c7,e5,b0,s2,c0,a0,c5],0x100000000000200000201ca0000),
([c7,c6,b0,X3,c0,a0,c5],0x1000000000000000000000),
([d0,c6,b0,s2,c0,a0,c5],0x10000000000000200001b80000),
([d2,c6,b0,q8,c0,a0,c5],0x10000000006a00001a00000000),
([g7,c6,d1,d7,c0,a0,c5],0x10000060004e90000000002d0006a0),
([c7,c6,d1,u6,c0,a0,c5],0x1000000002900000000039c00039c0),
([d0,c6,d1,d7,c0,a0,c5],0x100058000000000000000002d0),
([c7,c6,b0,W5,c0,a0,c5],0x1000000000000000007d0000),
([d0,e5,b0,d7,c0,a0,c5],0x1000005f05f005f05f0000000018c0000),
([c7,c6,b0,y3,c0,a0,c5],0x10000000003000000007d0000),
([c7,c6,g9,d7,c0,a0,c5],0x1000000001fa03000000007d0000),
([c7,c6,b0,v4,c0,a0,c5],0x1000000001fa0000000000000),
([c7,c6,b0,X5,c0,a0,c5],0x1000000001fa030000600007d0000),
([c6,b0,q8,d7,c0,a0,c5],0x10000006a00000006a000006a000),
([k4,c6,b0,w8,c0,a0,c5],0x100000100000000000010000),
([c7,c6,b0,a07,c0,a0,c5],0x1000000000000000003e80000),
([d0,c6,b0,q0,c0,a0,c5],0x10000000000000000020000),
([c7,c6,b0,a09,c0,a0,c5],0x10000000000000000068b0000),
([c7,c6,b0,a0f,c0,a0,c5],0x10000000000000000068c0000),
([k4,c6,b0,C6,c0,a0,c5],0x10000000000000000048c003900),
([d0,c6,b0,x2,c0,a0,c5],0x1000000000000000001bb0000),
([c7,c6,b0,a0a,c0,a0,c5],0x1000000000000000000000),
([d6,c6,b0,v5,c0,a0,c5],0x10000000000000000001ac000),
([c7,c6,d1,s6,c0,a0,c5],0x1000000000000000003e80003e80),
([c7,c6,b0,X6,c0,a0,c5],0x10000000000000000020000),
([c7,c6,b0,Y1,c0,a0,c5],0x10000000000000000018a0000),
([c7,c6,g9,f9,c0,a0,c5],0x100000000100000000018a0000),
([c7,c6,b0,X7,c0,a0,c5],0x100000000100000000018a0000),
([c7,c6,g9,u9,c0,a0,c5],0x100000000700000000070000),
([c6,b0,v5,f9,c0,a0,c5],0x10000001ac000000000000000),
([c8,c6,b0,h7,e7,a0,c5],0x1002c00002de002de02de019d0000004e02de02de04e019d058),
([g5,c6,b0,h7,c0,a0,c5],0x10004e00290000000000004e0000),
([d2,c6,b0,h7,c0,a0,c5],0x10005800290000000000000000),
([Z7,c6,b0,h7,c0,a0,c5],0x10004e00290000000000004e0000),
([d6,c6,b0,h7,c0,a0,c5],0x10004e00290000000000002c0000),
([c8,c6,b0,a0c,c0,a0,c5],0x10000070000000000001cb0000),
([c8,c6,b0,a0g,c0,a0,c5],0x1000004a80000000000001cb0000),
([g5,c6,b0,m9,c0,a0,c5],0x1000000000000000001880000),
([e9,c6,b0,m9,c0,a0,c5],0x1000000000000000007b0000),
([d2,c6,b0,m9,c0,a0,c5],0x10000000000000200000000),
([Z8,c6,b0,m9,c0,a0,c5],0x1000000000000000001880000),
([d6,c6,b0,m9,c0,a0,c5],0x1000000000000000000000),
([c8,c6,b0,a0d,c0,a0,c5],0x1000000000000000000000),
([d2,c7,b0,v2,c0,a0,c5],0x10001ca000001ca018d00201ca01ab000201ca000604dd),
([x7,c7,b0,v2,c0,a0,c5],0x10001ca03c00001ca018d00201ca01ab000201ca000604df),
([c8,c7,b0,f5,e4,a0,c5],0x1000000000007e019f019f07e00048048000),
([d2,c7,b0,D5,c0,a0,c5],0x100000000000201ca000001ca0000),
([c7,c6,b0,X8,c0,a0,c5],0x1000000000000000000000),
([d2,c6,b0,m5,c0,a0,c5],0x1000000000001e001a00000000),
([c8,c6,b0,E9,c0,a0,c5],0x1000000000001e01e029f01e0401d018f001d018f01e),
([c8,c6,b0,Y7,c0,a0,c5],0x100000000000001a00000000),
([Y5,c6,b0,m5,c0,a0,c5],0x1000000000006001a00000000),
([j3,c6,b0,m5,c0,a0,c5],0x1000000000001e001a00000000),
([c8,c6,b0,Z3,c0,a0,c5],0x1000000000001b01b01b01b0005fd0000),
([d6,c6,b0,m5,c0,a0,c5],0x10000000000019001a00000000),
([r8,c7,b0,f6,c0,a0,c5],0x10000004dd00000007d00000000),
([W4,c7,b0,f6,c0,a0,c5],0x10000004df00000007d00000000),
([g5,d0,b0,f6,c0,a0,c5],0x1000000001880000188039f00001880000),
([e9,d0,b0,f6,c0,a0,c5],0x1000000001d800007b01ab00007b0000),
([g5,c7,b0,f6,c0,a0,c5],0x1000000000000018a00000000),
([d2,d0,b0,f6,c0,a0,c5],0x10000002001b800001b8000000000),
([n7,c7,b0,f6,c0,a0,c5],0x10000002000000000000000),
([x7,d0,b0,f6,c0,a0,c5],0x10000002004ff00004ff000000000),
([Y2,c7,b0,f6,c0,a0,c5],0x10000002000000000000000),
([d6,d0,b0,f6,c0,a0,c5],0x1000000001bb00001bb000000000),
([c8,k2,b0,f6,c0,a0,c5],0x1000000000000000000000),
([j7,c7,b0,f6,c0,a0,c5],0x1000000000000000000000),
([d6,c7,b0,E8,c0,a0,c5],0x1000000000000000000000),
([c8,d0,b0,y6,c0,a0,c5],0x1000000001d8000049f000000000),
([c8,d0,g9,d9,c0,a0,c5],0x101b00000001b00001000000000),
([d6,c7,g9,d9,c0,a0,c5],0x1000000001b000018a000000000),
([c8,d0,b0,q5,c0,a0,c5],0x104dc00000001b00001000000000),
([d6,c7,b0,q5,c0,a0,c5],0x1000000001b000018a000000000),
([c8,i5,b0,q5,c0,a0,c5],0x100000000100001000000000),
([j5,c7,b0,q5,c0,a0,c5],0x100000000100001000000000),
([c7,b0,d7,f6,c0,a0,c5],0x100000060000000300000000),
([c7,b0,d7,f5,c0,a0,c5],0x1000000000000000007d0000),
([c7,b0,f9,f6,c0,a0,c5],0x1000000000000000000000),
([c7,b0,f9,f5,c0,a0,c5],0x10000000000000000018a0000),
([c8,c7,k1,f5,c0,a0,c5],0x1000007a0000007e01a8007a0001a80000),
([c8,b0,E9,f5,c0,a0,c5],0x100001e01e029f000000004001d018f001e01d018f),
([c7,b0,f9,E7,c0,a0,c5],0x1000000000000000000000),
([d2,c7,b0,e7,h9,a0,c5],0x10000000000003a9003a90003a9003a900),
([g7,c6,b0,e7,c0,a0,c5],0x1000000000000000000000),
([k4,c6,b0,e7,c0,a0,c5],0x1000000000000000000000),
([c7,c6,d7,e4,c0,a0,c5],0x1001da1901da001da0000003d0000001ea001ea00),
([c7,b0,d7,h9,c0,a0,c5],0x1000000006060004c06060001f90000),
([c8,d0,b0,d9,c0,a0,f8],0x1000005f05f03c05f05f0001b000001a90001a90),
([d0,c6,b0,c0,Z1,a0,c5],0x10000000000580000000188018801bc00),
([c7,c6,b0,c0,X4,a0,c5],0x1000000000000000000000),
([d0,c6,b0,c0,u7,a0,c5],0x1000000000000000001b80000),
([c7,c6,b0,e4,E6,a0,c5],0x10019019000000001900000029004c00),
([c7,c6,b0,c0,E6,a0,c5],0x1000000000000000005ee0000),
([c7,c6,d1,b0,u8,a0,c5],0x1000000002c000000002c000028c0),
([c7,c6,b0,c0,a01,a0,c5],0x1000000000000000000000),
([d0,c6,b0,c0,u8,a0,c5],0x100000000002c00000001bb0000),
([c7,c6,b0,c0,a0b,a0,c5],0x1000000000000000000000),
([c7,c6,b0,c0,a0l,a0,c5],0x1000000000000000000000),
([c7,c6,b0,e4,y5,a0,c5],0x10028f01002900000000000029004c00),
([c7,c6,b0,c0,y5,a0,c5],0x1000002db0000000000005fa0000),
([c8,c6,d1,b0,q3,a0,c5],0x1000001d907f007f04e00000007f01d907f01bc01bc058),
([g5,c6,f2,b0,g8,a0,c5],0x10000003ae00000003ae00002d90000),
([c8,c6,b0,c0,a02,a0,c5],0x1000000000000000000000),
([c8,c6,b0,m9,g8,a0,c5],0x100000000039e000039e00000000),
([c8,d0,b0,f6,g8,a0,c5],0x100000039f002ca039f0002ca000000000),
([g5,c6,b0,c0,q3,a0,c5],0x100000000007f00000001880007f0),
([d2,c6,b0,c0,q3,a0,c5],0x100000000005800000001b8000580),
([Z9,c6,b0,c0,q3,a0,c5],0x100000000007f000000018800019c0),
([d6,c6,b0,c0,q3,a0,c5],0x100000000007f00000001bb00020),
([c8,c6,b0,c0,a0e,a0,c5],0x1000000000000000001dc0002e80),
([c8,c6,b0,c0,a0m,a0,c5],0x1000000000000000000000),
([c8,c6,b0,e4,a0h,a0,c5],0x103b90010001900000000001904b01904b04b019),
([c8,c6,b0,e4,s7,a0,c5],0x1004b0104e02cb00004c00004c01ff190004a9004a900),
([d2,c6,b0,e4,o6,a0,c5],0x1001904b019c000004b003d004b039a00029004c00),
([d6,c6,b0,e4,o6,a0,c5],0x1001904b04e000004b00004b00001004c00),
([c8,c6,b0,c0,s7,a0,c5],0x10002be02be1902de2be00002be00004c02be1ff0002be0000),
([c8,c7,b0,e4,a0i,a0,c5],0x1000000000001901001001904ad01904ad04ad01),
([c7,b0,d7,c0,p8,a0,c5],0x100000000000019000001f90000),
([c8,c7,c6,d1,E1,a0,c5],0x10000480480480000001ce00480001ce04804800),
([c7,e5,d1,b0,a0,e6,c5],0x1000000006060048f000001c9001fc001fc0),
([c7,c6,b0,e8,a0,e6,c5],0x1000000000000000000000),
([c7,c6,b0,c0,a0,X1,c5],0x1000000000000000000000),
([c7,c6,b0,e4,a0,e6,c5],0x1000001902900000000000002900),
([c7,c6,b0,W9,a0,e6,c5],0x1000000000000000000000),
([d0,e5,b0,c0,a0,e6,c5],0x1000000005f001c9000000002000),
([c7,b0,f5,c0,a0,e6,c5],0x10000000000000000001d000),
([c7,b0,h9,c0,a0,e6,c5],0x100000703a9000000600600003dd000),
([c7,b0,c0,p8,a0,e6,c5],0x10000000000000000003dd000),
([c7,c6,b0,e8,a0,s4,c5],0x1000000000000000000000),
([c7,b0,f5,c0,a0,a0j,c5],0x10000000000000000001d000),
([c7,c6,b0,e8,a0,g0,c5],0x1000000000000000000000),
([c7,c6,b0,e4,a0,g0,c5],0x1000001010000000000000100),
([c7,c6,b0,Y0,a0,g0,c5],0x1000000000000000000000),
([c7,c6,b0,c0,j0,v0,c5],0x1000000000000000000000),
([c7,b0,E8,c0,a0,g0,c5],0x1000000000000000000000),
([c7,b0,f5,c0,a0,g0,c5],0x10000000000000000001d000),
([c6,b0,d7,c0,a0,n0,c5],0x1000000003b2d04e802d00002d002d0005a00),
([c6,b0,f9,c0,a0,y4,c5],0x100000000391048c0100000000000),
([c8,c6,b0,e8,a0,s5,c5],0x101b00000000001e0005a0000000),
([c8,e5,b0,c0,a0,s5,c5],0x100000000005a00000000689005a0),
([c8,b0,f5,c0,a0,a0k,c5],0x1000000001e000007e000005d0005d),
([c8,c6,b0,e8,a0,e0,c5],0x100200704e002af002006c002000204e01ad001ad02),
([c8,c6,b0,e8,a0,e3,c5],0x101ad0000000000002000005fc000),
([d2,c6,b0,e8,a0,d3,c5],0x10200000000001e0004980000000),
([j3,c6,b0,e8,a0,d3,c5],0x10200000000001e0003ab0000000),
([d6,c6,b0,e8,a0,d3,c5],0x10200000000000000000000),
([c8,c6,b0,e4,a0,e0,c5],0x1003e900103d0019f00003d000003d03d03e904b04b03d),
([c6,b0,d7,c0,a0,e0,c5],0x1003db00000002d00000004f00001c0),
([c6,b0,v6,c0,a0,e0,c5],0x10010001ac00003d00004f900000001a0),
([c6,b0,f9,c0,a0,e0,c5],0x10010000000200002000200001a0),
([c8,c6,b0,c0,a0,Y4,c5],0x100000000000000001a01a049a0049a01a),
([d2,c6,b0,c0,a0,o5,c5],0x1000000000001e01e01e01a01a01a02807004f0),
([Y8,c6,b0,c0,a0,o5,c5],0x10000000000000700028007007028),
([d6,c6,b0,c0,a0,o5,c5],0x1000000000000020000280200201a),
([j4,c6,b0,c0,a0,o5,c5],0x100000000000001e000280280700701e),
([d2,c6,b0,c0,a0,q1,c5],0x1000000000001d0003df0000000),
([Y9,c6,b0,c0,a0,q1,c5],0x1000000000000000000000),
([d6,c6,b0,c0,a0,q1,c5],0x1000000000000000000000),
([j7,c6,b0,c0,a0,q1,c5],0x1000000000000000000000),
([c8,c6,b0,c0,a0,Y6,c5],0x1000000000000000000000),
([c8,c6,b0,e4,a0,e3,c5],0x101d901d900010100100000000004fd04fd00),
([d2,c6,b0,e4,a0,d3,c5],0x103d00004b0004b0003d0005a000002900),
([d6,c6,b0,e4,a0,d3,c5],0x103d00004b0004b000000000002900),
([c8,c6,b0,Z6,a0,e3,c5],0x104e0000100000000000005ff000),
([c8,c6,b0,x4,a0,d3,c5],0x102d00000000000000000000),
([c8,c6,b0,c0,j0,v1,c5],0x10000000001dc00001e000207058a0058a01e),
([d2,e5,b0,c0,a0,e3,c5],0x100000000029d018c0000000020018c0),
([c8,Z5,b0,c0,a0,e3,c5],0x101a000000000000000001fd000),
([c8,c6,b0,x5,a0,d3,c5],0x10200000000000000000000),
([c8,c6,b0,l4,a0,d3,c5],0x102bc20000000010002bc0001e0202bc0299002bc01e),
([c8,c6,b0,v3,a0,d3,c5],0x10200000000000000000000),
([c6,b0,u5,c0,a0,e3,c5],0x10000000010000000000000),
([c6,b0,d7,c0,a0,e3,c5],0x100000000580000000000018c00),
([c6,b0,u6,c0,a0,d3,c5],0x1000000001a00000039c001d00019800),
([c6,b0,Z2,c0,a0,e3,c5],0x1000000004fc0000000000000),
([c6,b0,f9,c0,a0,e3,c5],0x10000000010000000000000),
([c6,b0,s6,c0,a0,d3,c5],0x10000000019a0000003e8001d0001a00),
([c6,b0,u9,c0,a0,d3,c5],0x1000000001a0000000000000),
([c6,b0,y1,c0,a0,d3,c5],0x10000000019a0000000000000),
([c8,b0,y6,c0,a0,e3,c5],0x10400000001b0000010001b01049f001b049f),
([c8,b0,f5,c0,a0,e3,c5],0x10000000019000007e000005d0005d),
([c6,b0,c0,a0,l0,e0,c5],0x10018800188000028c000003d04fa00001a000),
([c6,b0,c0,a0,e6,e0,c5],0x1007001b80000000002d0007001b801b800),
([c6,b0,c0,a0,e6,e3,c5],0x100000000001b80000002000020),
([c6,b0,c0,a0,s1,d3,c5],0x100000000000000001d00001980),
([c6,b0,c0,a0,g0,e0,c5],0x1001bb001bb000000000202c002001a000),
([c6,b0,c0,a0,s4,d3,c5],0x100000000000000001d00001a0),
([c6,b0,c0,a0,g0,e3,c5],0x1000000000000000000000),
([c6,b0,c0,a0,v0,d3,c5],0x1000000000000000000000),
([c6,b0,c0,a0,x9,d3,c5],0x1000000000000000000000),
([c8,c6,b0,c0,a0,e0,q6],0x1001003aa03aa00400000000401a01a049a00401a),
([c8,c6,b0,c0,a0,e3,f8],0x101a02000000029d018c0002001b0001fd001fd0),
([d2,c6,b0,c0,a0,e0,c9],0x1006c000007d0000006c1a006c1a0007004f0),
([q2,c6,b0,c0,a0,e0,c9],0x1002c0000018a00000039d00000000),
([d6,c6,b0,c0,a0,e0,c9],0x10020000018a0000002001b00020020),
([j4,c6,b0,c0,a0,e0,c9],0x1006c0000010000006c006c00070070),
([c8,b0,d9,c0,a0,e0,c9],0x1006c002c802c8006c006c06c046c001b0006c001ae006c01ae),
([d2,c6,b0,c0,a0,e0,d5],0x100000007d002da006c00000001b8003db0),
([q2,c6,b0,c0,a0,e0,d5],0x1000000018a002c002c00000001880010),
([d6,c6,b0,c0,a0,e0,d5],0x1000000018a002c00200000001bb0010),
([j5,c6,b0,c0,a0,e0,d5],0x10000000100100100000001bb0010),
([c8,c6,b0,c0,a0,e0,m0],0x100006c28902890046c0010000006c06c02c02fd0029806c),
([c8,c7,c6,b0,l9,f3,c5],0x1002c010000000102c02df00002c029e0029e0602df),
([c8,c7,c6,b0,e4,x6,c5],0x10000000000019019f019f00019048048048019019f),
([c8,c6,b0,c0,e0,n9,c5],0x1010002dc002dc0400001a0000401a04ee01a00401a),
([c8,c6,b0,c0,e3,n9,c5],0x1004ee00000000000001d8001fd0001fd0),
([e9,c7,b0,e8,a0,d8,c5],0x1000000000000001fb0000000),
([c8,d0,b0,e8,a0,d8,c5],0x10000000001d80000200000000),
([d6,c7,b0,e8,a0,d8,c5],0x1000000000000000000000),
([c7,b0,d7,c0,a0,i0,c5],0x1000000000000000000000),
([c7,b0,a0n,c0,a0,i0,c5],0x1000000000000000000000),
([c7,b0,f9,c0,a0,i0,c5],0x1000000000000000000000),
([c8,k2,b0,c0,a0,y0,c5],0x1000000000000000000000),
([j7,c7,b0,c0,a0,y0,c5],0x1000000000000000000000),
([g7,c6,b0,c0,a0,d8,c5],0x100000000000000000028a000),
([a06,c6,b0,c0,a0,d8,c5],0x100000000000000000028a000),
([k4,c6,b0,c0,a0,d8,c5],0x10000000000000000002000),
([c8,b0,m5,c0,a0,d8,c5],0x101e00001fb0000000000000000),
([g5,c6,b0,g8,a0,d8,c5],0x100000000000000000019c000),
([d0,c6,b0,c0,l0,d8,c5],0x100000000000000000049e000),
([e9,c6,b0,c0,n8,d8,c5],0x10000000000000000004de000),
([c8,b0,e8,a0,d3,d8,c5],0x10020000000000000000000),
([c8,b0,c0,a0,o5,d8,c5],0x10000001e000000004f00201e0701dc001af),
([c6,b0,c0,g0,d3,d8,c5],0x10000001a0000000000001a001a0),
([c8,d0,b0,c0,a0,d8,f8],0x1003c0000005f001c90002000001a9001a90),
([c8,b0,c0,a0,e0,d8,c9],0x100006c0002fc002fc0006c004f006c06c039d03ad001af),
([c7,c6,d7,c0,a0,f3,c5],0x10029001da02901da0006000290601da0001ea01ea004e90),
([c7,c6,b0,c0,e6,f3,c5],0x1000029e02900000060290029e003a802fa0000),
([c7,c6,b0,c0,g0,f3,c5],0x100004ed01000000000002c04990000),
([c8,c6,b0,c0,e3,f3,c5],0x100003af010000100000002903af01003af029),
([d2,c7,b0,c0,a0,i8,c5],0x1000004c00004d9007e0000005d190000),
([c8,c7,d9,c0,a0,i8,c5],0x10007a000000007e001b00005880588000),
([c7,c6,o0,c0,a0,d4,c5],0x100000000000700000001ea000),
([c7,c6,q0,c0,a0,d4,c5],0x10000000000000000005f9000),
([c8,c6,h7,c0,a0,d4,c5],0x100004fe002de000000001ff00004fe000),
([c8,c7,d9,c0,a0,l5,c5],0x1001b0001068a007a007a01b004007a01b0303007a04),
([c8,c7,q5,c0,a0,d4,c5],0x1001a80001068d007a007a01b004007a01b0301a8007a04),
([c8,c6,m5,c0,a0,d4,c5],0x100000000000190003ac0000000),
([c8,c6,d1,c0,e3,d4,c5],0x100003af001020010000029d019000003af0),
([c8,c6,s3,c0,e3,d4,c5],0x100400000180001000001b1000005fe0),
([c8,c6,b0,c0,e3,g6,c5],0x1000000000000000005d0005d0),
([c8,c6,e8,a0,d3,d4,c5],0x100200200000000004ef0000000),
([c8,c6,c0,a0,q1,d4,c5],0x10000200000000005a0000000),
([c6,d7,c0,a0,d3,d4,c5],0x100001fa00001ea000005ea0000005a05a0),
([c6,f9,c0,a0,d3,d4,c5],0x10020010000000005ef0000005a00),
([c6,b0,c0,e6,d3,d4,c5],0x1000000002fa000002bf002fa001980005a0),
([c6,b0,c0,g0,d3,d4,c5],0x1002c0000000000049900499000000),
([c8,c7,e8,a0,d8,d4,c5],0x10000000000701d80001d80000000),
([c8,d9,c0,d3,d8,d4,c5],0x1004ef001b0000049b00005049b049b000000),
([c8,c6,b0,c0,e0,d4,d5],0x1040002c90102c9041002c02c90100001b01028e02c0028e02da),
([c7,c6,b0,c0,a0,W8,c5],0x1000000000000004ea00004ea000),
([c7,c6,d1,c0,a0,s0,c5],0x1000028b0000000600000002f8002f80),
([c7,c6,b0,c0,a0,W6,c5],0x10000000000000000001d000),
([c7,c6,b0,c0,a0,X0,c5],0x10000000000000000001d000),
([c6,b0,c0,a0,d3,s0,c5],0x101d02d00000000000002f802d019a0005a0),
([c7,c6,b0,c0,a0,X9,c5],0x10000000000000000005f8000),
([c7,c6,b0,c0,a0,Y3,c5],0x10000000000000000001d000),
([c6,b0,c0,a0,d3,w9,c5],0x1019a020000000000000001980000),
([c8,c6,b0,c0,a0,Z4,c5],0x104a80003ea010003ea000010000290103ea003ea029),
([c8,c7,c6,b0,a0,a05,c5],0x10000000000020000000000),
([c8,c7,b0,e4,a0,q7,c5],0x100002b800000007e07e02ae02ae000058c058c00),
([d2,c7,d1,b0,a0,c5,f8],0x10002ad01900002d000001db001db00048f002d0),
([c7,b0,d7,c0,a0,c5,f8],0x10002ad00001900001900000001f9000),
([d2,c7,b0,e4,a0,c5,c9],0x100004c03d0000007e07e03d03d000001900),
([g7,c6,b0,c0,a0,c5,c9],0x10000000000000000003da000),
([k4,c6,b0,c0,a0,c5,c9],0x10000000000000000002000),
([a08,c6,b0,c0,a0,c5,c9],0x10000000000000000007000),
([c7,b0,B8,c0,a0,c5,c9],0x10000000000000000001ae000),
([c7,b0,o0,c0,a0,c5,c9],0x100000000000007000005ec000),
([c7,b0,s2,c0,a0,c5,c9],0x100007000000000790000079000),
([c7,d1,d7,c0,a0,c5,c9],0x1000060006006006060000001f90001f9),
([g7,b0,d7,c0,a0,c5,c9],0x10000000000000000002d000),
([c7,b0,y3,c0,a0,c5,c9],0x1000060000000000600004f000),
([c7,b0,u6,c0,a0,c5,c9],0x10000000000000000001d000),
([c7,g9,d7,c0,a0,c5,c9],0x1000060000000000600004f000),
([d0,b0,d7,c0,a0,c5,c9],0x100000000000007e00000000),
([i7,b0,d7,c0,a0,c5,c9],0x100000000000007e000004f000),
([c7,b0,s6,c0,a0,c5,c9],0x10000000000000000001d000),
([c8,b0,m5,c0,a0,c5,c9],0x1001e002c80001e000041e00190001e01901ae00601ae),
([c7,b0,c0,u7,a0,c5,c9],0x100000000000000000079000),
([g5,c6,b0,g8,a0,c5,c9],0x1002d90000000000000000000),
([c7,b0,c0,a0,w6,c5,c9],0x1007007000000000000001af01af00),
([c7,b0,c0,a0,e6,c5,f8],0x1001900202000000000048f00003dd00),
([c7,b0,c0,a0,W7,c5,c9],0x1000000070000000000007900),
([c7,b0,c0,j0,e6,c5,c9],0x100000007000000079000007900),
([c7,b0,c0,a0,s1,c5,c9],0x100000000000000000001d00),
([d0,b0,c0,a0,e6,c5,c9],0x10000000000000000000200),
([i7,b0,c0,a0,e6,c5,c9],0x10000000000000000000700),
([c7,b0,c0,a0,s4,c5,c9],0x100000000000000000001d00),
([c8,b0,c0,a0,s5,c5,c9],0x1001e000000000000000005d005d),
([d2,b0,c0,a0,o5,c5,c9],0x10002801e0001db00004f0000001d02807004f),
([d2,b0,c0,a0,e3,c5,c9],0x100200200000000007e00000200),
([d2,b0,c0,a0,v1,c5,c9],0x1001e001e00000000007e000007004f),
([b0,d7,c0,a0,d3,c5,c9],0x1004f01ae00001f900004f001ae02d004f00001f90),
([b0,c0,a0,e6,d3,c5,c9],0x100701af079001af07900003dd00007900002d00),
([d2,c7,c0,a0,D7,c5,c9],0x100007a000700007a07e0079000007900),
([c7,d7,c0,a0,d4,c5,c9],0x10019000004c003d00000007e07e0000),
([c7,b0,c0,a0,s0,c5,c9],0x1005d00000600000000600002d00),
([d2,c7,b0,c0,a0,c9,i3],0x1000000000200005ed00000000),
([d2,c7,b0,c0,a0,c9,i4],0x10000000000000790000079000),
([g7,c6,b0,c0,a0,c5,d5],0x100000000000000000018e000),
([k4,c6,b0,c0,a0,c5,d5],0x10000000000000000001000),
([a0o,c6,b0,c0,a0,c5,d5],0x10000000000000000001000),
([d2,c7,b0,c0,a0,f8,d5],0x100000000002ad0005eb000002002ad0),
([c8,c6,b0,o6,a0,c5,x8],0x1002bd004e0028802bd00028804e019c00288004e04e028802880288019c),
([g5,c6,b0,g8,a0,c5,d5],0x100000000000000000018e000),
([c7,c6,b0,c0,w6,c5,d5],0x10000000000000000001d000),
([e9,c6,b0,c0,n8,c5,d5],0x100000000000000000028e000),
([c6,b0,c0,e6,d3,c5,d5],0x10003de0003de03de00000000000003de0),
([c8,d0,c6,g9,b0,c0,h8,a0],0x1000000000000001b000400000000000),
([c8,c6,b0,c0,a0,e0,j6,d4],0x100000400000000049c000000005d000000),
([c8,d0,c6,d1,b0,h9,a0,c5],0x1000000000000000000004c00000000),
([d2,c7,c6,d1,b0,j8,a0,c5],0x10000000000000000000000000000),
([c7,c6,d1,b0,q0,e7,a0,c5],0x10000000000001ba0000000000000001ac0),
([c8,c6,d1,b0,h7,e7,a0,c5],0x10000000000001ba00000000000000019d0),
([c7,c6,b0,d7,j8,c0,a0,c5],0x100000000000000000048e0000000000),
([d2,c7,g9,b0,c0,j0,a0,c5],0x10000000000002bb0000000000000000),
([d0,c6,d1,b0,c0,a0,l0,c5],0x100000000000019c03a80000000000001bc004e0),
([c7,c6,d1,b0,c0,a0,s1,c5],0x1000000000000029000000000004eb0001a0),
([d0,c6,d1,b0,c0,a0,e6,c5],0x100000000000003a80000001c9000000000),
([q2,c6,b0,d9,c0,a0,e0,c5],0x100000000004e000000000000000000),
([d2,c6,d1,b0,c0,a0,e3,c5],0x10000000000002902900000018c0000000020),
([c8,c6,b0,c0,a0,e0,e3,c9],0x106c00000000000000001a00000000000),
([c8,c6,b0,h7,c0,a0,d8,c5],0x1000002c000000000000001c9000000000),
([q2,c6,b0,c0,a0,e0,d8,c5],0x102c00000000000000039d000000000000),
([d2,c7,e5,d1,b0,a0,f3,c5],0x100000000018d000000001cd0000006060000),
([c8,c7,e5,c6,d1,a0,g6,c5],0x10000000000000000002af0000000000),
([c8,c7,c6,b0,c0,a0,y7,c5],0x100030000000000600001c00000000000),
([c8,d0,c6,b0,e4,a0,f3,c5],0x101ed000000000000000010102cb00001cf00000),
([g5,d0,c6,b0,c0,a0,f3,c5],0x1000000000000000002902901cf000019c03a80000),
([d2,d0,c6,b0,c0,a0,f3,c5],0x100000000000000000290290000003a80000),
([d6,d0,c6,b0,c0,a0,f3,c5],0x100000000000000000290290000002c0000),
([c7,c6,b0,o0,c0,a0,f3,c5],0x10000000000000001da000000007d00000),
([c7,c6,d1,d7,c0,a0,f3,c5],0x10000001ba0000000300000000007d00001ea0),
([c7,c6,b0,d7,c0,a0,f3,c5],0x10000000000000300000000003b00000),
([c7,c6,b0,q0,c0,a0,f3,c5],0x10000001ba0000000000000000018a00000),
([c8,c6,b0,h7,c0,a0,f3,c5],0x10000001ba0010000000000000001cb00000),
([c8,d0,c6,b0,c0,d8,f3,c5],0x10000002c0000000000000000000000),
([c8,c7,c6,b0,e8,a0,g6,c5],0x10000000000000000002af0000000000),
([c8,c7,c6,d1,e4,a0,j6,c5],0x100002b802a003ec01ed00000000000000000000),
([c8,c7,c6,d1,c0,a0,i8,c5],0x10000000207a00000007a0000000000000),
([c8,c7,c6,b0,c0,h8,l5,c5],0x1000003dc058b0000000001b00040000000000),
([c8,c7,c6,b0,c0,j0,l5,c5],0x10000000000000007a00040000000002bb0),
([d2,c7,c6,b0,c0,a0,l5,c5],0x1000002900000000007a0007d000000001fa00),
([c8,d0,c6,b0,c0,a0,l5,c5],0x10000000000000001b00010000000000),
([d6,c7,c6,b0,c0,a0,l5,c5],0x1000002900000000001b00018a00000000100),
([d2,c7,c6,k3,c0,a0,d4,c5],0x1000002900000004ec0007a0007d000000001fa00),
([c8,d0,c6,k3,c0,a0,d4,c5],0x10049c0004aa00000000001b00010000000000),
([d6,c7,c6,k3,c0,a0,d4,c5],0x1000002900000000001b00018a00000000100),
([c7,c6,b0,d7,c0,a0,g6,c5],0x10000000000000000000000007d0000),
([c8,c6,b0,e4,o6,a0,j6,c5],0x10000190002b804a0000000002ae0000004b00000),
([c7,c6,d1,c0,a0,e6,d4,c5],0x100000000000000000000000002fa000),
([c8,c6,b0,e4,a0,d3,j6,c5],0x10000019f0000000001ce0002ae0000004b00000),
([c8,c6,b0,c0,a0,d3,i8,c5],0x10000040000000002fe000004f001b0019a00000),
([c8,c6,b0,e4,a0,e0,d4,c5],0x10000100000000003e90000000004b00000),
([d2,c6,b0,c0,a0,e0,d4,c5],0x100002da00003d0000001b80001a0000002d00000),
([q2,c6,b0,c0,a0,e0,d4,c5],0x100002c00003d05fb000001880000000003d004fa004f90),
([d6,c6,b0,c0,a0,e0,d4,c5],0x100002c00003d0000001bb0000000002002c0020),
([c8,c7,b0,c0,a0,d8,i8,c5],0x100000000000000000004f000000000),
([c8,c6,b0,c0,a0,e0,d4,c9],0x10000100003d0000003ad0006c004f001b002800000),
([c8,c6,b0,c0,a0,e0,C9,c9],0x101a000000004f80040000001a00000000000),
([c8,c7,d1,c0,a0,d4,q7,c5],0x1000000000001b000000000000048b0000),
([c8,b0,c0,a0,d3,d4,q7,c5],0x100000000000002ae00000001a800005d0000),
([c7,c6,b0,d7,c0,a0,p9,c5],0x1000000000000019000000000000000),
([d2,c7,c6,d1,b0,a0,c5,i4],0x10000000000000000000000000000),
([c8,c7,c6,d1,b0,a0,c9,i4],0x10000000000000000000000000000),
([d2,c7,e5,d1,b0,a0,c5,d5],0x1000018d000000002ad00000000000002f9000),
([c8,c7,c6,d1,b0,a0,f8,d5],0x10000000000000000000000000002ad0),
([d2,c7,d1,b0,e7,a0,c5,c9],0x10000000000000000000000000000),
([c8,c7,c6,b0,q9,a0,c5,c9],0x1000000000000000010000001000000),
([c8,c6,b0,h7,c0,a0,c5,c9],0x100004c0001a0000400000000000000000),
([c7,b0,d7,e7,c0,a0,c5,c9],0x1000000000000000000000000001ae00),
([c7,b0,d7,c0,j0,a0,c5,c9],0x100000000000000000000000001ae000),
([d0,c6,b0,c0,a0,l0,c5,c9],0x10018800188000000000000000000000000),
([e9,c6,b0,c0,a0,n8,c5,c9],0x10028a0000000000000000000000280000),
([g5,c6,b0,c0,a0,e3,c5,c9],0x10018800188000000000000000000000000),
([e9,c6,b0,c0,a0,e3,c5,c9],0x1001a007b000000000000000000000000),
([c8,D2,b0,c0,a0,e3,c5,c9],0x10001a0000000000000000000000000),
([x3,c6,b0,c0,a0,e3,c5,c9],0x10018800188000000000000000000000000),
([c8,c6,b0,g8,a0,e3,c5,c9],0x1002ca002ca000000000000000000000000),
([c8,c7,d1,b0,a0,d8,c5,f8],0x1000000000000000001c900000000000),
([c8,c7,b0,e4,a0,d8,c5,c9],0x10000000000000000000000000000),
([d2,c7,b0,c0,a0,f3,c5,c9],0x10000000000000000002800000006000),
([d2,c7,d1,c0,a0,d4,c5,c9],0x100000004c000002000000000000600070),
([d2,c7,b0,c0,a0,l5,c5,c9],0x100002bb00000007a000000004f000000000),
([c7,b0,c0,a0,e6,d4,c5,c9],0x10000000000000000000000000000),
([d2,b0,c0,a0,d3,d4,c5,c9],0x100000000000003d00000007900002d0000),
([c8,c7,c6,b0,m6,a0,c5,F1],0x1000000003eb000000000004e000000000),
([c8,c7,c6,m6,k1,a0,c5,F1],0x1000003eb0000000000000004e00000000),
([c8,c7,c6,b0,e4,a0,c5,i3],0x100000004804800000000000000000000),
([c7,c6,b0,d7,c0,a0,c5,i4],0x10000000000000000000000000000),
([c8,d0,c6,b0,e4,a0,c5,d5],0x10001d900004aa0000000000004e000000000),
([c7,c6,d1,d7,c0,a0,c5,d5],0x10000000000000290000002f9000000000),
([c7,e5,b0,d7,c0,a0,c5,d5],0x1000048e00000000002f90002ad00000000000),
([c8,c7,c6,e4,a0,d4,c5,i3],0x1001ed03ec0000000000000000000000000),
([c6,b0,d7,c0,a0,d3,c5,d5],0x10003db00000000000000001fa000000000),
([d2,c6,b0,c0,d3,d4,c5,d5],0x1000002da0000007d00000000000000001fa0)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
noncomputable def b17_D6 : List StD := ([
([g7,e5,d1,a0,c5],0x10004d80000006a0),
([c8,c6,b0,l4,a0,e0],0x1002890001000006c02c04da002bc06c),
([d2,d0,d1,b0,a0,f8],0x1001905f0000018c002d001c905f02d0),
([d0,e5,d1,d7,a0,c5],0x100029c00000000018c002d0),
([d2,e5,b0,h7,a0,c5],0x10000029c00000001c90029c0),
([c8,c6,b0,h7,a0,f8],0x100001901ff0001c9001ff005e8001ff0),
([g7,c6,d1,e7,a0,c5],0x1000001ba0000000006a0),
([c6,b0,a0u,c0,a0,c5],0x1000000000000000),
([c6,b0,a0q,c0,a0,c5],0x100000000039c00001a00),
([c6,b0,F2,c0,a0,c5],0x1000000000000018c00),
([c7,d1,d7,h9,a0,c5],0x100000600000001f90001f9),
([c6,b0,a0s,c0,a0,c5],0x1000000000000000),
([c6,b0,a0t,c0,a0,c5],0x1000000000000000),
([c6,d7,h7,c0,a0,c5],0x10005800290000000000),
([g7,b0,f6,c0,a0,c5],0x100000060007d000000),
([k4,b0,f6,c0,a0,c5],0x1000000000000000),
([k4,b0,E7,c0,a0,c5],0x100000000000048c000),
([d0,b0,d7,c0,a0,f8],0x100001905f05f01905f05f00018c000),
([c6,b0,c0,a0p,a0,c5],0x1000000000000000),
([c6,b0,c0,a0r,a0,c5],0x1000000000000000),
([c8,c6,a0w,s7,a0,c5],0x10000000004c0002be002be0),
([c8,a0v,b0,s7,a0,c5],0x10000004c01ff000029c05e9029c029c029c),
([c6,b0,y2,g8,a0,c5],0x100000000039e000039e00),
([g5,b0,f6,g8,a0,c5],0x100000039f002d9039f0002d9000),
([c6,d7,e4,o6,a0,c5],0x1001901ea019c000001ea003d001ea039a0),
([c6,b0,y5,o6,a0,c5],0x10002880000002880000288039a0),
([d0,b0,c0,a0,e6,f8],0x1019020000005f001c9000200),
([c6,b0,e7,c0,n0,c5],0x1000000000000000),
([c6,d1,c0,a0,n0,c5],0x1000002d0002f80000000),
([e5,b0,c0,a0,n0,c5],0x100000000005a00000),
([c6,d7,e4,a0,d3,c5],0x103d00001ea0001ea0003d0005a0),
([c6,b0,e4,e6,d3,c5],0x103d00002fa0002fa0003d0005a0),
([e5,b0,c0,e6,e3,c5],0x100000000029c018c00000),
([d2,b0,c0,a0,e3,f8],0x101a02000000029d018c00020018c),
([b0,d7,c0,a0,e0,c9],0x100000005d002d004f0000),
([b0,c0,a0,e6,e0,c9],0x10039b0039b0000000002d00),
([c6,b0,g8,l0,d8,c5],0x1000000000000000),
([c6,b0,c0,y4,d8,c5],0x1000000000000000),
([c7,d7,c0,a0,i8,c5],0x1000004c0000007e0000),
([c6,q8,c0,a0,d4,c5],0x1000001ea000000190001ea0),
([c6,v5,c0,a0,d4,c5],0x1000000000000000),
([c8,y6,c0,e3,d4,c5],0x10040001d80000001d801d801d8001d8),
([c8,e8,d3,d8,d4,c5],0x10000200000000000),
([c8,c6,b0,a0,F3,c5],0x102880048d002bd0019c04e0004e04e048d0288019c),
([c7,d1,d7,a0,c5,f8],0x10002ad01900002d000001f9001f9),
([c7,d7,e4,a0,c5,c9],0x100004c03d0000007e07e03d03d0),
([b0,q8,c0,a0,c5,c9],0x100001f90000000001901f90),
([b0,c0,a0,n0,c5,c9],0x1003da0000000000000),
([b0,c0,e6,e3,c5,c9],0x1000000000000000),
([c6,b0,c0,n0,c5,d5],0x1000000000000000),
([c8,d0,c6,b0,c0,h8,l5],0x1003dc000000001b004000000000),
([c8,c6,b0,e4,a0,e0,j6],0x10019f0004db00005df002ae0000000000),
([c8,c6,b0,c0,a0,e0,i8],0x100400000005de00004f001b000000),
([c8,b0,c0,a0,e0,d4,q7],0x1000000002ae0000004dc0005d0000),
([c8,c7,c6,b0,q9,j0,c5],0x1000000000000000000002bb0),
([c8,d0,c6,b0,q9,a0,c5],0x103dc0000000000007f00000000),
([c7,c6,d1,d7,j8,a0,c5],0x1000000000000000000000),
([c7,c6,d1,v4,c0,a0,c5],0x10000000029000002f900000000),
([c7,e5,b0,v4,c0,a0,c5],0x10000000002f9002ad0000000000),
([c7,b0,d7,e7,h9,a0,c5],0x1000000000000000000000),
([c7,b0,y3,c0,j0,a0,c5],0x1000000000000000000000),
([c7,g9,d7,c0,j0,a0,c5],0x10000000000002bb000000000),
([c6,b0,h7,c0,a0,e6,c5],0x10000000002900000000001c900),
([c6,v6,d9,c0,a0,e0,c5],0x1000000000000000000000),
([c6,d1,d7,c0,a0,e3,c5],0x10000000000002902900000018c00),
([c6,b0,v4,c0,a0,d3,c5],0x103db0000000000001fa00000000),
([c6,d1,b0,c0,e6,e3,c5],0x100000000000029000000018c00),
([c6,b0,v6,c0,a0,e0,c9],0x1000000018a000018a0000000001a0),
([q2,b0,d9,c0,a0,e0,c9],0x10000000000018a0000000000),
([c6,b0,c0,a0,l0,e0,c9],0x10000000000000000001a039d00),
([c6,b0,c0,l0,e0,d8,c5],0x1000000000000000039d00000),
([c7,e5,d1,d7,a0,f3,c5],0x100000000018d000000006a0000),
([d2,c7,b0,c0,a0,y7,c5],0x10000000000000000006000),
([g7,c6,d1,c0,a0,f3,c5],0x10000001ba0007d000000002d0001ea0),
([g7,c6,b0,c0,a0,f3,c5],0x10000000007d000000002d0000),
([d0,c6,d7,c0,a0,f3,c5],0x10000000000000000029029000),
([d2,c7,d1,c0,a0,i8,c5],0x100000002000000000048b00070),
([c7,b0,c0,a0,e6,i8,c5],0x1000000000000000000000),
([d2,b0,c0,a0,d3,i8,c5],0x1000000000000004d90005d0000),
([c6,d7,c0,a0,e0,d4,c5],0x100001fa00003d0000000000000),
([c6,b0,c0,e6,e0,d4,c5],0x1000000003d0000000001a0000),
([d2,b0,c0,a0,e0,d4,c9],0x1000000003d00000039b0002d0000),
([c8,c6,b0,a0,d4,F3,c5],0x1004db0000000048d00000000288000),
([d2,c7,d1,b0,a0,c9,i4],0x1000000000000000000000),
([d2,c7,b0,q9,a0,c5,c9],0x1002bb0000000000000000000),
([c7,d1,d7,e7,a0,c5,c9],0x1000000000000000000000),
([g7,b0,c0,j0,a0,c5,c9],0x100000000000000000003da00),
([c6,b0,g8,a0,l0,c5,c9],0x1002d9002d900000000000000000),
([c7,b0,e4,a0,e6,c5,c9],0x100000000000000000003d00),
([b0,d7,c0,a0,e3,c5,c9],0x100000000000000000007e00),
([c7,d7,c0,a0,f3,c5,c9],0x1000000000000000000000),
([c7,d7,c0,a0,l5,c5,c9],0x100002bb0000000000000004f00),
([d7,c0,a0,d3,d4,c5,c9],0x100000000000003d0000001900),
([b0,c0,e6,d3,d4,c5,c9],0x100000000000003d00000000),
([c7,c6,d1,d7,a0,c5,i4],0x1000000000000000000000),
([c7,b0,d7,c0,a0,c9,i4],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
noncomputable def b17_D5 : List StD := ([
([d0,d1,d7,a0,f8],0x1001905f0000018c002d),
([e5,d7,h7,a0,c5],0x10000029c00000),
([d2,b0,h7,a0,f8],0x100001901ff0001c9001ff),
([c6,a0x,e4,a0,c5],0x10019c000003d0039a0),
([c6,q8,e4,a0,c5],0x1000000019005a0),
([c6,d1,e7,n0,c5],0x1000002f800000),
([e5,d1,a0,n0,c5],0x1000002f800000),
([b0,c0,e6,e3,f8],0x101a019000000029d018c),
([d2,b0,c0,a0,e0,i8],0x10000000005dd005d0000),
([c6,d1,F2,c0,a0,c5],0x100000000290000018c00),
([v6,d9,c0,a0,e0,c9],0x10000000000018a0000),
([g7,e5,d1,a0,f3,c5],0x10000004d80000002d000),
([c7,d7,c0,a0,y7,c5],0x1000000000000000),
([d7,c0,a0,d3,i8,c5],0x100000000000001900),
([b0,c0,e6,d3,i8,c5],0x1000000000000000),
([d7,c0,a0,e0,d4,c9],0x1000000003d0000000),
([b0,c0,e6,e0,d4,c9],0x1000000003d0000000),
([c7,d7,q9,a0,c5,c9],0x1002bb0000000000000),
([c7,d1,d7,a0,c9,i4],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
noncomputable def b17_D4 : List StD := ([
([d7,h7,a0,f8],0x100001901ff0),
([d7,c0,a0,e0,i8],0x10000000000),
([b0,c0,e6,e0,i8],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
def b17_D3 : List StD := []
theorem b17_I3 : LevelN false b17_T 3 b17_D3 := by intro s h; cases h
theorem b17_C4x0:lv false b17_T b17_t 3 b17_D3 b17_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I4 : LevelN false b17_T 4 b17_D4 := levelStep b17_B b17_W b17_I3 (chunks 24 b17_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C4x0
  ))
theorem b17_C5x0:lv false b17_T b17_t 4 b17_D4 b17_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I5 : LevelN false b17_T 5 b17_D5 := levelStep b17_B b17_W b17_I4 (chunks 24 b17_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C5x0
  ))
theorem b17_C6x0:lv false b17_T b17_t 5 b17_D5 b17_D6 0:=lF (by decide +kernel)
theorem b17_C6x1:lv false b17_T b17_t 5 b17_D5 b17_D6 1:=lF (by decide +kernel)
theorem b17_C6x2:lv false b17_T b17_t 5 b17_D5 b17_D6 2:=lF (by decide +kernel)
theorem b17_C6x3:lv false b17_T b17_t 5 b17_D5 b17_D6 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I6 : LevelN false b17_T 6 b17_D6 := levelStep b17_B b17_W b17_I5 (chunks 24 b17_D6 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C6x0
  · exact b17_C6x1
  · exact b17_C6x2
  · exact b17_C6x3
  ))
theorem b17_C7x0:lv false b17_T b17_t 6 b17_D6 b17_D7 0:=lF (by decide +kernel)
theorem b17_C7x1:lv false b17_T b17_t 6 b17_D6 b17_D7 1:=lF (by decide +kernel)
theorem b17_C7x2:lv false b17_T b17_t 6 b17_D6 b17_D7 2:=lF (by decide +kernel)
theorem b17_C7x3:lv false b17_T b17_t 6 b17_D6 b17_D7 3:=lF (by decide +kernel)
theorem b17_C7x4:lv false b17_T b17_t 6 b17_D6 b17_D7 4:=lF (by decide +kernel)
theorem b17_C7x5:lv false b17_T b17_t 6 b17_D6 b17_D7 5:=lF (by decide +kernel)
theorem b17_C7x6:lv false b17_T b17_t 6 b17_D6 b17_D7 6:=lF (by decide +kernel)
theorem b17_C7x7:lv false b17_T b17_t 6 b17_D6 b17_D7 7:=lF (by decide +kernel)
theorem b17_C7x8:lv false b17_T b17_t 6 b17_D6 b17_D7 8:=lF (by decide +kernel)
theorem b17_C7x9:lv false b17_T b17_t 6 b17_D6 b17_D7 9:=lF (by decide +kernel)
theorem b17_C7x10:lv false b17_T b17_t 6 b17_D6 b17_D7 10:=lF (by decide +kernel)
theorem b17_C7x11:lv false b17_T b17_t 6 b17_D6 b17_D7 11:=lF (by decide +kernel)
theorem b17_C7x12:lv false b17_T b17_t 6 b17_D6 b17_D7 12:=lF (by decide +kernel)
theorem b17_C7x13:lv false b17_T b17_t 6 b17_D6 b17_D7 13:=lF (by decide +kernel)
theorem b17_C7x14:lv false b17_T b17_t 6 b17_D6 b17_D7 14:=lF (by decide +kernel)
theorem b17_C7x15:lv false b17_T b17_t 6 b17_D6 b17_D7 15:=lF (by decide +kernel)
theorem b17_C7x16:lv false b17_T b17_t 6 b17_D6 b17_D7 16:=lF (by decide +kernel)
theorem b17_C7x17:lv false b17_T b17_t 6 b17_D6 b17_D7 17:=lF (by decide +kernel)
theorem b17_C7x18:lv false b17_T b17_t 6 b17_D6 b17_D7 18:=lF (by decide +kernel)
theorem b17_C7x19:lv false b17_T b17_t 6 b17_D6 b17_D7 19:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I7 : LevelN false b17_T 7 b17_D7 := levelStep b17_B b17_W b17_I6 (chunks 24 b17_D7 20 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C7x0
  · exact b17_C7x1
  · exact b17_C7x2
  · exact b17_C7x3
  · exact b17_C7x4
  · exact b17_C7x5
  · exact b17_C7x6
  · exact b17_C7x7
  · exact b17_C7x8
  · exact b17_C7x9
  · exact b17_C7x10
  · exact b17_C7x11
  · exact b17_C7x12
  · exact b17_C7x13
  · exact b17_C7x14
  · exact b17_C7x15
  · exact b17_C7x16
  · exact b17_C7x17
  · exact b17_C7x18
  · exact b17_C7x19
  ))
theorem b17_C8x0:lv false b17_T b17_t 7 b17_D7 b17_D8 0:=lF (by decide +kernel)
theorem b17_C8x1:lv false b17_T b17_t 7 b17_D7 b17_D8 1:=lF (by decide +kernel)
theorem b17_C8x2:lv false b17_T b17_t 7 b17_D7 b17_D8 2:=lF (by decide +kernel)
theorem b17_C8x3:lv false b17_T b17_t 7 b17_D7 b17_D8 3:=lF (by decide +kernel)
theorem b17_C8x4:lv false b17_T b17_t 7 b17_D7 b17_D8 4:=lF (by decide +kernel)
theorem b17_C8x5:lv false b17_T b17_t 7 b17_D7 b17_D8 5:=lF (by decide +kernel)
theorem b17_C8x6:lv false b17_T b17_t 7 b17_D7 b17_D8 6:=lF (by decide +kernel)
theorem b17_C8x7:lv false b17_T b17_t 7 b17_D7 b17_D8 7:=lF (by decide +kernel)
theorem b17_C8x8:lv false b17_T b17_t 7 b17_D7 b17_D8 8:=lF (by decide +kernel)
theorem b17_C8x9:lv false b17_T b17_t 7 b17_D7 b17_D8 9:=lF (by decide +kernel)
theorem b17_C8x10:lv false b17_T b17_t 7 b17_D7 b17_D8 10:=lF (by decide +kernel)
theorem b17_C8x11:lv false b17_T b17_t 7 b17_D7 b17_D8 11:=lF (by decide +kernel)
theorem b17_C8x12:lv false b17_T b17_t 7 b17_D7 b17_D8 12:=lF (by decide +kernel)
theorem b17_C8x13:lv false b17_T b17_t 7 b17_D7 b17_D8 13:=lF (by decide +kernel)
theorem b17_C8x14:lv false b17_T b17_t 7 b17_D7 b17_D8 14:=lF (by decide +kernel)
theorem b17_C8x15:lv false b17_T b17_t 7 b17_D7 b17_D8 15:=lF (by decide +kernel)
theorem b17_C8x16:lv false b17_T b17_t 7 b17_D7 b17_D8 16:=lF (by decide +kernel)
theorem b17_C8x17:lv false b17_T b17_t 7 b17_D7 b17_D8 17:=lF (by decide +kernel)
theorem b17_C8x18:lv false b17_T b17_t 7 b17_D7 b17_D8 18:=lF (by decide +kernel)
theorem b17_C8x19:lv false b17_T b17_t 7 b17_D7 b17_D8 19:=lF (by decide +kernel)
theorem b17_C8x20:lv false b17_T b17_t 7 b17_D7 b17_D8 20:=lF (by decide +kernel)
theorem b17_C8x21:lv false b17_T b17_t 7 b17_D7 b17_D8 21:=lF (by decide +kernel)
theorem b17_C8x22:lv false b17_T b17_t 7 b17_D7 b17_D8 22:=lF (by decide +kernel)
theorem b17_C8x23:lv false b17_T b17_t 7 b17_D7 b17_D8 23:=lF (by decide +kernel)
theorem b17_C8x24:lv false b17_T b17_t 7 b17_D7 b17_D8 24:=lF (by decide +kernel)
theorem b17_C8x25:lv false b17_T b17_t 7 b17_D7 b17_D8 25:=lF (by decide +kernel)
theorem b17_C8x26:lv false b17_T b17_t 7 b17_D7 b17_D8 26:=lF (by decide +kernel)
theorem b17_C8x27:lv false b17_T b17_t 7 b17_D7 b17_D8 27:=lF (by decide +kernel)
theorem b17_C8x28:lv false b17_T b17_t 7 b17_D7 b17_D8 28:=lF (by decide +kernel)
theorem b17_C8x29:lv false b17_T b17_t 7 b17_D7 b17_D8 29:=lF (by decide +kernel)
theorem b17_C8x30:lv false b17_T b17_t 7 b17_D7 b17_D8 30:=lF (by decide +kernel)
theorem b17_C8x31:lv false b17_T b17_t 7 b17_D7 b17_D8 31:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I8 : LevelN false b17_T 8 b17_D8 := levelStep b17_B b17_W b17_I7 (chunks 24 b17_D8 32 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C8x0
  · exact b17_C8x1
  · exact b17_C8x2
  · exact b17_C8x3
  · exact b17_C8x4
  · exact b17_C8x5
  · exact b17_C8x6
  · exact b17_C8x7
  · exact b17_C8x8
  · exact b17_C8x9
  · exact b17_C8x10
  · exact b17_C8x11
  · exact b17_C8x12
  · exact b17_C8x13
  · exact b17_C8x14
  · exact b17_C8x15
  · exact b17_C8x16
  · exact b17_C8x17
  · exact b17_C8x18
  · exact b17_C8x19
  · exact b17_C8x20
  · exact b17_C8x21
  · exact b17_C8x22
  · exact b17_C8x23
  · exact b17_C8x24
  · exact b17_C8x25
  · exact b17_C8x26
  · exact b17_C8x27
  · exact b17_C8x28
  · exact b17_C8x29
  · exact b17_C8x30
  · exact b17_C8x31
  ))
theorem b17_C9x0:lv false b17_T b17_t 8 b17_D8 b17_D9 0:=lF (by decide +kernel)
theorem b17_C9x1:lv false b17_T b17_t 8 b17_D8 b17_D9 1:=lF (by decide +kernel)
theorem b17_C9x2:lv false b17_T b17_t 8 b17_D8 b17_D9 2:=lF (by decide +kernel)
theorem b17_C9x3:lv false b17_T b17_t 8 b17_D8 b17_D9 3:=lF (by decide +kernel)
theorem b17_C9x4:lv false b17_T b17_t 8 b17_D8 b17_D9 4:=lF (by decide +kernel)
theorem b17_C9x5:lv false b17_T b17_t 8 b17_D8 b17_D9 5:=lF (by decide +kernel)
theorem b17_C9x6:lv false b17_T b17_t 8 b17_D8 b17_D9 6:=lF (by decide +kernel)
theorem b17_C9x7:lv false b17_T b17_t 8 b17_D8 b17_D9 7:=lF (by decide +kernel)
theorem b17_C9x8:lv false b17_T b17_t 8 b17_D8 b17_D9 8:=lF (by decide +kernel)
theorem b17_C9x9:lv false b17_T b17_t 8 b17_D8 b17_D9 9:=lF (by decide +kernel)
theorem b17_C9x10:lv false b17_T b17_t 8 b17_D8 b17_D9 10:=lF (by decide +kernel)
theorem b17_C9x11:lv false b17_T b17_t 8 b17_D8 b17_D9 11:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I9 : LevelN false b17_T 9 b17_D9 := levelStep b17_B b17_W b17_I8 (chunks 24 b17_D9 12 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C9x0
  · exact b17_C9x1
  · exact b17_C9x2
  · exact b17_C9x3
  · exact b17_C9x4
  · exact b17_C9x5
  · exact b17_C9x6
  · exact b17_C9x7
  · exact b17_C9x8
  · exact b17_C9x9
  · exact b17_C9x10
  · exact b17_C9x11
  ))
theorem b17_C10x0:lv false b17_T b17_t 9 b17_D9 b17_D10 0:=lF (by decide +kernel)
theorem b17_C10x1:lv false b17_T b17_t 9 b17_D9 b17_D10 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I10 : LevelN false b17_T 10 b17_D10 := levelStep b17_B b17_W b17_I9 (chunks 24 b17_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C10x0
  · exact b17_C10x1
  ))
theorem b17_C11x0:lv false b17_T b17_t 10 b17_D10 b17_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I11 : LevelN false b17_T 11 b17_D11 := levelStep b17_B b17_W b17_I10 (chunks 24 b17_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C11x0
  ))
theorem b17_L : LowN false b17_R b17_T 12 := lowSearch b17_B b17_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b17_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b17_T
theorem graph_proper : proper graph := (baseOK_ok b17_B).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = gfun (sample r) := by unfold gfun; decide +kernel
theorem theEval (C : Circuit) (h : FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
theorem fromOut (u : Bool) (C : Circuit) (legal : FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (out : Repr u ((execute C.gates theInputs).map (nrm u)) graph) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok b17_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b17_T) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper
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
theorem physical (u : Bool) (C : Circuit) (legal : FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=gfun x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  exact fromOut u C legal mono out
theorem physicalN (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=!(gfun x)) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    refine (theEval C legal C.output r).trans ((computes (sample r)).trans ?_)
    rw [←theTable r]
    exact (bit_neg r graph).symm
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  refine fromOut true C legal (by simp) ?_
  unfold Repr at out ⊢
  rwa [nrm_neg] at out
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b17_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340282366920784686700851922217960734720 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.and, [8, 6]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.and, [12, 5]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.and, [14, 4]⟩, ⟨GateOp.or, [16, 6]⟩, ⟨GateOp.and, [15, 17]⟩]
theorem wfits : FanInTwo ⟨wg, 18⟩ := by
  intro g hg
  simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
theorem weval : ∀ x : Fin 7 → Bool, Circuit.eval ⟨wg, 18⟩ (List.ofFn x) = ffun x := by
  decide +kernel
theorem notmem (g : Gate) (h : isNot g = true) : g.op = GateOp.not := by
  obtain ⟨op, l⟩ := g
  cases op <;> simp_all [isNot]
theorem isNotOf (g : Gate) (h : g.op = GateOp.not) : isNot g = true := by
  simp [isNot, h]
theorem bc_lt (gs : List Gate) (h : ∃ g ∈ gs, g.op = GateOp.not) : gs.countP (fun q => !isNot q) < gs.length := by
  obtain ⟨g, mem, op⟩ := h
  rcases Nat.lt_or_ge (gs.countP (fun q => !isNot q)) gs.length with h | h
  · exact h
  · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g mem
    simp [isNotOf g op] at eq
theorem no_nots (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩) (h : ¬ ∃ g ∈ gs, g.op = GateOp.not) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g m
  have k := (hg g m).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at k
  rcases k with k | k | k
  · exact Or.inl k
  · exact Or.inr k
  · exact absurd ⟨g, m, k⟩ h
theorem mono_low (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩) (h : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = gfun x) : 12 ≤ gs.length := by
  obtain ⟨k,hk,run⟩ := physical false ⟨gs, o⟩ hg (fun _ g m => by
    rcases h g m with e | e <;> simp [isNot, e]) he
  have le := List.countP_le_length (p := fun g => !isNot g) (l := gs)
  by_contra! small
  exact excludes b17_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b9_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_109960__k12

theorem PEqualNP.Outside.V_meta_109960__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920784686700851922217960734720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920784686700851922217960734720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_109960__k12.wg, 18⟩, PEqualNP.Outside.V_meta_109960__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_109960__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_109960__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega

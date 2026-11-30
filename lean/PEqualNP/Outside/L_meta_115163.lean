import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115163.Free

def joinLimbs (hi lo : Nat) : Nat := (hi <<< 64) ||| lo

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

theorem live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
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
  if h : r.val < 128-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(128-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 128 (128-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 128-d.val <;> simp [shifted,h,r.isLt]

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

def raw : List Sig := [BitVec.ofNat 128 (((0xaaaaaaaaaaaaaaaa : Nat) <<< 64) ||| 0xaaaaaaaaaaaaaaaa), BitVec.ofNat 128 (((0xcccccccccccccccc : Nat) <<< 64) ||| 0xcccccccccccccccc), BitVec.ofNat 128 (((0xf0f0f0f0f0f0f0f0 : Nat) <<< 64) ||| 0xf0f0f0f0f0f0f0f0), BitVec.ofNat 128 (((0xff00ff00ff00ff00 : Nat) <<< 64) ||| 0xff00ff00ff00ff00), BitVec.ofNat 128 (((0xffff0000ffff0000 : Nat) <<< 64) ||| 0xffff0000ffff0000), BitVec.ofNat 128 (((0xffffffff00000000 : Nat) <<< 64) ||| 0xffffffff00000000), BitVec.ofNat 128 (((0xffffffffffffffff : Nat) <<< 64) ||| 0x0)]
def goal : Sig := BitVec.ofNat 128 (((0xeee0eac0eae0eac0 : Nat) <<< 64) ||| 0xeee0aa80eae0aa00)
def SignedBound : Prop := ∀ (k : Nat) (S : Finset Sig), S ⊆ raw.toFinset → k ≤ 9 → ¬ Live true goal k S
end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def targetFun (x : Fin 7 → Bool) : Bool :=
  Nat.testBit (((0xeee0eac0eae0eac0 : Nat) <<< 64) ||| 0xeee0aa80eae0aa00) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)

def sample (r : Row) (j : Fin 7) : Bool := bit r (raw.getD j.val zero)
theorem sample_target : ∀ r : Row, bit r goal = targetFun (sample r) := by decide +kernel
theorem sample_list : List.ofFn (fun j : Fin 7 => raw.getD j.val zero) = raw := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = raw.map (bit r) := by
  rw [←sample_list, List.map_ofFn]
  rfl
theorem table_eval (C : Circuit) (h : FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates raw).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl

theorem countLower (cert : SignedBound) (C : Circuit) (h : FanInTwo C)
    (he : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = targetFun x) :
    10 ≤ C.gates.countP (fun g => !isNot g) := by
  classical
  have ge : (execute C.gates raw).getD C.output zero = goal := by
    apply bit_ext
    intro r
    exact (table_eval C h C.output r).trans ((he (sample r)).trans (sample_target r).symm)
  have rep := get_rep (u := true) (execute C.gates raw) C.output
  rw [ge] at rep
  unfold Repr at rep
  have pg : bit 0 goal = false := by decide +kernel
  have pr : proper goal := by unfold proper; decide +kernel
  rw [nrm_id pg] at rep
  obtain ⟨k,S,hk,run,sub⟩ := extract C.gates raw h (by simp) pr (rep.resolve_right (fun h => h pr))
  have plain : raw.all plainWord = true := by decide +kernel
  rw [nrm_map plain] at sub
  have sub' : S ⊆ raw.toFinset := fun a ha => List.mem_toFinset.mpr (sub a ha)
  by_contra! small
  exact cert k S sub' (by omega) run

theorem gateLower (cert : SignedBound) (C : Circuit) (h : FanInTwo C)
    (used : ∃ g ∈ C.gates, g.op = GateOp.not)
    (he : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = targetFun x) : 11 ≤ C.size := by
  obtain ⟨g,hg,ng⟩ := used
  have hc := countLower cert C h he
  change 11 ≤ C.gates.length
  by_contra! small
  have all := (List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length
    (by omega : C.gates.length ≤ C.gates.countP (fun g => !isNot g)))) g hg
  simp [isNot,ng] at all
set_option maxRecDepth 16000 in
theorem witness11 : ∃ C : Circuit, Monotone2 C ∧ C.size = 11 ∧
    ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = targetFun x := by
  let C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [7, 16]⟩], 17⟩
  refine ⟨C, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem solve (cert : SignedBound) : ∀ s : Nat, HasCircuitSize 7 targetFun s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = targetFun x := by
  intro s hs
  obtain ⟨C,legal,sz,he⟩ := hs
  by_cases used : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨D,mono,ds,de⟩ := witness11
    exact ⟨D,mono,(Nat.le_of_eq ds).trans ((gateLower cert C legal used he).trans sz),de⟩
  · refine ⟨C,?_,sz,he⟩
    intro g hg
    obtain ⟨ops,fan⟩ := legal g hg
    refine ⟨?_,fan⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ops ⊢
    rcases ops with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (used ⟨g,hg,h⟩)
end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free

def lowSixGoal : Sig := BitVec.ofNat 128 (((0xeee0aa80eae0aa00 : Nat) <<< 64) ||| 0xeee0aa80eae0aa00)
def lowSixRaw : List Sig := raw.take 6
def seventhWire : Sig := BitVec.ofNat 128 ((0xffffffffffffffff : Nat) <<< 64)
def foldToLowSix : List Move := [(seventhWire, 0, 64)]
def seventhEssential : List (Sig × Row × Row) := [(seventhWire,6,70)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem liftSeventh (h : Lower true lowSixRaw lowSixGoal 9) : Lower true raw goal 10 := by
  have folded : checkLift foldToLowSix goal raw lowSixRaw lowSixGoal seventhEssential = true := by decide +kernel
  have pt : proper goal := by unfold proper; decide +kernel
  have pc : proper lowSixGoal := by unfold proper; decide +kernel
  have lifted := lift_ok folded pt pc h
  have count : (seventhEssential.map Prod.fst).toFinset.card = 1 := by decide +kernel
  simpa only [count] using lifted

theorem signedFromGlobal (h : Lower true raw goal 10) : SignedBound := by
  intro k S sub small live
  let rs := list_run live S.toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  have hs : supply true (raw.map observe) ((S.toList.map observe).map (restrictRows (id : Row → Row))) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp (sub (Finset.mem_toList.mp ha))))
  have pg : proper goal := by unfold proper; decide +kernel
  have low := projected_bound (id : Row → Row) rs (observe_proper pg) Reach.start hs (L := 10) h
  omega

theorem signedFromLowSix (h : Lower true lowSixRaw lowSixGoal 9) : SignedBound :=
  signedFromGlobal (liftSeventh h)

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
def duplicateRows (x : Nat) : Sig := BitVec.ofNat 128 ((x <<< 64) ||| x)

def swapAxes (i j : Nat) : Move :=
  let a := raw.getD i zero
  let b := raw.getD j zero
  (a &&& ~~~b, b &&& ~~~a, Fin.ofNat 128 ((2^j)-(2^i)))

def setAxis (i : Nat) (value : Bool) : Move :=
  let a := raw.getD i zero
  let step := Fin.ofNat 128 (2^i)
  if value then (~~~a, zero, step) else (zero, a, step)

def s0Raw : List Sig := raw.take 5

def s0Goal : Sig := (duplicateRows 0xfca8f888fca8f888)

def s0Lower : Nat := 7

def s0Cuts : List (Sig × Nat) := []

def s0Witness : List (Sig × Row × Row) := [((duplicateRows 0xaaaaaaaaaaaaaaaa), 2, 3), ((duplicateRows 0xcccccccccccccccc), 1, 3), ((duplicateRows 0xf0f0f0f0f0f0f0f0), 8, 12), ((duplicateRows 0xff00ff00ff00ff00), 4, 12), ((duplicateRows 0xffff0000ffff0000), 5, 21)]

def s1Raw : List Sig := raw.take 5

def s1Goal : Sig := (duplicateRows 0xf888a888f888a888)

def s1Lower : Nat := 5

def s1Cuts : List (Sig × Nat) := []

def s1Witness : List (Sig × Row × Row) := [((duplicateRows 0xaaaaaaaaaaaaaaaa), 2, 3), ((duplicateRows 0xcccccccccccccccc), 1, 3), ((duplicateRows 0xf0f0f0f0f0f0f0f0), 9, 13), ((duplicateRows 0xff00ff00ff00ff00), 5, 13), ((duplicateRows 0xffff0000ffff0000), 12, 28)]

def s2Raw : List Sig := raw.take 3

def s2Goal : Sig := (duplicateRows 0xe8e8e8e8e8e8e8e8)

def s2Lower : Nat := 4

def s2Cuts : List (Sig × Nat) := []

def s2Witness : List (Sig × Row × Row) := [((duplicateRows 0xaaaaaaaaaaaaaaaa), 2, 3), ((duplicateRows 0xcccccccccccccccc), 1, 3), ((duplicateRows 0xf0f0f0f0f0f0f0f0), 1, 5)]

def s3Raw : List Sig := raw.take 4

def s3Goal : Sig := (duplicateRows 0xe8a8e8a8e8a8e8a8)

def s3Lower : Nat := 5

def s3Cuts : List (Sig × Nat) := [((duplicateRows 0xff00ff00ff00ff00), 4)]

def s3Witness : List (Sig × Row × Row) := [((duplicateRows 0xaaaaaaaaaaaaaaaa), 2, 3), ((duplicateRows 0xcccccccccccccccc), 1, 3), ((duplicateRows 0xf0f0f0f0f0f0f0f0), 1, 5), ((duplicateRows 0xff00ff00ff00ff00), 6, 14)]

def s4Raw : List Sig := raw.take 4

def s4Goal : Sig := (duplicateRows 0xa880a880a880a880)

def s4Lower : Nat := 5

def s4Cuts : List (Sig × Nat) := [((duplicateRows 0xaaaaaaaaaaaaaaaa), 4)]

def s4Witness : List (Sig × Row × Row) := [((duplicateRows 0xaaaaaaaaaaaaaaaa), 6, 7), ((duplicateRows 0xcccccccccccccccc), 5, 7), ((duplicateRows 0xf0f0f0f0f0f0f0f0), 3, 7), ((duplicateRows 0xff00ff00ff00ff00), 3, 11)]

def s5Raw : List Sig := raw.take 4

def s5Goal : Sig := (duplicateRows 0xeae8eae8eae8eae8)

def s5Lower : Nat := 5

def s5Cuts : List (Sig × Nat) := [((duplicateRows 0xff00ff00ff00ff), 4)]

def s5Witness : List (Sig × Row × Row) := [((duplicateRows 0xaaaaaaaaaaaaaaaa), 2, 3), ((duplicateRows 0xcccccccccccccccc), 1, 3), ((duplicateRows 0xf0f0f0f0f0f0f0f0), 1, 5), ((duplicateRows 0xff00ff00ff00ff00), 1, 9)]

def s6Raw : List Sig := raw.take 5

def s6Goal : Sig := (duplicateRows 0xfca8eca8fca8eca8)

def s6Lower : Nat := 5

def s6Cuts : List (Sig × Nat) := []

def s6Witness : List (Sig × Row × Row) := [((duplicateRows 0xaaaaaaaaaaaaaaaa), 2, 3), ((duplicateRows 0xcccccccccccccccc), 1, 3), ((duplicateRows 0xf0f0f0f0f0f0f0f0), 1, 5), ((duplicateRows 0xff00ff00ff00ff00), 2, 10), ((duplicateRows 0xffff0000ffff0000), 12, 28)]

def s7Raw : List Sig := raw.take 6

def s7Goal : Sig := (duplicateRows 0xeee0aa80eae0aa00)

def s7Lower : Nat := 9

def s7Cuts : List (Sig × Nat) := [((duplicateRows 0xcccccccccccccccc), 7), ((duplicateRows 0xffffffff), 5), ((duplicateRows 0xf000f000f000f0), 5), ((duplicateRows 0xff00ff00000000), 5), ((duplicateRows 0xf0f0f0f000000000), 5), ((duplicateRows 0xffff0000ffff0000), 5)]

def s7Witness : List (Sig × Row × Row) := [((duplicateRows 0xaaaaaaaaaaaaaaaa), 8, 9), ((duplicateRows 0xcccccccccccccccc), 20, 22), ((duplicateRows 0xf0f0f0f0f0f0f0f0), 17, 21), ((duplicateRows 0xff00ff00ff00ff00), 1, 9), ((duplicateRows 0xffff0000ffff0000), 5, 21), ((duplicateRows 0xffffffff00000000), 7, 39)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s0WitnessOK : checkEssential s0Goal s0Raw s0Witness = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s0Required : ∀ a ∈ s0Raw, Essential s0Goal s0Raw a := by
  intro a ha
  apply essential_ok s0WitnessOK a
  have eq : (s0Witness.map Prod.fst).toFinset = s0Raw.toFinset := by decide +kernel
  rw [eq]
  exact List.mem_toFinset.mpr ha

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s0SlicesFrom  : ∀ c ∈ s0Cuts, Slice true s0Raw s0Goal c.1 c.2 := by
  intro c hc
  simp [s0Cuts] at hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s0StockOf (noRun : Impossible true s0Goal (s0Lower-1) s0Raw.toFinset) : Lower true s0Raw s0Goal s0Lower := by
  exact lower_impossible (by unfold proper; decide +kernel) (essential_plain s0WitnessOK).1 (essential_plain s0WitnessOK).2 s0Required noRun

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s1WitnessOK : checkEssential s1Goal s1Raw s1Witness = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s1Required : ∀ a ∈ s1Raw, Essential s1Goal s1Raw a := by
  intro a ha
  apply essential_ok s1WitnessOK a
  have eq : (s1Witness.map Prod.fst).toFinset = s1Raw.toFinset := by decide +kernel
  rw [eq]
  exact List.mem_toFinset.mpr ha

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s1SlicesFrom  : ∀ c ∈ s1Cuts, Slice true s1Raw s1Goal c.1 c.2 := by
  intro c hc
  simp [s1Cuts] at hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s1StockOf (noRun : Impossible true s1Goal (s1Lower-1) s1Raw.toFinset) : Lower true s1Raw s1Goal s1Lower := by
  exact lower_impossible (by unfold proper; decide +kernel) (essential_plain s1WitnessOK).1 (essential_plain s1WitnessOK).2 s1Required noRun

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s2WitnessOK : checkEssential s2Goal s2Raw s2Witness = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s2Required : ∀ a ∈ s2Raw, Essential s2Goal s2Raw a := by
  intro a ha
  apply essential_ok s2WitnessOK a
  have eq : (s2Witness.map Prod.fst).toFinset = s2Raw.toFinset := by decide +kernel
  rw [eq]
  exact List.mem_toFinset.mpr ha

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s2SlicesFrom  : ∀ c ∈ s2Cuts, Slice true s2Raw s2Goal c.1 c.2 := by
  intro c hc
  simp [s2Cuts] at hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s2StockOf (noRun : Impossible true s2Goal (s2Lower-1) s2Raw.toFinset) : Lower true s2Raw s2Goal s2Lower := by
  exact lower_impossible (by unfold proper; decide +kernel) (essential_plain s2WitnessOK).1 (essential_plain s2WitnessOK).2 s2Required noRun

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s3WitnessOK : checkEssential s3Goal s3Raw s3Witness = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s3Required : ∀ a ∈ s3Raw, Essential s3Goal s3Raw a := by
  intro a ha
  apply essential_ok s3WitnessOK a
  have eq : (s3Witness.map Prod.fst).toFinset = s3Raw.toFinset := by decide +kernel
  rw [eq]
  exact List.mem_toFinset.mpr ha

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s3SlicesFrom (low2 : Lower true s2Raw s2Goal s2Lower) : ∀ c ∈ s3Cuts, Slice true s3Raw s3Goal c.1 c.2 := by
  intro c hc
  simp only [s3Cuts, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst c
  exact slice_correct (ms := [setAxis 3 true]) (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) low2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s3StockOf (noRun : Impossible true s3Goal (s3Lower-1) s3Raw.toFinset) : Lower true s3Raw s3Goal s3Lower := by
  exact lower_impossible (by unfold proper; decide +kernel) (essential_plain s3WitnessOK).1 (essential_plain s3WitnessOK).2 s3Required noRun

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s4WitnessOK : checkEssential s4Goal s4Raw s4Witness = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s4Required : ∀ a ∈ s4Raw, Essential s4Goal s4Raw a := by
  intro a ha
  apply essential_ok s4WitnessOK a
  have eq : (s4Witness.map Prod.fst).toFinset = s4Raw.toFinset := by decide +kernel
  rw [eq]
  exact List.mem_toFinset.mpr ha

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s4SlicesFrom (low2 : Lower true s2Raw s2Goal s2Lower) : ∀ c ∈ s4Cuts, Slice true s4Raw s4Goal c.1 c.2 := by
  intro c hc
  simp only [s4Cuts, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst c
  exact slice_correct (ms := [swapAxes 0 3, swapAxes 1 3, swapAxes 2 3, setAxis 0 true]) (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) low2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s4StockOf (noRun : Impossible true s4Goal (s4Lower-1) s4Raw.toFinset) : Lower true s4Raw s4Goal s4Lower := by
  exact lower_impossible (by unfold proper; decide +kernel) (essential_plain s4WitnessOK).1 (essential_plain s4WitnessOK).2 s4Required noRun

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s5WitnessOK : checkEssential s5Goal s5Raw s5Witness = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s5Required : ∀ a ∈ s5Raw, Essential s5Goal s5Raw a := by
  intro a ha
  apply essential_ok s5WitnessOK a
  have eq : (s5Witness.map Prod.fst).toFinset = s5Raw.toFinset := by decide +kernel
  rw [eq]
  exact List.mem_toFinset.mpr ha

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s5SlicesFrom (low2 : Lower true s2Raw s2Goal s2Lower) : ∀ c ∈ s5Cuts, Slice true s5Raw s5Goal c.1 c.2 := by
  intro c hc
  simp only [s5Cuts, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst c
  exact slice_correct (ms := [setAxis 3 false]) (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) low2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s5StockOf (noRun : Impossible true s5Goal (s5Lower-1) s5Raw.toFinset) : Lower true s5Raw s5Goal s5Lower := by
  exact lower_impossible (by unfold proper; decide +kernel) (essential_plain s5WitnessOK).1 (essential_plain s5WitnessOK).2 s5Required noRun

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s6WitnessOK : checkEssential s6Goal s6Raw s6Witness = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s6Required : ∀ a ∈ s6Raw, Essential s6Goal s6Raw a := by
  intro a ha
  apply essential_ok s6WitnessOK a
  have eq : (s6Witness.map Prod.fst).toFinset = s6Raw.toFinset := by decide +kernel
  rw [eq]
  exact List.mem_toFinset.mpr ha

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s6SlicesFrom  : ∀ c ∈ s6Cuts, Slice true s6Raw s6Goal c.1 c.2 := by
  intro c hc
  simp [s6Cuts] at hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s6StockOf (noRun : Impossible true s6Goal (s6Lower-1) s6Raw.toFinset) : Lower true s6Raw s6Goal s6Lower := by
  exact lower_impossible (by unfold proper; decide +kernel) (essential_plain s6WitnessOK).1 (essential_plain s6WitnessOK).2 s6Required noRun

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s7WitnessOK : checkEssential s7Goal s7Raw s7Witness = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s7Required : ∀ a ∈ s7Raw, Essential s7Goal s7Raw a := by
  intro a ha
  apply essential_ok s7WitnessOK a
  have eq : (s7Witness.map Prod.fst).toFinset = s7Raw.toFinset := by decide +kernel
  rw [eq]
  exact List.mem_toFinset.mpr ha

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s7SlicesFrom (low0 : Lower true s0Raw s0Goal s0Lower) (low1 : Lower true s1Raw s1Goal s1Lower) (low3 : Lower true s3Raw s3Goal s3Lower) (low4 : Lower true s4Raw s4Goal s4Lower) (low5 : Lower true s5Raw s5Goal s5Lower) (low6 : Lower true s6Raw s6Goal s6Lower) : ∀ c ∈ s7Cuts, Slice true s7Raw s7Goal c.1 c.2 := by
  intro c hc
  simp only [s7Cuts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_correct (ms := [swapAxes 1 5, swapAxes 3 5, swapAxes 4 5, setAxis 1 true]) (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) low0
  · exact slice_correct (ms := [swapAxes 1 4, swapAxes 3 4, setAxis 5 false]) (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) low1
  · exact slice_correct (ms := [swapAxes 0 1, swapAxes 1 2, swapAxes 2 4, swapAxes 3 5, setAxis 2 true, setAxis 3 false]) (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) low3
  · exact slice_correct (ms := [swapAxes 0 1, swapAxes 1 2, swapAxes 3 4, setAxis 3 false, setAxis 5 true]) (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) low4
  · exact slice_correct (ms := [swapAxes 2 4, setAxis 2 true, setAxis 5 true]) (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) low5
  · exact slice_correct (ms := [swapAxes 1 3, swapAxes 2 3, swapAxes 4 5, setAxis 4 true]) (by decide +kernel) (by decide +kernel) (by unfold proper; decide +kernel) low6

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem s7StockOf (noRun : Impossible true s7Goal (s7Lower-1) s7Raw.toFinset) : Lower true s7Raw s7Goal s7Lower := by
  exact lower_impossible (by unfold proper; decide +kernel) (essential_plain s7WitnessOK).1 (essential_plain s7WitnessOK).2 s7Required noRun
end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
theorem childSwap {u : Bool} {d : Nat} (hd : allowed u d) (ws : List Sig)
    (a b : Sig) (ka kb : Bool) :
    (childTwo ws a b d ka kb).Perm (childTwo ws b a (flipOp d) kb ka) := by
  unfold childTwo
  rw [bin_flip hd a b, List.erase_comm a b]
  apply List.Perm.cons
  cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ↓reduceIte]
  all_goals first | exact List.Perm.refl _ | exact List.Perm.swap _ _ _

theorem enumStepOrdered {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a.toNat < b.toNat → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  apply enum_step hn out
  intro a ha b hb d hd ka kb ne fresh pr sz
  rcases lt_or_gt_of_ne (fun eq => ne (BitVec.toNat_inj.mp eq)) with lt | gt
  · exact twoStep a ha b hb d hd ka kb lt fresh pr sz
  · have eq := bin_flip hd a b
    have perm := childSwap hd ws a b ka kb
    have hs := twoStep b hb a ha (flipOp d) (flip_flip hd).1 kb ka gt
      (eq ▸ fresh) (eq ▸ pr) (perm.length_eq ▸ sz)
    have eqSet : (childTwo ws a b d ka kb).toFinset = (childTwo ws b a (flipOp d) kb ka).toFinset := by
      ext x
      simpa only [List.mem_toFinset] using (perm.mem_iff : x ∈ _ ↔ x ∈ _)
    exact eqSet.symm ▸ hs

def collision (T : Sig) (ws : List Sig) (r s : Row) : Bool :=
  (bit r T != bit s T) && ws.all (fun w => bit r w == bit s w)

theorem collisionSound {T : Sig} {ws : List Sig} {r s : Row}
    (h : collision T ws r s = true) (cap : Nat) : Impossible true T cap ws.toFinset := by
  obtain ⟨diff,agree⟩ := Bool.and_eq_true_iff.mp h
  have d : bit r T ≠ bit s T := by simpa using diff
  intro k _ run
  obtain ⟨w,hw,sep⟩ := live_row_difference run d
  exact sep (beq_iff_eq.mp (List.all_eq_true.mp agree w (List.mem_toFinset.mp hw)))

theorem childTwoNodup {ws : List Sig} {a b : Sig} {d : Nat} (ka kb : Bool)
    (nd : ws.Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b)
    (fresh : bin d a b ∉ ws) : (childTwo ws a b d ka kb).Nodup := by
  unfold childTwo kept
  have nodup := nd
  have rn : ((ws.erase a).erase b).Nodup := (nodup.erase a).erase b
  have notA : a ∉ (ws.erase a).erase b := fun h => ((nodup.mem_erase_iff).mp (List.mem_of_mem_erase h)).1 rfl
  have notB : b ∉ (ws.erase a).erase b := fun h => (((nodup.erase a).mem_erase_iff).mp h).1 rfl
  have old : ∀ x ∈ (ws.erase a).erase b, x ∈ ws := fun _ h => List.mem_of_mem_erase (List.mem_of_mem_erase h)
  have ya : bin d a b ≠ a := by intro eq; apply fresh; rw [eq]; exact ha
  have yb : bin d a b ≠ b := by intro eq; apply fresh; rw [eq]; exact hb
  have yr : bin d a b ∉ (ws.erase a).erase b := fun h => fresh (old _ h)
  change (bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))).Nodup
  cases ka <;> cases kb <;> simp [kept,ya,yb,yr,notA,notB,rn,ne]
def candidatesDB (T : Sig) (r : Row) : List Sig → Sig
  | [] => T
  | w :: ws => (if bit r w then w else ~~~w) &&& candidatesDB T r ws

def indistDB (T : Sig) (ws : List Sig) : Bool := (List.finRange 128).any fun r => !(bit r T) && (candidatesDB T r ws != 0)
theorem candBitDB (T : Sig) (r s : Row) (ws : List Sig) :
    bit s (candidatesDB T r ws) = true ↔ bit s T = true ∧ ∀ w ∈ ws, bit r w = bit s w := by
  induction ws with
  | nil => simp [candidatesDB]
  | cons a ws ih =>
    have ba (x y : Sig) : bit s (x &&& y) = (bit s x && bit s y) := BitVec.getLsbD_and
    have bn (x : Sig) : bit s (~~~x) = !bit s x := by
      simp only [bit,BitVec.getLsbD_not,s.isLt,decide_true,Bool.true_and]
    cases hr : bit r a <;> cases hs : bit s a <;>
      simp only [candidatesDB,hr,Bool.false_eq_true,ite_false,ite_true,ba,bn,hs,Bool.and_eq_true,
        ih,List.forall_mem_cons] <;> simp_all

set_option maxRecDepth 8192 in
theorem indistDB_sound {T : Sig} {ws : List Sig} (bad : indistDB T ws = true) (k : Nat) :
    Impossible true T k ws.toFinset := by
  obtain ⟨s,_,hrow⟩ := List.any_eq_true.mp bad
  obtain ⟨hn,hbad⟩ := Bool.and_eq_true_iff.mp hrow
  have hn : bit s T = false := by simpa using hn
  intro l _ run
  have z : candidatesDB T s ws = 0 := by
    apply bit_ext
    intro r
    cases e : bit r (candidatesDB T s ws)
    · exact (bit_zero _).symm
    · obtain ⟨yes,all⟩ := (candBitDB _ _ _ _).mp e
      obtain ⟨w,hw,sep⟩ := live_row_difference run (show bit r T ≠ bit s T by simp [yes,hn])
      exact False.elim (sep (all w (List.mem_toFinset.mp hw)).symm)
  simp [z] at hbad

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free

structure FCNode where
  cap : Nat
  ws : List Sig
  history : List Choice
  tags : Nat
  deriving Inhabited

def compactChoices (d : Sig) (pool : List Sig) : List Choice → List Choice
  | [] => []
  | c :: cs => if availableB true d pool (choiceVal c) then compactChoices d pool cs
      else c :: compactChoices d (choiceVal c :: pool) cs

def needChoices (d : Sig) (raw : List Sig) (need : List Sig) : List Choice → List Choice
  | [] => []
  | c :: cs =>
    let v := choiceVal c
    if !availableB true d raw v && availableB true d need v then
      c :: needChoices d raw (c.2.1 :: c.2.2 :: need) cs
    else needChoices d raw need cs

def fcTryCut (raw : List Sig) (d : Sig) (L cap : Nat) (ws : List Sig) (cs : List Choice) : Bool :=
  let small := compactChoices d raw cs
  match makePool true d raw small with
  | none => false
  | some pool => poolCut true d L cap small.length pool ws

def fcCut (raw : List Sig) (d : Sig) (L cap : Nat) (ws : List Sig) (history : List Choice) : Bool :=
  fcTryCut raw d L cap ws [] || fcTryCut raw d L cap ws history.reverse ||
    fcTryCut raw d L cap ws (needChoices d raw ws history).reverse

def fcSlot (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : Nat :=
  let i := ws.idxOf a
  let j := ws.idxOf b
  ((j*(j-1)/2+i)*4+d)*4+ka.toNat+2*kb.toNat

def fcTag (w tags slot : Nat) : Nat := (tags >>> (w * slot)) &&& ((1 <<< w)-1)

def fcEqual (as bs : List Sig) : Bool := as.all (fun w => bs.contains w) && bs.all (fun w => as.contains w)

def fcChild (T : Sig) (raw : List Sig) (cuts : List (Sig × Nat)) (db : Array FCNode)
    (width i : Nat) (node : FCNode) (a b : Sig) (d : Nat) (ka kb : Bool) : Bool :=
  let y := bin d a b
  let ch := childTwo node.ws a b d ka kb
  if node.ws.contains y || y == zero || y == one || decide (node.cap < ch.length) then true else
    let tag := fcTag width node.tags (fcSlot node.ws a b d ka kb)
    if tag == 0 then indistDB T ch else
      if tag ≤ cuts.length then
        let bound := cuts.getD (tag-1) (0,0)
        fcCut raw bound.1 bound.2 (node.cap-1) ch ((d,a,b)::node.history)
      else
        let j := tag-1-cuts.length
        let other := db[j]?.getD default
        decide (j < i) && (other.cap == node.cap-1) && fcEqual ch other.ws

def fcCheck (T : Sig) (raw : List Sig) (cuts : List (Sig × Nat)) (db : Array FCNode)
    (width i : Nat) : Bool :=
  let node := db[i]?.getD default
  decide node.ws.Nodup && !node.ws.contains T &&
  node.ws.all (fun a => node.ws.all (fun b =>
    if a.toNat < b.toNat then (List.range 4).all (fun d =>
      [false,true].all (fun ka => [false,true].all (fun kb =>
        fcChild T raw cuts db width i node a b d ka kb))) else true))

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free

theorem fcTryCutSound {raw : List Sig} {T d : Sig} {L cap : Nat} {ws : List Sig}
    (slice : Slice true raw T d L) (nd : ws.Nodup) (cs : List Choice)
    (ok : fcTryCut raw d L cap ws cs = true) : Impossible true T cap ws.toFinset := by
  let small := compactChoices d raw cs
  change (match makePool true d raw small with
    | none => false
    | some pool => poolCut true d L cap small.length pool ws) = true at ok
  cases hp : makePool true d raw small with
  | none => simp [hp] at ok
  | some pool =>
    apply poolCut_sound slice small hp nd
    simpa only [hp] using ok

theorem fcCutSound {raw : List Sig} {T d : Sig} {L cap : Nat} {ws : List Sig}
    (slice : Slice true raw T d L) (nd : ws.Nodup) (cs : List Choice)
    (ok : fcCut raw d L cap ws cs = true) : Impossible true T cap ws.toFinset := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact fcTryCutSound slice nd _ h
    · exact fcTryCutSound slice nd _ h
  · exact fcTryCutSound slice nd _ h

theorem fcEqualSound {xs ys : List Sig} (h : fcEqual xs ys = true) : xs.toFinset = ys.toFinset := by
  obtain ⟨forward,backward⟩ := Bool.and_eq_true_iff.mp h
  ext w
  simp only [List.mem_toFinset]
  exact ⟨fun hw => List.contains_iff_mem.mp (List.all_eq_true.mp forward w hw),
         fun hw => List.contains_iff_mem.mp (List.all_eq_true.mp backward w hw)⟩

theorem fcChildSound {T : Sig} {raw : List Sig} {cuts : List (Sig × Nat)} {db : Array FCNode}
    {width i : Nat} {node : FCNode} {a b : Sig} {d : Nat} {ka kb : Bool}
    (cutsOk : ∀ v ∈ cuts, Slice true raw T v.1 v.2)
    (prior : ∀ j, j < i →
      Impossible true T (db[j]?.getD default).cap (db[j]?.getD default).ws.toFinset)
    (nd : node.ws.Nodup) (ha : a ∈ node.ws) (hb : b ∈ node.ws) (hne : a ≠ b)
    (fresh : bin d a b ∉ node.ws) (pr : proper (bin d a b))
    (sz : (childTwo node.ws a b d ka kb).length ≤ node.cap)
    (ok : fcChild T raw cuts db width i node a b d ka kb = true) :
    Impossible true T (node.cap-1) (childTwo node.ws a b d ka kb).toFinset := by
  let ch := childTwo node.ws a b d ka kb
  let t := fcTag width node.tags (fcSlot node.ws a b d ka kb)
  have cnd : ch.Nodup := childTwoNodup ka kb nd ha hb hne fresh
  have nohit : node.ws.contains (bin d a b) = false := by simpa using fresh
  have z : (bin d a b == zero) = false := by simpa using pr.1
  have o : (bin d a b == one) = false := by simpa using pr.2
  have hs : decide (node.cap < ch.length) = false := by simpa [ch] using (not_lt_of_ge sz)
  change (if node.ws.contains (bin d a b) || (bin d a b == zero) || (bin d a b == one) ||
          decide (node.cap < ch.length) then true else
      if t == 0 then indistDB T ch else if t ≤ cuts.length then
        fcCut raw (cuts.getD (t-1) (0,0)).1 (cuts.getD (t-1) (0,0)).2 (node.cap-1) ch ((d,a,b)::node.history)
      else decide (t-1-cuts.length < i) && ((db[t-1-cuts.length]?.getD default).cap == node.cap-1) &&
        fcEqual ch (db[t-1-cuts.length]?.getD default).ws) = true at ok
  simp only [nohit,z,o,hs,Bool.or_self,Bool.false_eq_true,if_false] at ok
  by_cases ht : t = 0
  · have hh : indistDB T ch = true := by simpa [ht] using ok
    exact indistDB_sound hh _
  · by_cases hv : t ≤ cuts.length
    · have idx : t-1 < cuts.length := by omega
      have mem : cuts.getD (t-1) (0,0) ∈ cuts := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx] using (List.getElem_mem idx)
      apply fcCutSound (cutsOk _ mem) cnd ((d,a,b)::node.history)
      simpa [ht,hv] using ok
    · have hrest : decide (t-1-cuts.length < i) && ((db[t-1-cuts.length]?.getD default).cap == node.cap-1) &&
          fcEqual ch (db[t-1-cuts.length]?.getD default).ws = true := by
        simpa [ht,hv] using ok
      obtain ⟨⟨lt,e⟩,same⟩ := (Bool.and_eq_true_iff.mp hrest).imp_left Bool.and_eq_true_iff.mp
      have p := prior _ (of_decide_eq_true lt)
      rw [beq_iff_eq.mp e, ← fcEqualSound same] at p
      exact p

theorem fcCheckOne {T : Sig} {raw : List Sig} {cuts : List (Sig × Nat)} {db : Array FCNode}
    {width i : Nat} (cutsOk : ∀ v ∈ cuts, Slice true raw T v.1 v.2)
    (ok : fcCheck T raw cuts db width i = true)
    (prior : ∀ j, j < i →
      Impossible true T (db[j]?.getD default).cap (db[j]?.getD default).ws.toFinset) :
    Impossible true T (db[i]?.getD default).cap (db[i]?.getD default).ws.toFinset := by
  let node := db[i]?.getD default
  obtain ⟨pre,steps⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨nd',out'⟩ := Bool.and_eq_true_iff.mp pre
  have nd : node.ws.Nodup := of_decide_eq_true nd'
  have out : T ∉ node.ws := by simpa using out'
  apply enumStepOrdered nd out
  intro a ha b hb d hd ka kb order fresh pr size
  have pick := List.all_eq_true.mp (List.all_eq_true.mp steps a ha) b hb
  simp only [order,if_true] at pick
  have dr : d ∈ List.range 4 := by
    apply List.mem_range.mpr
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have boolmem (x : Bool) : x ∈ [false,true] := by cases x <;> simp
  have chosen := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pick d dr) ka (boolmem _)) kb (boolmem _)
  have ne : a ≠ b := fun eq => (ne_of_lt order) (congrArg BitVec.toNat eq)
  exact fcChildSound cutsOk prior nd ha hb ne fresh pr size chosen

theorem fcCheckSound {T : Sig} {raw : List Sig} {cuts : List (Sig × Nat)} {db : Array FCNode}
    {width : Nat} (cutsOk : ∀ v ∈ cuts, Slice true raw T v.1 v.2)
    (good : ∀ i, i < db.size → fcCheck T raw cuts db width i = true) :
    ∀ i, i < db.size → Impossible true T (db[i]?.getD default).cap (db[i]?.getD default).ws.toFinset := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    exact fcCheckOne cutsOk (good i hi) fun j hj => ih j hj (hj.trans hi)

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free

def fcRead (width : Nat) (packet : Nat) : List Nat :=
  let chunk := (1 <<< width) - 1
  (List.range (packet.log2 / width)).map (fun n => (packet >>> (n*width)) &&& chunk)

def fcBuildTag (width : Nat) (groups : Array Nat) (ids : List Nat) : Nat :=
  ids.foldr (fun i rest => (rest <<< width) ||| (groups[i]?.getD 0)) 0

def fcDecode (words : Array Sig) (recipes : Array Choice) (pairs : Array Nat)
    (ww wh wp tagWidth startCap live hist pairIds : Nat) : FCNode :=
  let ws := (fcRead ww live).map (fun i => words[i]?.getD 0)
  let cs := (fcRead wh hist).map (fun i => recipes[i]?.getD default)
  ⟨startCap-cs.length, ws, cs, fcBuildTag (16*tagWidth) pairs (fcRead wp pairIds)⟩

def fcSpan (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem fcSpanAt {start count i : Nat} {check : Nat → Bool}
    (h : fcSpan start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && fcSpan (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem fcSpanMerge {start left right : Nat} {check : Nat → Bool}
    (a : fcSpan start left check = true)
    (b : fcSpan (start + left) right check = true) :
    fcSpan start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && fcSpan (start + 1) (left + right) check) = true
    change (check start && fcSpan (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Ws : Array Sig := #[(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xf8f8f8f8f8f8f8f8),(duplicateRows 0xff00ff00ff00ff00),(duplicateRows 0xffff0000ffff0000),(duplicateRows 0x8888888888888888),(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0x7070707070707070),(duplicateRows 0xff88ff88ff88ff88),(duplicateRows 0x7700770077007700),(duplicateRows 0xffff8888ffff8888),(duplicateRows 0x7777000077770000),(duplicateRows 0xeeee0000eeee0000),(duplicateRows 0xeeeeeeeeeeeeeeee),(duplicateRows 0xeeee0000eeee),(duplicateRows 0xff0aff0aff0aff0a),(duplicateRows 0xa0a0a0a0a0a0a0a),(duplicateRows 0xf500f500f500f500),(duplicateRows 0xffff0a0affff0a0a),(duplicateRows 0xf5f50000f5f50000),(duplicateRows 0xdcdcdcdcdcdcdcdc),(duplicateRows 0x5050505050505050),(duplicateRows 0x8c8c8c8c8c8c8c8c),(duplicateRows 0xffff5050ffff5050),(duplicateRows 0xafaf0000afaf0000),(duplicateRows 0xffffaa00ffffaa00),(duplicateRows 0xaa00aa00aa00aa00),(duplicateRows 0x55ff000055ff0000),(duplicateRows 0xcc88cc88cc88cc88),(duplicateRows 0xffaaffaaffaaffaa),(duplicateRows 0x3322332233223322),(duplicateRows 0xf0a0f0a0f0a0f0a0),(duplicateRows 0xf0a0f0a0f0a0f0a),(duplicateRows 0xffaa0000ffaa0000),(duplicateRows 0xffaa0000ffaa),(duplicateRows 0xffaaff00ffaaff00),(duplicateRows 0xaaaa0000aaaa0000),(duplicateRows 0x5500ff005500ff00),(duplicateRows 0xcccc8888cccc8888),(duplicateRows 0xffffaaaaffffaaaa),(duplicateRows 0x3333222233332222),(duplicateRows 0xffffc0c0ffffc0c0),(duplicateRows 0xc0c0c0c0c0c0c0c0),(duplicateRows 0x3f3f00003f3f0000),(duplicateRows 0xa8a8a8a8a8a8a8a8),(duplicateRows 0xfcfcfcfcfcfcfcfc),(duplicateRows 0x5454545454545454),(duplicateRows 0xfc00fc00fc00fc00),(duplicateRows 0xfc00fc00fc00fc),(duplicateRows 0xfcfc0000fcfc0000),(duplicateRows 0xfcfc0000fcfc),(duplicateRows 0xf0fcf0fcf0fcf0fc),(duplicateRows 0xcc00cc00cc00cc),(duplicateRows 0xf030f030f030f030),(duplicateRows 0xffff00ccffff00cc),(duplicateRows 0xff330000ff330000),(duplicateRows 0xbbaabbaabbaabbaa),(duplicateRows 0x3300330033003300),(duplicateRows 0x88aa88aa88aa88aa),(duplicateRows 0xffff3300ffff3300),(duplicateRows 0xccff0000ccff0000),(duplicateRows 0xfcfcf0f0fcfcf0f0),(duplicateRows 0xcccc0000cccc0000),(duplicateRows 0x3030f0f03030f0f0),(duplicateRows 0xaaaa8888aaaa8888),(duplicateRows 0xffffccccffffcccc),(duplicateRows 0x5555444455554444),(duplicateRows 0xfaaafaaafaaafaaa),(duplicateRows 0xf000f000f000f000),(duplicateRows 0xaaa0aaa0aaa0aaa),(duplicateRows 0xfcccfcccfcccfccc),(duplicateRows 0xccc0ccc0ccc0ccc),(duplicateRows 0xfffff000fffff000),(duplicateRows 0xfff00000fff0000),(duplicateRows 0xfff00000fff00000),(duplicateRows 0xfff0fff0fff0fff0),(duplicateRows 0xfff00000fff0),(duplicateRows 0xfcfcccccfcfccccc),(duplicateRows 0xf0f00000f0f00000),(duplicateRows 0xc0ccccc0c0ccccc),(duplicateRows 0xff00f000ff00f000),(duplicateRows 0xfffff0f0fffff0f0),(duplicateRows 0xff00f000ff00f0),(duplicateRows 0xffaaaaaaffaaaaaa),(duplicateRows 0xff000000ff000000),(duplicateRows 0xaaaaaa00aaaaaa),(duplicateRows 0xf0f0f000f0f0f000),(duplicateRows 0xffffff00ffffff00),(duplicateRows 0xf0f0f000f0f0f00),(duplicateRows 0x2222222222222222),(duplicateRows 0x4444444444444444),(duplicateRows 0xa0a0a0a0a0a0a0a0),(duplicateRows 0xfafafafafafafafa),(duplicateRows 0xaa00aa00aa00aa),(duplicateRows 0x5500550055005500),(duplicateRows 0xaaaa0000aaaa),(duplicateRows 0x5555000055550000),(duplicateRows 0xc0c0c0c0c0c0c0c),(duplicateRows 0x3030303030303030),(duplicateRows 0xcc00cc00cc00cc00),(duplicateRows 0xffccffccffccffcc),(duplicateRows 0xcccc0000cccc),(duplicateRows 0x3333000033330000),(duplicateRows 0xf000f000f000f0),(duplicateRows 0xf000f000f000f00),(duplicateRows 0xf0f00000f0f0),(duplicateRows 0xf0f00000f0f0000),(duplicateRows 0xff000000ff00),(duplicateRows 0xff000000ff0000)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Cs : Array Choice := #[(1,(duplicateRows 0x8888888888888888),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(0,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xcccccccccccccccc)),(3,(duplicateRows 0x8888888888888888),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(1,(duplicateRows 0x8888888888888888),(duplicateRows 0xff00ff00ff00ff00)),(3,(duplicateRows 0x8888888888888888),(duplicateRows 0xff00ff00ff00ff00)),(1,(duplicateRows 0x8888888888888888),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0x8888888888888888),(duplicateRows 0xffff0000ffff0000)),(0,(duplicateRows 0xeeeeeeeeeeeeeeee),(duplicateRows 0xffff0000ffff0000)),(1,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xcccccccccccccccc)),(2,(duplicateRows 0xeeeeeeeeeeeeeeee),(duplicateRows 0xffff0000ffff0000)),(1,(duplicateRows 0xa0a0a0a0a0a0a0a),(duplicateRows 0xff00ff00ff00ff00)),(2,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(3,(duplicateRows 0xa0a0a0a0a0a0a0a),(duplicateRows 0xff00ff00ff00ff00)),(1,(duplicateRows 0xa0a0a0a0a0a0a0a),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xa0a0a0a0a0a0a0a),(duplicateRows 0xffff0000ffff0000)),(1,(duplicateRows 0x5050505050505050),(duplicateRows 0xcccccccccccccccc)),(3,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(3,(duplicateRows 0x5050505050505050),(duplicateRows 0xcccccccccccccccc)),(1,(duplicateRows 0x5050505050505050),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0x5050505050505050),(duplicateRows 0xffff0000ffff0000)),(1,(duplicateRows 0xaa00aa00aa00aa00),(duplicateRows 0xffff0000ffff0000)),(0,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xff00ff00ff00ff00)),(3,(duplicateRows 0xaa00aa00aa00aa00),(duplicateRows 0xffff0000ffff0000)),(0,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xffaaffaaffaaffaa)),(1,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xff00ff00ff00ff00)),(3,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xffaaffaaffaaffaa)),(0,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xffaaffaaffaaffaa)),(3,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xffaaffaaffaaffaa)),(0,(duplicateRows 0xffaaffaaffaaffaa),(duplicateRows 0xffff0000ffff0000)),(2,(duplicateRows 0xffaaffaaffaaffaa),(duplicateRows 0xffff0000ffff0000)),(1,(duplicateRows 0xaaaa0000aaaa0000),(duplicateRows 0xff00ff00ff00ff00)),(0,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xaaaa0000aaaa0000),(duplicateRows 0xff00ff00ff00ff00)),(0,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xffffaaaaffffaaaa)),(1,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xffffaaaaffffaaaa)),(1,(duplicateRows 0xc0c0c0c0c0c0c0c0),(duplicateRows 0xffff0000ffff0000)),(0,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(3,(duplicateRows 0xc0c0c0c0c0c0c0c0),(duplicateRows 0xffff0000ffff0000)),(0,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xfcfcfcfcfcfcfcfc)),(1,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(3,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xfcfcfcfcfcfcfcfc)),(0,(duplicateRows 0xfcfcfcfcfcfcfcfc),(duplicateRows 0xff00ff00ff00ff00)),(2,(duplicateRows 0xfcfcfcfcfcfcfcfc),(duplicateRows 0xff00ff00ff00ff00)),(0,(duplicateRows 0xfcfcfcfcfcfcfcfc),(duplicateRows 0xffff0000ffff0000)),(2,(duplicateRows 0xfcfcfcfcfcfcfcfc),(duplicateRows 0xffff0000ffff0000)),(1,(duplicateRows 0xcc00cc00cc00cc),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(2,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xff00ff00ff00ff00)),(3,(duplicateRows 0xcc00cc00cc00cc),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(1,(duplicateRows 0xcc00cc00cc00cc),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xcc00cc00cc00cc),(duplicateRows 0xffff0000ffff0000)),(1,(duplicateRows 0x3300330033003300),(duplicateRows 0xaaaaaaaaaaaaaaaa)),(3,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xff00ff00ff00ff00)),(3,(duplicateRows 0x3300330033003300),(duplicateRows 0xaaaaaaaaaaaaaaaa)),(1,(duplicateRows 0x3300330033003300),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0x3300330033003300),(duplicateRows 0xffff0000ffff0000)),(1,(duplicateRows 0xcccc0000cccc0000),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(0,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xcccc0000cccc0000),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(0,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffffccccffffcccc)),(1,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffffccccffffcccc)),(1,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xf000f000f000f000)),(0,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xff00ff00ff00ff00)),(2,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xf000f000f000f000)),(1,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xf000f000f000f000)),(2,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xf000f000f000f000)),(1,(duplicateRows 0xf000f000f000f000),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xf000f000f000f000),(duplicateRows 0xffff0000ffff0000)),(0,(duplicateRows 0xfff0fff0fff0fff0),(duplicateRows 0xffff0000ffff0000)),(1,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xff00ff00ff00ff00)),(2,(duplicateRows 0xfff0fff0fff0fff0),(duplicateRows 0xffff0000ffff0000)),(1,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xf0f00000f0f00000)),(0,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xffff0000ffff0000)),(2,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xf0f00000f0f00000)),(0,(duplicateRows 0xff00ff00ff00ff00),(duplicateRows 0xfffff0f0fffff0f0)),(1,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xff00ff00ff00ff00),(duplicateRows 0xfffff0f0fffff0f0)),(1,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xff000000ff000000)),(0,(duplicateRows 0xff00ff00ff00ff00),(duplicateRows 0xffff0000ffff0000)),(2,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xff000000ff000000)),(0,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xffffff00ffffff00)),(1,(duplicateRows 0xff00ff00ff00ff00),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xffffff00ffffff00)),(2,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xcccccccccccccccc)),(3,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xcccccccccccccccc)),(0,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(1,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(2,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xff00ff00ff00ff00)),(3,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xff00ff00ff00ff00)),(2,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffff0000ffff0000)),(2,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(3,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(0,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xff00ff00ff00ff00)),(1,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xff00ff00ff00ff00)),(2,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xffff0000ffff0000)),(2,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xff00ff00ff00ff00)),(3,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xff00ff00ff00ff00)),(2,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xffff0000ffff0000)),(2,(duplicateRows 0xff00ff00ff00ff00),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xff00ff00ff00ff00),(duplicateRows 0xffff0000ffff0000))]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Pairs : Array Nat := #[0,(joinLimbs 0x200000 0x10000000),(joinLimbs 0x400000 0x30000000),(joinLimbs 0x600000 0x50000000),0x800000000000007,(joinLimbs 0xa00000 0x90000000),(joinLimbs 0xc00000 0xb0000000),(joinLimbs 0xe00000 0xd0000000),(joinLimbs 0x1000000 0xf0000000),(joinLimbs 0x1200000 0x110000000),(joinLimbs 0x1400000 0x13),(joinLimbs 0x1600000 0x15),0x1800000000000017,(joinLimbs 0x1a00000 0x190000000),(joinLimbs 0x1c00000 0x1b),(joinLimbs 0x1e00000 0x1d0000000),(joinLimbs 0x2000000 0x1f),0x2200000000000021,0x2400000000000023,(joinLimbs 0x2600000 0x250000000),(joinLimbs 0x2800000 0x270000000),(joinLimbs 0x2a00000 0x290000000),(joinLimbs 0x2c00000 0x2b0000000),(joinLimbs 0x2e00000 0x2d0000000),(joinLimbs 0x3000000 0x2f),0x3200000310000000,0x3400000330000000,(joinLimbs 0x3600000 0x350000000),0x3800000000000037,0x3a00000390000000,(joinLimbs 0x3c00000 0x3b),0x3e000003d0000000,(joinLimbs 0x4000000 0x3f),(joinLimbs 0x880000086000 0x84000008200000),(joinLimbs 0x90000008e000 0x8c000008a00000),(joinLimbs 0xa800000a6000 0xa400000a200000),(joinLimbs 0x980000096000 0x94000009200000),(joinLimbs 0xb000000ae000 0xac00000aa00000),(joinLimbs 0xc000000be000 0xbc00000ba00000),(joinLimbs 0xa0000009e000 0x9c000009a00000),(joinLimbs 0xb800000b6000 0xb400000b200000),(joinLimbs 0xc800000c6000 0xc400000c200000),(joinLimbs 0xd000000ce000 0xcc00000ca00000)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0N := fcDecode s0Ws s0Cs s0Pairs 7 7 6 7 6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Nodes : Array FCNode := #[s0N 0x840608080 0x4080 1,s0N 0x840604007 0x4082 1,s0N 0x841018080 0x4083 1,s0N 0x840c04009 0x4084 1,s0N 0x8a0618080 0x4085 1,s0N 0x830c0400b 0x4086 1,s0N 0x830c30080 0x4407 1,s0N 0x830c0400e 0x4409 1,s0N 0x841e18080 0x458a 1,s0N 0x842218080 0x458c 1,s0N 0x920618080 0x458d 1,s0N 0x832618080 0x458e 1,s0N 0x840618a00 0x480f 1,s0N 0x840618016 0x4811 1,s0N 0x970618080 0x4812 1,s0N 0x830c04c00 0x4813 1,s0N 0x990618080 0x4a94 1,s0N 0x830c0401b 0x4a96 1,s0N 0x840618e00 0x4c17 1,s0N 0x84061801e 0x4c19 1,s0N 0x84067c080 0x4c1a 1,s0N 0x840604020 0x4c1b 1,s0N 0xa10618080 0x4c1c 1,s0N 0x830c04022 0x4c1d 1,s0N 0x844618080 0x4f9e 1,s0N 0x840c04025 0x4fa0 1,s0N 0x840619300 0x5121 1,s0N 0x840618028 0x5123 1,s0N 0xa90618080 0x52a4 1,s0N 0x830c0402b 0x52a6 1,s0N 0x8406180ac 0x5427 1,s0N 0x8406180ae 0x5429 1,s0N 0x845e18080 0x542a 1,s0N 0x840c04030 0x542b 1,s0N 0x836218080 0x542c 1,s0N 0x830c04032 0x542d 1,s0N 0x8406cc080 0x57ae 1,s0N 0x8406d4080 0x57b0 1,s0N 0xb60618080 0x57b1 1,s0N 0xb70618080 0x57b2 1,s0N 0x8406180b8 0x5a33 1,s0N 0x8406180ba 0x5a35 1,s0N 0xbb0618080 0x5a36 1,s0N 0x830cf0080 0x5a37 1,s0N 0x8406f4080 0x5cb8 1,s0N 0x84060403f 0x5cba 1,s0N 0x8406180c0 0x5e3b 1,s0N 0x8406180c2 0x5e3d 1,s0N 0x84070c301 0x5fbe 1,s0N 0x8406180c5 0x5fc0 1,s0N 0x840718300 0x5fc1 1,s0N 0x840618047 0x5fc2 1,s0N 0xc80618080 0x5fc3 1,s0N 0x830c04049 0x5fc4 1,s0N 0xca0618080 0x6345 1,s0N 0x830c0404c 0x6347 1,s0N 0x840734300 0x64c8 1,s0N 0x84061804f 0x64ca 1,s0N 0x84a018080 0x664b 1,s0N 0x840c04052 0x664d 1,s0N 0x84a60c301 0x67ce 1,s0N 0x8406180d5 0x67d0 1,s0N 0x840758080 0x6951 1,s0N 0x840604058 0x6953 1,s0N 0x42030c04005 0x81 0x43000002000040000,s0N 0x42030c34080 0x88 0x44000000000000000000,s0N 0x42030c04059 0xd4 1,s0N 0x42030c0405a 0xd5 1,s0N 0x42030c0405b 0xd6 1,s0N 0x4203b818080 0xd7 1,s0N 0x42030c04010 0x8b 0x46000005000000000,s0N 0x42030c04015 0x90 0x480000000000001c0,s0N 0x42030c0401a 0x95 0x49000000000000000,s0N 0x421d0618080 0x98 (joinLimbs 0x4c00000 0xb280000000000),s0N 0x42030c0405d 0xd8 1,s0N 0x42030c0405e 0xd9 1,s0N 0x42030c04024 0x9f 0x4d000000000,s0N 0x53840618080 0xa2 0x1380000000000000000,s0N 0x42030c0405f 0xda 1,s0N 0x42030c04060 0xdb 1,s0N 0x42030c05500 0xa5 0x13c0000000000000000,s0N 0x42035a18080 0xa8 (joinLimbs 0x148000 0x440000000400000),s0N 0x42030c04061 0xdc 1,s0N 0x42030c04062 0xdd 1,s0N 0x42030c07180 0xde 1,s0N 0x42640618080 0xdf 1,s0N 0x42030c04034 0xaf 0x540000000004c0000,s0N 0x42030c04039 0xb4 0x56000000000000015,s0N 0x42030c05f00 0xb9 0x57000000,s0N 0x60840618080 0xbc 0x58000000000000000,s0N 0x42030c04065 0xe0 1,s0N 0x42030c04066 0xe1 1,s0N 0x42030d10080 0xbf 0x5b00000000000001a640,s0N 0x424b0618080 0xc6 (joinLimbs 0x5c00000 0),s0N 0x42030c04067 0xe2 1,s0N 0x42030c04068 0xe3 1,s0N 0x42030d38080 0xc9 0x5d000,s0N 0x68840618080 0xcc (joinLimbs 0x178000 0),s0N 0x42030c04069 0xe4 1,s0N 0x42030c0406a 0xe5 1,s0N 0x4203a818080 0xcf 0x17c0000,s0N 0x6b840618080 0xd2 0x60000000000000000000,s0N 0x42030c0406b 0xe6 1,s0N 0x42030c0406c 0xe7 1,s0N 0x840618080 1 0x1aa9a279a59238a1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0FCheck := fcCheck s0Goal s0Raw s0Cuts s0Nodes 7

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Ok0 : fcSpan 0 8 s0FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Ok8 : fcSpan 8 8 s0FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Ok16 : fcSpan 16 8 s0FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Ok24 : fcSpan 24 8 s0FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Ok32 : fcSpan 32 8 s0FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Ok40 : fcSpan 40 8 s0FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Ok48 : fcSpan 48 8 s0FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Ok56 : fcSpan 56 8 s0FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Ok64 : fcSpan 64 8 s0FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Ok72 : fcSpan 72 8 s0FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Ok80 : fcSpan 80 8 s0FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Ok88 : fcSpan 88 8 s0FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Ok96 : fcSpan 96 8 s0FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s0Ok104 : fcSpan 104 1 s0FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s0All : fcSpan 0 105 s0FCheck = true := (fcSpanMerge (fcSpanMerge (fcSpanMerge s0Ok0 (fcSpanMerge s0Ok8 s0Ok16)) (fcSpanMerge (fcSpanMerge s0Ok24 s0Ok32) (fcSpanMerge s0Ok40 s0Ok48))) (fcSpanMerge (fcSpanMerge s0Ok56 (fcSpanMerge s0Ok64 s0Ok72)) (fcSpanMerge (fcSpanMerge s0Ok80 s0Ok88) (fcSpanMerge s0Ok96 s0Ok104))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s0NoFromCheck (slices : ∀ c ∈ s0Cuts, Slice true s0Raw s0Goal c.1 c.2) :
    Impossible true s0Goal (s0Lower-1) s0Raw.toFinset := by
  have good : ∀ i, i < s0Nodes.size → s0FCheck i = true := by
    intro i hi
    exact fcSpanAt s0All (Nat.zero_le _) (by simpa only [show s0Nodes.size = 105 by decide +kernel, Nat.zero_add] using hi)
  have z := fcCheckSound slices good 104 (by decide +kernel)
  have wt : (s0Nodes[104]?.getD default).ws.toFinset = s0Raw.toFinset := by decide +kernel
  have ct : (s0Nodes[104]?.getD default).cap = s0Lower-1 := by decide +kernel
  rwa [wt,ct] at z

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s1Ws : Array Sig := #[(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xf000f000f000f000),(duplicateRows 0xffff0000ffff0000),(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xff00ff00ff00ff00)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s1Cs : Array Choice := #[(0,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xff00ff00ff00ff00))]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s1Pairs : Array Nat := #[0,1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s1N := fcDecode s1Ws s1Cs s1Pairs 3 1 1 1 4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s1Nodes : Array FCNode := #[s1N 0x1688 2 1,s1N 0xbb08 1 0x60]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s1FCheck := fcCheck s1Goal s1Raw s1Cuts s1Nodes 1

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s1Ok0 : fcSpan 0 2 s1FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s1All : fcSpan 0 2 s1FCheck = true := s1Ok0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s1NoFromCheck (slices : ∀ c ∈ s1Cuts, Slice true s1Raw s1Goal c.1 c.2) :
    Impossible true s1Goal (s1Lower-1) s1Raw.toFinset := by
  have good : ∀ i, i < s1Nodes.size → s1FCheck i = true := by
    intro i hi
    exact fcSpanAt s1All (Nat.zero_le _) (by simpa only [show s1Nodes.size = 2 by decide +kernel, Nat.zero_add] using hi)
  have z := fcCheckSound slices good 1 (by decide +kernel)
  have wt : (s1Nodes[1]?.getD default).ws.toFinset = s1Raw.toFinset := by decide +kernel
  have ct : (s1Nodes[1]?.getD default).cap = s1Lower-1 := by decide +kernel
  rwa [wt,ct] at z

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s2Ws : Array Sig := #[(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xf0f0f0f0f0f0f0f0)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s2Cs : Array Choice := #[]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s2Pairs : Array Nat := #[]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s2N := fcDecode s2Ws s2Cs s2Pairs 2 1 1 1 3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s2Nodes : Array FCNode := #[s2N 0x64 1 1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s2FCheck := fcCheck s2Goal s2Raw s2Cuts s2Nodes 1

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s2Ok0 : fcSpan 0 1 s2FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s2All : fcSpan 0 1 s2FCheck = true := s2Ok0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s2NoFromCheck (slices : ∀ c ∈ s2Cuts, Slice true s2Raw s2Goal c.1 c.2) :
    Impossible true s2Goal (s2Lower-1) s2Raw.toFinset := by
  have good : ∀ i, i < s2Nodes.size → s2FCheck i = true := by
    intro i hi
    exact fcSpanAt s2All (Nat.zero_le _) (by simpa only [show s2Nodes.size = 1 by decide +kernel, Nat.zero_add] using hi)
  have z := fcCheckSound slices good 0 (by decide +kernel)
  have wt : (s2Nodes[0]?.getD default).ws.toFinset = s2Raw.toFinset := by decide +kernel
  have ct : (s2Nodes[0]?.getD default).cap = s2Lower-1 := by decide +kernel
  rwa [wt,ct] at z

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s3Ws : Array Sig := #[(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xff00ff00ff00ff00)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s3Cs : Array Choice := #[]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s3Pairs : Array Nat := #[0,0x202,0x2020]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s3N := fcDecode s3Ws s3Cs s3Pairs 2 1 2 1 4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s3Nodes : Array FCNode := #[s3N 0x1e4 1 0x1580]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s3FCheck := fcCheck s3Goal s3Raw s3Cuts s3Nodes 1

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s3Ok0 : fcSpan 0 1 s3FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s3All : fcSpan 0 1 s3FCheck = true := s3Ok0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s3NoFromCheck (slices : ∀ c ∈ s3Cuts, Slice true s3Raw s3Goal c.1 c.2) :
    Impossible true s3Goal (s3Lower-1) s3Raw.toFinset := by
  have good : ∀ i, i < s3Nodes.size → s3FCheck i = true := by
    intro i hi
    exact fcSpanAt s3All (Nat.zero_le _) (by simpa only [show s3Nodes.size = 1 by decide +kernel, Nat.zero_add] using hi)
  have z := fcCheckSound slices good 0 (by decide +kernel)
  have wt : (s3Nodes[0]?.getD default).ws.toFinset = s3Raw.toFinset := by decide +kernel
  have ct : (s3Nodes[0]?.getD default).cap = s3Lower-1 := by decide +kernel
  rwa [wt,ct] at z

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s4Ws : Array Sig := #[(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xff00ff00ff00ff00)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s4Cs : Array Choice := #[]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s4Pairs : Array Nat := #[0x202,0]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s4N := fcDecode s4Ws s4Cs s4Pairs 2 1 1 1 4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s4Nodes : Array FCNode := #[s4N 0x1e4 1 0x14]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s4FCheck := fcCheck s4Goal s4Raw s4Cuts s4Nodes 1

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s4Ok0 : fcSpan 0 1 s4FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s4All : fcSpan 0 1 s4FCheck = true := s4Ok0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s4NoFromCheck (slices : ∀ c ∈ s4Cuts, Slice true s4Raw s4Goal c.1 c.2) :
    Impossible true s4Goal (s4Lower-1) s4Raw.toFinset := by
  have good : ∀ i, i < s4Nodes.size → s4FCheck i = true := by
    intro i hi
    exact fcSpanAt s4All (Nat.zero_le _) (by simpa only [show s4Nodes.size = 1 by decide +kernel, Nat.zero_add] using hi)
  have z := fcCheckSound slices good 0 (by decide +kernel)
  have wt : (s4Nodes[0]?.getD default).ws.toFinset = s4Raw.toFinset := by decide +kernel
  have ct : (s4Nodes[0]?.getD default).cap = s4Lower-1 := by decide +kernel
  rwa [wt,ct] at z

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s5Ws : Array Sig := #[(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xff00ff00ff00ff00)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s5Cs : Array Choice := #[]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s5Pairs : Array Nat := #[0,0x2020,0x202]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s5N := fcDecode s5Ws s5Cs s5Pairs 2 1 2 1 4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s5Nodes : Array FCNode := #[s5N 0x1e4 1 0x1580]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s5FCheck := fcCheck s5Goal s5Raw s5Cuts s5Nodes 1

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s5Ok0 : fcSpan 0 1 s5FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s5All : fcSpan 0 1 s5FCheck = true := s5Ok0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s5NoFromCheck (slices : ∀ c ∈ s5Cuts, Slice true s5Raw s5Goal c.1 c.2) :
    Impossible true s5Goal (s5Lower-1) s5Raw.toFinset := by
  have good : ∀ i, i < s5Nodes.size → s5FCheck i = true := by
    intro i hi
    exact fcSpanAt s5All (Nat.zero_le _) (by simpa only [show s5Nodes.size = 1 by decide +kernel, Nat.zero_add] using hi)
  have z := fcCheckSound slices good 0 (by decide +kernel)
  have wt : (s5Nodes[0]?.getD default).ws.toFinset = s5Raw.toFinset := by decide +kernel
  have ct : (s5Nodes[0]?.getD default).cap = s5Lower-1 := by decide +kernel
  rwa [wt,ct] at z

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s6Ws : Array Sig := #[(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xff00ff00ff00ff00),(duplicateRows 0xffff0000ffff0000)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s6Cs : Array Choice := #[]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s6Pairs : Array Nat := #[]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s6N := fcDecode s6Ws s6Cs s6Pairs 3 1 1 1 4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s6Nodes : Array FCNode := #[s6N 0xc688 1 1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s6FCheck := fcCheck s6Goal s6Raw s6Cuts s6Nodes 1

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s6Ok0 : fcSpan 0 1 s6FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s6All : fcSpan 0 1 s6FCheck = true := s6Ok0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s6NoFromCheck (slices : ∀ c ∈ s6Cuts, Slice true s6Raw s6Goal c.1 c.2) :
    Impossible true s6Goal (s6Lower-1) s6Raw.toFinset := by
  have good : ∀ i, i < s6Nodes.size → s6FCheck i = true := by
    intro i hi
    exact fcSpanAt s6All (Nat.zero_le _) (by simpa only [show s6Nodes.size = 1 by decide +kernel, Nat.zero_add] using hi)
  have z := fcCheckSound slices good 0 (by decide +kernel)
  have wt : (s6Nodes[0]?.getD default).ws.toFinset = s6Raw.toFinset := by decide +kernel
  have ct : (s6Nodes[0]?.getD default).cap = s6Lower-1 := by decide +kernel
  rwa [wt,ct] at z

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Ws : Array Sig := #[(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xcccc8888cccc8888),(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xfff0ff00fff0ff00),(duplicateRows 0xffffffff00000000),(duplicateRows 0xf0f00000f0f00000),(duplicateRows 0xff00ff00ff00ff00),(duplicateRows 0xffff0000ffff0000),(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xffffaaaaffffaaaa),(duplicateRows 0x4c4ccccc4c4ccccc),(duplicateRows 0xa0a00000a0a00000),(duplicateRows 0xa0a0a0a0a0a0a0a0),(duplicateRows 0xffa0ff00ffa0ff00),(duplicateRows 0xafafafaf00000000),(duplicateRows 0xff50ff50ff50ff50),(duplicateRows 0x5050505050505050),(duplicateRows 0xff50ff00ff50ff00),(duplicateRows 0x5050000050500000),(duplicateRows 0xaa00aa00aa00aa),(duplicateRows 0xffaaffaa00000000),(duplicateRows 0xffaaffaaffaaffaa),(duplicateRows 0xcc44cccccc44cccc),(duplicateRows 0xaa000000aa0000),(duplicateRows 0xff00ffff00000000),(duplicateRows 0xff000000ff0000),(duplicateRows 0x4444cccc00000000),(duplicateRows 0x4444cccc4444cccc),(duplicateRows 0xaaaa0000aaaa0000),(duplicateRows 0x4444cccc),(duplicateRows 0xffffffffaaaa0000),(duplicateRows 0x5555ffff00000000),(duplicateRows 0x5555aaaa5555aaaa),(duplicateRows 0xcccc888800000000),(duplicateRows 0xcccc8888),(duplicateRows 0xffffaaaa00000000),(duplicateRows 0xaaaa0000aaaa),(duplicateRows 0xfff0ff50fff0ff50),(duplicateRows 0xf0f05050f0f05050),(duplicateRows 0x5555000055550000),(duplicateRows 0xf0fffff00000000),(duplicateRows 0x4444c4c44444c4c4),(duplicateRows 0xaaaa0a0aaaaa0a0a),(duplicateRows 0xf0f00000f0f0),(duplicateRows 0x444444cc444444cc),(duplicateRows 0xaaaaaa00aaaaaa00),(duplicateRows 0xffffff00ffffff00),(duplicateRows 0xff00aa00aa00aa),(duplicateRows 0xffffaaaaaaaaaaaa),(duplicateRows 0xffff000000000000),(duplicateRows 0x4444cccc44444444),(duplicateRows 0xaaaa0000aaaaaaaa),(duplicateRows 0xffff00000000),(duplicateRows 0x5f5f00005f5f0000),(duplicateRows 0xafaf0000afaf0000),(duplicateRows 0xffaa0000ffaa0000),(duplicateRows 0x55000000550000),(duplicateRows 0xff550000ff550000),(duplicateRows 0x5050f0f05050f0f0),(duplicateRows 0xffaaff00ffaaff00),(duplicateRows 0xf0f0a0a0f0f0a0a0),(duplicateRows 0xff00aa00ff00aa),(duplicateRows 0xff00ffaaff00ffaa),(duplicateRows 0xa0a0f0f0a0a0f0f0),(duplicateRows 0xff55ff00ff55ff00),(duplicateRows 0x55550000ffff0000),(duplicateRows 0xaaaaaaaa00000000),(duplicateRows 0xaaaa0000ffff0000),(duplicateRows 0x5555555500000000),(duplicateRows 0xfafaaaaafafaaaaa),(duplicateRows 0xa0aaaaa0a0aaaaa),(duplicateRows 0xaaaafafaaaaafafa),(duplicateRows 0x5555550055555500),(duplicateRows 0xaaffaaaaaaffaaaa),(duplicateRows 0xaa00aaaaaa00aaaa),(duplicateRows 0xaaaaaaaaaaaa),(duplicateRows 0xaaaaffffaaaaaaaa)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Cs : Array Choice := #[(1,(duplicateRows 0xf0f00000f0f00000),(duplicateRows 0xff00ff00ff00ff00)),(0,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xffff0000ffff0000)),(0,(duplicateRows 0xcccccccccccccccc),(duplicateRows 0xffffaaaaffffaaaa)),(1,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xa0a00000a0a00000),(duplicateRows 0xcccccccccccccccc)),(0,(duplicateRows 0xa0a0a0a0a0a0a0a0),(duplicateRows 0xffff0000ffff0000)),(0,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(1,(duplicateRows 0xa0a00000a0a00000),(duplicateRows 0xff00ff00ff00ff00)),(3,(duplicateRows 0x5050505050505050),(duplicateRows 0xffffffff00000000)),(1,(duplicateRows 0x5050505050505050),(duplicateRows 0xff00ff00ff00ff00)),(3,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(1,(duplicateRows 0x5050000050500000),(duplicateRows 0xff00ff00ff00ff00)),(0,(duplicateRows 0x5050505050505050),(duplicateRows 0xffff0000ffff0000)),(0,(duplicateRows 0xffaaffaaffaaffaa),(duplicateRows 0xffffffff00000000)),(2,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xff00ff00ff00ff00)),(1,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xff00ff00ff00ff00)),(3,(duplicateRows 0xaa000000aa0000),(duplicateRows 0xcccccccccccccccc)),(0,(duplicateRows 0xaa00aa00aa00aa),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xff000000ff0000),(duplicateRows 0xffffffff00000000)),(3,(duplicateRows 0xff00ff00ff00ff00),(duplicateRows 0xffff0000ffff0000)),(0,(duplicateRows 0x4444cccc4444cccc),(duplicateRows 0xffffffff00000000)),(3,(duplicateRows 0xaaaa0000aaaa0000),(duplicateRows 0xcccccccccccccccc)),(0,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffff0000ffff0000)),(2,(duplicateRows 0x4444cccc4444cccc),(duplicateRows 0xffffffff00000000)),(1,(duplicateRows 0xaaaa0000aaaa0000),(duplicateRows 0xffffffff00000000)),(3,(duplicateRows 0xaaaa0000aaaa0000),(duplicateRows 0xffffffff00000000)),(3,(duplicateRows 0xaaaa0000aaaa0000),(duplicateRows 0xffffaaaaffffaaaa)),(0,(duplicateRows 0xcccc8888cccc8888),(duplicateRows 0xffffffff00000000)),(2,(duplicateRows 0xcccc8888cccc8888),(duplicateRows 0xffffffff00000000)),(0,(duplicateRows 0xffffaaaaffffaaaa),(duplicateRows 0xffffffff00000000)),(3,(duplicateRows 0xaaaa0000aaaa),(duplicateRows 0xaaaaaaaaaaaaaaaa)),(2,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffff0000ffff0000)),(1,(duplicateRows 0xf0f05050f0f05050),(duplicateRows 0xff00ff00ff00ff00)),(3,(duplicateRows 0xaaaa0000aaaa),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(3,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xf0f00000f0f00000),(duplicateRows 0xffffffff00000000)),(3,(duplicateRows 0xaaaa0a0aaaaa0a0a),(duplicateRows 0xcccccccccccccccc)),(3,(duplicateRows 0xf0f00000f0f0),(duplicateRows 0xaaaaaaaaaaaaaaaa)),(2,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xaaaaaa00aaaaaa00),(duplicateRows 0xcccccccccccccccc)),(0,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffffff00ffffff00)),(1,(duplicateRows 0xff00ff00ff00ff00),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xff00ff00ff00ff00),(duplicateRows 0xffffaaaaaaaaaaaa)),(1,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffff000000000000)),(0,(duplicateRows 0xffff0000ffff0000),(duplicateRows 0xffffffff00000000)),(3,(duplicateRows 0xaaaa0000aaaaaaaa),(duplicateRows 0xcccccccccccccccc)),(3,(duplicateRows 0xffff00000000),(duplicateRows 0xaaaaaaaaaaaaaaaa)),(3,(duplicateRows 0xffff0000ffff0000),(duplicateRows 0xffffffff00000000)),(3,(duplicateRows 0xa0a0a0a0a0a0a0a0),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(3,(duplicateRows 0xa0a0a0a0a0a0a0a0),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0x5050505050505050),(duplicateRows 0xffff0000ffff0000)),(0,(duplicateRows 0xffaaffaaffaaffaa),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xffaaffaaffaaffaa),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xaa00aa00aa00aa),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xaaaa0000aaaa0000),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(1,(duplicateRows 0xaaaa0000aaaa0000),(duplicateRows 0xff00ff00ff00ff00)),(3,(duplicateRows 0xaaaa0000aaaa0000),(duplicateRows 0xffff0000ffff0000)),(0,(duplicateRows 0xf0f0f0f0f0f0f0f0),(duplicateRows 0xffffaaaaffffaaaa)),(3,(duplicateRows 0xff00ff00ff00ff00),(duplicateRows 0xffffaaaaffffaaaa)),(1,(duplicateRows 0xaaaa0000aaaa),(duplicateRows 0xff00ff00ff00ff00)),(3,(duplicateRows 0x5555000055550000),(duplicateRows 0xf0f0f0f0f0f0f0f0)),(1,(duplicateRows 0x5555000055550000),(duplicateRows 0xff00ff00ff00ff00)),(3,(duplicateRows 0xaaaaaaaa00000000),(duplicateRows 0xffff0000ffff0000)),(0,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffffffff00000000)),(3,(duplicateRows 0x5555555500000000),(duplicateRows 0xffff0000ffff0000)),(3,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffffffff00000000)),(1,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xf0f00000f0f00000)),(2,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xf0f00000f0f00000)),(1,(duplicateRows 0xf0f00000f0f0),(duplicateRows 0xaaaaaaaaaaaaaaaa)),(3,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffffff00ffffff00)),(1,(duplicateRows 0xff000000ff0000),(duplicateRows 0xaaaaaaaaaaaaaaaa)),(3,(duplicateRows 0xff000000ff0000),(duplicateRows 0xaaaaaaaaaaaaaaaa)),(2,(duplicateRows 0xaaaaaaaaaaaaaaaa),(duplicateRows 0xffff000000000000)),(1,(duplicateRows 0xffff00000000),(duplicateRows 0xaaaaaaaaaaaaaaaa))]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Pairs : Array Nat := #[0,0x8000000000000080,(joinLimbs 0x400000040 0x40000004000),(joinLimbs 0x200000 0x40000000),(joinLimbs 0xc18000000 0),(joinLimbs 0x800000100 0x100000008000),(joinLimbs 0x300000 0),0x40000000,0x30000000,(joinLimbs 0xc000000c0 0xc000000c000),(joinLimbs 0x8000000 0x8000000800000080),(joinLimbs 0x810000000 0),0x20000000000000100,(joinLimbs 0x10000000 0x2000000000),(joinLimbs 0x20000002000 0x2000000200000),3,0x10000000,(joinLimbs 0xc00000000 0xc000),(joinLimbs 0x400000000 0x4000),(joinLimbs 0x200000 0),0x18000000000000180,(joinLimbs 0x1400000080 0xc0000008000),(joinLimbs 0xc00000080 0x100000008000),0x60000000,(joinLimbs 0xd18000000 0),0xc1800000000,0xc000000c0000000000,(joinLimbs 0x18000001 0x8000001800000180),(joinLimbs 0x18000000 0x1800000000),(joinLimbs 0x1830000000 0),0x183000000000,(joinLimbs 0x1010000000 0),(joinLimbs 0x10000080 0x82000000000),(joinLimbs 0x10000000 0x1800000000),0x18000000000000100,0x101000000000,0x820000080000000100,(joinLimbs 0xc30000000 0),(joinLimbs 0x1400000000 0x14000),0x28000000000000280,0x70000000,7,(joinLimbs 0x800000 0x10000000),(joinLimbs 0x300000 0x90000000),(joinLimbs 0xa00000 0x50000000),(joinLimbs 0x300000 0xb0000000),(joinLimbs 0x300000 0xa0000000),(joinLimbs 0x100000 0),0xc,0x60000000000000180,(joinLimbs 0xc00000 0),(joinLimbs 0x400000 0),(joinLimbs 0xd00000 0x10000000),(joinLimbs 0xe00000 0),0x80000000000000780,(joinLimbs 0x1200000 0x110000000),(joinLimbs 0x1100000 0x10000000),(joinLimbs 0x1200000 0x10000000),(joinLimbs 0x1300000 0),0x14,0x30000000000000a00,0x30000000000000b80,(joinLimbs 0xc0000000 0x3000000000),0xb0000000000000a80,0x190000000,0x17,0x1a,0x18,0x30000000000000d00,(joinLimbs 0x1b00000 0x10000000),(joinLimbs 0x300000 0x1c0000000),0x400000000000002,0x130000000,0x1d0000000,6,(joinLimbs 0xe8000000 0xc800000000),(joinLimbs 0x1e00000 0x50000000),(joinLimbs 0x300000 0x1e0000000),(joinLimbs 0x1f00000 0x10000000),(joinLimbs 0x2000000 0x10000000),0x600000000000000,0x70000000000000180,(joinLimbs 0x2100000 3),2,(joinLimbs 0x2200000 0x10000000),(joinLimbs 0x1180000c0 0xc1800000000),(joinLimbs 0x9400000180 0x180000090000),(joinLimbs 0xc00000000 0x98000),0xc180000c0000001180,(joinLimbs 0xc183000c0 0xd427000c000),(joinLimbs 0xa800000180 0x1800000a4000),(joinLimbs 0x962b00100 0x102840008000),(joinLimbs 0xc00000016 0x800000000000c180),(joinLimbs 0xb418000000 0),(joinLimbs 0xbc00000180 0x1800000b8000),(joinLimbs 0x800000102 0x4001000000098b0),0xd6800000000,(joinLimbs 0xc18000000 0x1680000c000),(joinLimbs 0xcc00000180 0x1800000c8000),(joinLimbs 0xd000000000 0xc000),(joinLimbs 0x1000000000 0xc000),(joinLimbs 0x5b3500040 0x40810004000),(joinLimbs 0xdc000000c0 0xc0000090000),(joinLimbs 0xc00000c80 0xe0000000c000),(joinLimbs 0xe9c8000000 0),(joinLimbs 0x1c8000180 0x19f000000000),(joinLimbs 0x9ebc00100 0x11d840008000),(joinLimbs 0x1800000003 0x19f00),0x30000000000002000,(joinLimbs 0x218000000 0x3000000000),(joinLimbs 0x19d0000000 0),(joinLimbs 0x408100000 0x80000008000180bf),(joinLimbs 0x1818300003 0x180001a141),(joinLimbs 0x1a2c400001 0x8000003000018183),(joinLimbs 0x800000103 0x400100000008346),(joinLimbs 0x11c30000000 0),(joinLimbs 0x120000000c0 0xc0000018000),(joinLimbs 0xc00000180 0x124000000c000),(joinLimbs 0x1a50000000 0x3000018000),(joinLimbs 0x12c000000c0 0xc00000a4000),(joinLimbs 0xc00000bc0 0x130000000c000),(joinLimbs 0x11dc8000000 0),0x1a50000180000001c80,0x270000000000002680,(joinLimbs 0x280000000 0x27800000000),(joinLimbs 0x14400000080 0x180000008000),(joinLimbs 0x14800000080 0x180000008000),(joinLimbs 0x14800002a 0x29800001200),0x18000000000001300,(joinLimbs 0xc183000c0 0xeb55000c000),(joinLimbs 0x268000000 0x20000000000),(joinLimbs 0x18000180 0xc1800000000),(joinLimbs 0xac5700100 0x102840008000),(joinLimbs 0xc00000000 0x14000),(joinLimbs 0x16800000180 0x1640000018000),(joinLimbs 0x270000000 0x3000000000),(joinLimbs 0xc18000000 0x1800018000),(joinLimbs 0x278000000 0x3000000000),(joinLimbs 0x1800000001 0x800000000000c180),(joinLimbs 0x2e0000003 0x3000002d80),(joinLimbs 0x1818000000 0),(joinLimbs 0x17800000bc0 0x17400000c8000),0xc3000000000,0x1a0000000000000180,(joinLimbs 0x280000000 0x21800000000),0xc18000180000000180,(joinLimbs 0xb05f00100 0x102040008000),(joinLimbs 0x10000031 0x30800000100),(joinLimbs 0x10000002 0x8000001800000100),(joinLimbs 0x10000001 0x8000002000000100),(joinLimbs 0x19000000080 0x18c0000008000),(joinLimbs 0xcc0000006000 0x600000ca00000),(joinLimbs 0x600000d0000 0xce000000600000),(joinLimbs 0x60000006000 0x6000000600000),(joinLimbs 0xd800000d6000 0xd400000d200000),(joinLimbs 0x600000e0000 0x600000de00000),(joinLimbs 0xe40000006000 0xe2000000600000),(joinLimbs 0xdc0000008000 0x800000da00000),(joinLimbs 0x20000002000 0x8002000000200080),(joinLimbs 0x60000008000 0x6000000a00000),(joinLimbs 0x80000006000 0x8000000600000),(joinLimbs 0xe80000008000 0x800000e600000)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7N := fcDecode s7Ws s7Cs s7Pairs 7 7 8 7 8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Nodes : Array FCNode := #[s7N 0x840608080 0x10608080 1,s7N 0x42070c0800a 0x218284 1,s7N 0x42071a08400 0x218287 1,s7N 0x438f0420700 0x228488 1,s7N 0x42072208400 0x22860b 1,s7N 0x43940420013 0x23c70d 1,s7N 0x42070c08b00 0x238890 1,s7N 0x43980420013 0x238992 1,s7N 0x43860400d9a 0x258a94 1,s7N 0x43860400d9d 0x258a97 1,s7N 0x4f070c0801b 0x258a98 1,s7N 0x43860400f9b 0x258a99 1,s7N 0x42060420020 0x25819a 1,s7N 0x4206040401c 0x258182 1,s7N 0x43860405080 0x20c11b 1,s7N 0x43860404022 0x20c11c 1,s7N 0x42060414080 0x20c101 0x1280000000000000000,s7N 0x42060404019 0x20c113 1,s7N 0x42090608400 0x20c080 (joinLimbs 0x10f00 0x2900000000000000),s7N 0x51860414400 0x20c09d 1,s7N 0x42070c0801b 0x27cf15 1,s7N 0x42074a08400 0x27d0a0 1,s7N 0x42030420027 0x288080 1,s7N 0x43830420028 0x204023 1,s7N 0x42070c08029 0x2992a4 1,s7N 0x42070c0802c 0x2a5427 1,s7N 0x4207042002f 0x2b15aa 1,s7N 0x42070c08032 0x2bd72d 1,s7N 0x2103861000610 0x4330 0x110,s7N 0x210386042000b 0x4305 (joinLimbs (joinLimbs 1 0x300000000000000) 0x2b000000002a00),s7N 0x2103860420035 0x4331 1,s7N 0x2103860a2000c 0x4301 0x117000000,s7N 0x42071e08400 0x4509 (joinLimbs 0x101000000 0x11000000),s7N 0x21038f0420010 0x4509 (joinLimbs (joinLimbs 1 0x2c00000000000000) 0x6000000000000),s7N 0x2103860420012 0x450c (joinLimbs (joinLimbs 1 0x300000000000000) 0x2d000000000000),s7N 0x2103860421b00 0x4532 1,s7N 0x43860420700 0x4508 0x1120000,s7N 0x21c3021038010 0x4508 (joinLimbs 0x12e0000 0x700),s7N 0x2103950420013 0x478e (joinLimbs (joinLimbs 0x130000000 0) 0x2f000000000000),s7N 0x2103b70c08400 0x47b3 1,s7N 0x2103860420038 0x47b4 (joinLimbs (joinLimbs 1 0x300000000000000) 0),s7N 0x43940c08400 0x478d 0x10100000031000000,s7N 0x21ca940c08400 0x478d (joinLimbs 0x133320000000000 0),s7N 0x2103860420017 0x4711 (joinLimbs (joinLimbs 1 0x300000000000000) 0x3400),s7N 0x2103b90c08400 0x4735 1,s7N 0x2103821000c93 0x4713 (joinLimbs (joinLimbs 0x135 0) 0x17),s7N 0x42070c0801b 0x4b15 (joinLimbs 0x1360000 0),s7N 0x2103860400e1b 0x4b15 (joinLimbs (joinLimbs 0x137 0) 0x10),s7N 0x210386042003a 0x4b36 1,s7N 0x2103bb0c08400 0x4b37 1,s7N 0x2103021000e27 0x4b38 0x110,s7N 0x2103860420027 0x4b38 1,s7N 0x278386042001c 0x4b18 (joinLimbs (joinLimbs 1 0x1300000000000000) 0x3800),s7N 0x4386042001f 0x4b19 0x11200,s7N 0x21c3021000e1f 0x4b19 0x13900000007,s7N 0x210486042001c 0x4b03 (joinLimbs 0x13b003a0000 0),s7N 0x42070c08080 0x4182 (joinLimbs 0x13f003e3d 0x3c000000000000),s7N 0x2104860414400 0x4181 (joinLimbs (joinLimbs 0x14200000000 0xf060041000040) 0),s7N 0x42070cf0400 0x41b9 (joinLimbs 0x101000000 0),s7N 0x21038604f0400 0x41b9 1,s7N 0x2104860420019 0x4193 (joinLimbs 0x10f004300000000 0),s7N 0x4207042003d 0x41ba (joinLimbs 0x10100000000 0),s7N 0x210386042003d 0x41ba 1,s7N 0x51870c08400 0x419d (joinLimbs 0x101000044 0),s7N 0x210386042001c 0x4f9e (joinLimbs (joinLimbs 1 0x300000000000000) 0x4500),s7N 0x2103860498400 0x4fa1 (joinLimbs (joinLimbs 0x10300 0x46) 0),s7N 0x2103be0c08400 0x4fbb (joinLimbs (joinLimbs 0x147000000 0) 0),s7N 0x21030210013a4 0x4fa2 0x148,s7N 0x210386042003f 0x513c 1,s7N 0x2103c00c08400 0x513d 1,s7N 0x2103020a20027 0x5101 (joinLimbs 0x1490000000000 0x8000000),s7N 0x21030210013ab 0x5126 1,s7N 0x2117060420027 0x5129 1,s7N 0x2103021001399 0x5113 0x108,s7N 0x2103860420041 0x5fbe 1,s7N 0x2103860420043 0x60c0 (joinLimbs (joinLimbs 1 0x1300000000000000) 0),s7N 0x2103868a08400 0x40c2 0x14a0000000000,s7N 0x2103860420046 0x40c3 (joinLimbs 0x1060000 0),s7N 0x42070608400 0x4080 (joinLimbs 0x101001400 0x14b000000010000),s7N 0x2103830414400 0x4080 (joinLimbs (joinLimbs 0x14c00 6) 0),s7N 0x43860420028 0x40a3 0x11200,s7N 0x21c3020a20028 0x40a3 (joinLimbs 0x14d0000000000 0x7000000),s7N 0x2103860422380 0x5344 1,s7N 0x210386042002a 0x5325 (joinLimbs (joinLimbs 1 0x300000000080000) 0x4e00),s7N 0x210386042002d 0x54a8 (joinLimbs (joinLimbs 1 0x300000000080000) 0x4f00),s7N 0x2103860420048 0x54c5 1,s7N 0x2103860422480 0x49c6 0x15000000000000000,s7N 0x210386042004a 0x49c7 (joinLimbs 0x1060000 0),s7N 0x43980c08400 0x4992 0x10100000051000000,s7N 0x21cc060420019 0x4992 (joinLimbs 0x1070000 0),s7N 0x2118070c08400 0x562b (joinLimbs (joinLimbs 0x15300000000 0x520000000000) 0),s7N 0x210386042004b 0x5648 1,s7N 0x2103860422600 0x57c9 1,s7N 0x2103860420033 0x57ae (joinLimbs (joinLimbs 1 0x1300000000000000) 0x5400),s7N 0x210386042000c 0x86 (joinLimbs (joinLimbs 0x10100 0x500570000560000) 0x1109015518000204),s7N 0x2103860420010 0x8a (joinLimbs (joinLimbs 0x10100 0x5b000000005a1a00) 0x1159005818000219),s7N 0x2103950c08400 0x8f (joinLimbs (joinLimbs 0x15f000001 0x5e000000005d1b) 0xa0400005c000000),s7N 0x2103860420013 0x8e (joinLimbs (joinLimbs 0x164000100 0x563000000621c01) 0x6160000009000204),s7N 0x210386042001c 0x96 (joinLimbs (joinLimbs 0x10100 0x6a00000169680000) 0x6700006600651d),s7N 0x2104870c08400 0x83 (joinLimbs (joinLimbs 0x17200000001 0x1d71706f6e6d6c) 0x6b000000000000),s7N 0x2103860420024 0x9f (joinLimbs (joinLimbs 0x10100 0x5000001761e0000) 0x75000074000273),s7N 0x2103860420027 0xa2 (joinLimbs (joinLimbs 0x10100 0x57c7b007a790000) 0x7800007700021e),s7N 0x2103860420042 0xbf (joinLimbs (joinLimbs 0x10c22210120 0xb000000007d0000) 0x1600001500021f),s7N 0x2103860420044 0xc1 (joinLimbs (joinLimbs 0x10d0d0c0124 0xb000000007e0000) 0x16000015000223),s7N 0x2103860414400 0x81 (joinLimbs (joinLimbs 0x12600858401 0x14830401821a81) 0x2501800a7f00),s7N 0x210386042002b 0xa6 (joinLimbs (joinLimbs 0x12600000100 0x514880187190000) 0x9000025000286),s7N 0x2117070c08400 0xa9 (joinLimbs (joinLimbs 0x10500000001 0x48c1b0a8b8a00) 0x1891c0000000000),s7N 0x2103860420019 0x93 (joinLimbs (joinLimbs 0x10100 0x9291000190040000) 0x8f8e00000900028d),s7N 0x2103b10c08400 0xac (joinLimbs (joinLimbs 0x1200b0d0c01 0xc1f002700009594) 0xa93000000000000),s7N 0x2103860420034 0xaf (joinLimbs (joinLimbs 0x1242221010d 0xb00270000230000) 0x16000015000296),s7N 0x42070c08400 1 (joinLimbs 0x1a1a09f9e9d9c9b 0xe9a990e980e970e)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7FCheck := fcCheck s7Goal s7Raw s7Cuts s7Nodes 7

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Ok0 : fcSpan 0 8 s7FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Ok8 : fcSpan 8 8 s7FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Ok16 : fcSpan 16 8 s7FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Ok24 : fcSpan 24 8 s7FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Ok32 : fcSpan 32 8 s7FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Ok40 : fcSpan 40 8 s7FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Ok48 : fcSpan 48 8 s7FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Ok56 : fcSpan 56 8 s7FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Ok64 : fcSpan 64 8 s7FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Ok72 : fcSpan 72 8 s7FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Ok80 : fcSpan 80 8 s7FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Ok88 : fcSpan 88 8 s7FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Ok96 : fcSpan 96 8 s7FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def s7Ok104 : fcSpan 104 7 s7FCheck = true := by decide +kernel

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s7All : fcSpan 0 111 s7FCheck = true := (fcSpanMerge (fcSpanMerge (fcSpanMerge s7Ok0 (fcSpanMerge s7Ok8 s7Ok16)) (fcSpanMerge (fcSpanMerge s7Ok24 s7Ok32) (fcSpanMerge s7Ok40 s7Ok48))) (fcSpanMerge (fcSpanMerge s7Ok56 (fcSpanMerge s7Ok64 s7Ok72)) (fcSpanMerge (fcSpanMerge s7Ok80 s7Ok88) (fcSpanMerge s7Ok96 s7Ok104))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s7NoFromCheck (slices : ∀ c ∈ s7Cuts, Slice true s7Raw s7Goal c.1 c.2) :
    Impossible true s7Goal (s7Lower-1) s7Raw.toFinset := by
  have good : ∀ i, i < s7Nodes.size → s7FCheck i = true := by
    intro i hi
    exact fcSpanAt s7All (Nat.zero_le _) (by simpa only [show s7Nodes.size = 111 by decide +kernel, Nat.zero_add] using hi)
  have z := fcCheckSound slices good 110 (by decide +kernel)
  have wt : (s7Nodes[110]?.getD default).ws.toFinset = s7Raw.toFinset := by decide +kernel
  have ct : (s7Nodes[110]?.getD default).cap = s7Lower-1 := by decide +kernel
  rwa [wt,ct] at z

end PEqualNP.Outside.L_meta_115163.Free

namespace PEqualNP.Outside.L_meta_115163.Free
theorem s0Slices : ∀ c ∈ s0Cuts, Slice true s0Raw s0Goal c.1 c.2 := s0SlicesFrom
theorem s0No : Impossible true s0Goal (s0Lower-1) s0Raw.toFinset := s0NoFromCheck s0Slices
theorem s0Stock : Lower true s0Raw s0Goal s0Lower := s0StockOf s0No
theorem s1Slices : ∀ c ∈ s1Cuts, Slice true s1Raw s1Goal c.1 c.2 := s1SlicesFrom
theorem s1No : Impossible true s1Goal (s1Lower-1) s1Raw.toFinset := s1NoFromCheck s1Slices
theorem s1Stock : Lower true s1Raw s1Goal s1Lower := s1StockOf s1No
theorem s2Slices : ∀ c ∈ s2Cuts, Slice true s2Raw s2Goal c.1 c.2 := s2SlicesFrom
theorem s2No : Impossible true s2Goal (s2Lower-1) s2Raw.toFinset := s2NoFromCheck s2Slices
theorem s2Stock : Lower true s2Raw s2Goal s2Lower := s2StockOf s2No
theorem s3Slices : ∀ c ∈ s3Cuts, Slice true s3Raw s3Goal c.1 c.2 := s3SlicesFrom s2Stock
theorem s3No : Impossible true s3Goal (s3Lower-1) s3Raw.toFinset := s3NoFromCheck s3Slices
theorem s3Stock : Lower true s3Raw s3Goal s3Lower := s3StockOf s3No
theorem s4Slices : ∀ c ∈ s4Cuts, Slice true s4Raw s4Goal c.1 c.2 := s4SlicesFrom s2Stock
theorem s4No : Impossible true s4Goal (s4Lower-1) s4Raw.toFinset := s4NoFromCheck s4Slices
theorem s4Stock : Lower true s4Raw s4Goal s4Lower := s4StockOf s4No
theorem s5Slices : ∀ c ∈ s5Cuts, Slice true s5Raw s5Goal c.1 c.2 := s5SlicesFrom s2Stock
theorem s5No : Impossible true s5Goal (s5Lower-1) s5Raw.toFinset := s5NoFromCheck s5Slices
theorem s5Stock : Lower true s5Raw s5Goal s5Lower := s5StockOf s5No
theorem s6Slices : ∀ c ∈ s6Cuts, Slice true s6Raw s6Goal c.1 c.2 := s6SlicesFrom
theorem s6No : Impossible true s6Goal (s6Lower-1) s6Raw.toFinset := s6NoFromCheck s6Slices
theorem s6Stock : Lower true s6Raw s6Goal s6Lower := s6StockOf s6No
theorem s7Slices : ∀ c ∈ s7Cuts, Slice true s7Raw s7Goal c.1 c.2 := s7SlicesFrom s0Stock s1Stock s3Stock s4Stock s5Stock s6Stock
theorem s7No : Impossible true s7Goal (s7Lower-1) s7Raw.toFinset := s7NoFromCheck s7Slices
theorem s7Stock : Lower true s7Raw s7Goal s7Lower := s7StockOf s7No
end PEqualNP.Outside.L_meta_115163.Free

theorem PEqualNP.Outside.L_meta_115163 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 317524098861467636644062155054136732160 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 317524098861467636644062155054136732160 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_115163.Free.solve (PEqualNP.Outside.L_meta_115163.Free.signedFromLowSix PEqualNP.Outside.L_meta_115163.Free.s7Stock)

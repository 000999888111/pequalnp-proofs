import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129266__k12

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
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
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
-- Generic verifier adapted from b-chase's V_meta_127691__k13 (Apache-2.0).
-- All row-specific search states, hints and circuit gates are regenerated.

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

def w0 : Nat := 0x00aa00aafaaafaaa
def w1 : Nat := 0x00cc00cc00cc00cc
def w2 : Nat := 0x00f000f000f000f0
def w3 : Nat := 0x00f000f0f0f0f0f0
def w4 : Nat := 0x00f0f0f000f0f0f0
def w5 : Nat := 0x00fa00fa00fa00fa
def w6 : Nat := 0x00fa00fafafafafa
def w7 : Nat := 0x0500050005000500
def w8 : Nat := 0x05000500ff00ff00
def w9 : Nat := 0x0505000005050000
def w10 : Nat := 0x0a0a0a0a0a0a0a0a
def w11 : Nat := 0x0c0c0c0c0c0c0c0c
def w12 : Nat := 0x0f0000000f000000
def w13 : Nat := 0x0f000f0000000000
def w14 : Nat := 0x0f000f000f000f00
def w15 : Nat := 0x0f00ff000f00ff00
def w16 : Nat := 0x0f0a0f0a0f0a0f0a
def w17 : Nat := 0x0f0f00000f0f0000
def w18 : Nat := 0x0fff00000fff0000
def w19 : Nat := 0x3030303030303030
def w20 : Nat := 0x3232323232323232
def w21 : Nat := 0x3300330033003300
def w22 : Nat := 0x3330303033303030
def w23 : Nat := 0x3330333030303030
def w24 : Nat := 0x3330333033303330
def w25 : Nat := 0x4444444444444444
def w26 : Nat := 0x5000500050005000
def w27 : Nat := 0x5050505050505050
def w28 : Nat := 0x5500000055000000
def w29 : Nat := 0x5500550000000000
def w30 : Nat := 0x5500550055005500
def w31 : Nat := 0x5550555050505050
def w32 : Nat := 0x5550555055505550
def w33 : Nat := 0x88cc88cc88cc88cc
def w34 : Nat := 0xaaaaaaaaaaaaaaaa
def w35 : Nat := 0xaafaaafafafafafa
def w36 : Nat := 0xafaaafaaafaaafaa
def w37 : Nat := 0xafaf0000afaf0000
def w38 : Nat := 0xafff0000afff0000
def w39 : Nat := 0xc0c0c0c0c0c0c0c0
def w40 : Nat := 0xc8c8c8c8c8c8c8c8
def w41 : Nat := 0xccc0c0c0ccc0c0c0
def w42 : Nat := 0xccc0ccc0c0c0c0c0
def w43 : Nat := 0xccc0ccc0ccc0ccc0
def w44 : Nat := 0xcccccccccccccccc
def w45 : Nat := 0xcfcf0000cfcf0000
def w46 : Nat := 0xddccddccddccddcc
def w47 : Nat := 0xeeeeeeeeeeeeeeee
def w48 : Nat := 0xf000f000f000f000
def w49 : Nat := 0xf000ff00f000ff00
def w50 : Nat := 0xf030f030f030f030
def w51 : Nat := 0xf0c0f0c0f0c0f0c0
def w52 : Nat := 0xf0f00000f0f00000
def w53 : Nat := 0xf0f0f0f0f0f0f0f0
def w54 : Nat := 0xf5f0f5f0f0f0f0f0
def w55 : Nat := 0xf5f0f5f0f5f0f5f0
def w56 : Nat := 0xfa00fa0000000000
def w57 : Nat := 0xfa00fa00fa00fa00
def w58 : Nat := 0xfaaafaaa00000000
def w59 : Nat := 0xfaaafaaafaaafaaa
def w60 : Nat := 0xfafaaaaafafaaaaa
def w61 : Nat := 0xfafafafa00000000
def w62 : Nat := 0xfafafafafafafafa
def w63 : Nat := 0xfafffaff00000000
def w64 : Nat := 0xfcccfcccfcccfccc
def w65 : Nat := 0xfcfcfcfcfcfcfcfc
def w66 : Nat := 0xff000000ff000000
def w67 : Nat := 0xff00ff0000000000
def w68 : Nat := 0xff00ff00ff00ff00
def w69 : Nat := 0xff05000005050000
def w70 : Nat := 0xff05ff0500000000
def w71 : Nat := 0xff0f00000f0f0000
def w72 : Nat := 0xff50ff5050505050
def w73 : Nat := 0xffaaaaaaffaaaaaa
def w74 : Nat := 0xffaaffaa00000000
def w75 : Nat := 0xffaaffaaaaaaaaaa
def w76 : Nat := 0xffaaffaaffaaffaa
def w77 : Nat := 0xffccffccffccffcc
def w78 : Nat := 0xfff0f0f0fff0f0f0
def w79 : Nat := 0xfff0fff000000000
def w80 : Nat := 0xfff0fff0f0f0f0f0
def w81 : Nat := 0xfff0fff0fff0fff0
def w82 : Nat := 0xfffafffaf0f0f0f0
def w83 : Nat := 0xfffafffafafafafa
def w84 : Nat := 0xffff0000ffff0000
def w85 : Nat := 0xffffffff00000000
def s0_T : Nat := 0x2e2e2e2e2e2e2e2e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,6,s0_C.map (mkCut true s0_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w34,w44,w53],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x2eee2eee2eee2eee
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x000000000000f0f0,3,[0,1,3]) := mkSlice (w := 4) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 4 := lowProjected (k := 3) s1_B s1_slice (by decide)
def s2_T : Nat := 0x08a808a808a808a8
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s2_B s0_B s0_L rfl
theorem s2_L : LowN true s2_R s2_T 4 := lowProjected (k := 3) s2_B s2_slice (by decide)
def s3_T : Nat := 0x0afe0afe0afe0afe
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_slice : SliceN true s3_R s3_T (0x0000000000003333,3,[0,2,3]) := mkSlice (w := 0) s3_B s0_B s0_L rfl
theorem s3_L : LowN true s3_R s3_T 4 := lowProjected (k := 3) s3_B s3_slice (by decide)
def s4_T : Nat := 0xacacacacacacacac
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_Y : ∀ q ∈ s4_Z, SliceN true s4_R s4_T q := by
  intro q h; cases h
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,5,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0 : List StP := [([w34,w44,w53],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G2x0_ok : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
noncomputable def s4_D2 : BTree StP := (BL s4_G2x0)
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_G2x0_ok)
theorem s4_L : LowN true s4_R s4_T 3 := lowSearchT s4_B s4_I2 0 rfl
def s5_T : Nat := 0xacecacecacecacec
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x000000000000ff00,3,[0,1,2]) := mkSlice (w := 8) s5_B s4_B s4_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0x0aca0aca0aca0aca
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_slice : SliceN true s6_R s6_T (0x00000000000000ff,3,[1,0,2]) := mkSlice (w := 0) s6_B s4_B s4_L rfl
theorem s6_L : LowN true s6_R s6_T 4 := lowProjected (k := 3) s6_B s6_slice (by decide)
def s7_T : Nat := 0x0acafaea0acafaea
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,5,21)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x00000000cccccccc,4,[0,2,3,4]),(0x0000000055555555,4,[2,1,3,4]),(0x00000000f0f0f0f0,4,[1,0,3,4]),(0x0000000050505050,3,[1,3,4]),(0x0000000033003300,3,[0,2,4]),(0x0000000000ff00ff,4,[1,0,2,4]),(0x00000000ffff0000,4,[0,1,2,3]),(0x0000000000ff0000,3,[1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s7_B s1_B s1_L rfl,mkSlice (w := 0) s7_B s2_B s2_L rfl,mkSlice (w := 4) s7_B s3_B s3_L rfl,mkSlice (w := 4) s7_B s0_B s0_L rfl,mkSlice (w := 8) s7_B s0_B s0_L rfl,mkSlice (w := 0) s7_B s5_B s5_L rfl,mkSlice (w := 16) s7_B s6_B s6_L rfl,mkSlice (w := 16) s7_B s4_B s4_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RN (RL (2,[])) (RL (6,[])))) (RN (RN (RL (1,[])) (RL (5,[]))) (RN (RL (3,[])) (RL (7,[])))))
def s7_t : Tabs := (8,45,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RN (RN (RL (6,4)) (RL (3,8))) (RL (22,28))) (RN (RN (RL (12,8)) (RL (17,29))) (RL (6,20)))) (RN (RN (RN (RL (12,4)) (RL (9,29))) (RL (22,30))) (RN (RN (RL (1,8)) (RL (25,31))) (RL (13,20))))) (RN (RN (RN (RN (RL (5,21)) (RL (9,2))) (RL (3,2))) (RN (RN (RL (23,31)) (RL (22,2))) (RL (9,0)))) (RN (RN (RN (RL (23,21)) (RL (12,29))) (RL (5,20))) (RN (RL (17,21)) (RL (22,21)))))) (RN (RN (RN (RN (RN (RL (1,0)) (RL (5,0))) (RL (1,21))) (RN (RN (RL (1,4)) (RL (22,0))) (RL (7,20)))) (RN (RN (RN (RL (6,2)) (RL (12,2))) (RL (1,20))) (RN (RL (17,16)) (RL (22,20))))) (RN (RN (RN (RN (RL (12,28)) (RL (9,8))) (RL (14,30))) (RN (RN (RL (1,2)) (RL (22,18))) (RL (12,0)))) (RN (RN (RN (RL (5,4)) (RL (14,2))) (RL (6,8))) (RN (RL (6,0)) (RL (3,0))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0 : List StP := [([w34,w51,w52,w68],[2,16,4,18,31,13,27,24,28])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G3x0_ok : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
noncomputable def s7_D3 : BTree StP := (BL s7_G3x0)
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_G3x0_ok)
noncomputable def s7_G4x0 : List StP := [([w34,w51,w53,w68,w84],[2,4,17,3,15,1,31,34,50,0]),([w34,w52,w53,w68,w77],[2,4,3,6,10,33,35,12,32,18,24,38,16,5,0]),([w34,w50,w53,w68,w84],[2,4,5,8,1,16,3,25,42,50]),([w1,w34,w52,w53,w68],[2,3,9,6,4,1,12,25,17,10,13,27,18]),([w44,w52,w53,w60,w68],[1,5,9,2,23,6,26,12,17,22,4,29,10,13]),([w44,w53,w60,w68,w84],[9,2,1,5,23,6,12,17,26,10,22,13,4,29])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G4x0_ok : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
noncomputable def s7_D4 : BTree StP := (BL s7_G4x0)
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_G4x0_ok)
noncomputable def s7_G5x0 : List StP := [([0x5555000055550000,w34,w44,w53,w68,w84],[1,6,5,21,30,44,2,9,14,4,12,10,13,3,39]),([w34,w39,w53,w68,w84],[2,15,3,1,9,7,5,11,4,8,14,16,50,48]),([w19,w34,w53,w68,w84],[2,21,20,3,16,45,1,8,5,7,11,14,50,48]),([w34,w53,w68,w77,w84],[2,15,3,6,8,1,7,4,5,50,53,0]),([w1,w34,w53,w68,w84],[19,6,3,15,1,8,7,17,4,50,53,0]),([w34,w44,w48,w53,w84],[2,1,4,5,11,6,15,7,3,19,14,20,28,48,51]),([w2,w34,w44,w53,w84],[8,3,1,14,40,41,7,5,11,4,6,50,48])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G5x0_ok : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
noncomputable def s7_G5x1 : List StP := [([w34,w44,w52,w53,w68],[7,3,11,6,5,20,2,9,1,19,10,36,18,49,52,0]),([w34,w44,w52,w53,w68,w84],[2,1,5,21,30,9,6,12,10,13,3,52,47,0]),([0x0000f0f00000f0f0,w34,w44,w53,w68],[8,1,21,19,37,43,5,4,7,11,3,20,6,53,48])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G5x1_ok : K true s7_T s7_t 4 s7_D4 s7_G5x1 = true := rfl
noncomputable def s7_D5 : BTree StP := (BN (BL s7_G5x0) (BL s7_G5x1))
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LN (LL s7_B s7_W s7_I4 s7_G5x0_ok) (LL s7_B s7_W s7_I4 s7_G5x1_ok))
noncomputable def s7_G6x0 : List StP := [([w34,w44,w53,w68,w84],[2,1,6,5,4,15,11,7,3,8,14,9,50,49,46,51,52,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G6x0_ok : K true s7_T s7_t 5 s7_D5 s7_G6x0 = true := rfl
noncomputable def s7_D6 : BTree StP := (BL s7_G6x0)
theorem s7_I6 : LevelNT true s7_T 6 s7_D6 := (LL s7_B s7_W s7_I5 s7_G6x0_ok)
theorem s7_L : LowN true s7_R s7_T 7 := lowSearchT s7_B s7_I6 0 rfl
def s8_T : Nat := 0x6666666666666666
def s8_R : List Nat := [0,1]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_Y : ∀ q ∈ s8_Z, SliceN true s8_R s8_T q := by
  intro q h; cases h
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,4,s8_C.map (mkCut true s8_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s8_D1 : BTree StP := BL []
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := levelEmpty
noncomputable def s8_G2x0 : List StP := [([w34,w44],[1,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_G2x0_ok : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
noncomputable def s8_D2 : BTree StP := (BL s8_G2x0)
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_G2x0_ok)
theorem s8_L : LowN true s8_R s8_T 3 := lowSearchT s8_B s8_I2 0 rfl
def s9_T : Nat := 0x6e6e6e6e6e6e6e6e
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0x00000000000000f0,3,[0,1]) := mkSlice (w := 4) s9_B s8_B s8_L rfl
theorem s9_L : LowN true s9_R s9_T 4 := lowProjected (k := 3) s9_B s9_slice (by decide)
def s10_T : Nat := 0x2cec2cec2cec2cec
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_slice : SliceN true s10_R s10_T (0x000000000000aaaa,4,[1,2,3]) := mkSlice (w := 1) s10_B s9_B s9_L rfl
theorem s10_L : LowN true s10_R s10_T 5 := lowProjected (k := 4) s10_B s10_slice (by decide)
def s11_T : Nat := 0x2c2c2c2c2c2c2c2c
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_slice : SliceN true s11_R s11_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s11_B s8_B s8_L rfl
theorem s11_L : LowN true s11_R s11_T 4 := lowProjected (k := 3) s11_B s11_slice (by decide)
def s12_T : Nat := 0x0ac00ac00ac00ac0
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0x000000000000aaaa,4,[1,3,2]) := mkSlice (w := 1) s12_B s11_B s11_L rfl
theorem s12_L : LowN true s12_R s12_T 5 := lowProjected (k := 4) s12_B s12_slice (by decide)
def s13_T : Nat := 0xeac8eac8eac8eac8
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_Y : ∀ q ∈ s13_Z, SliceN true s13_R s13_T q := by
  intro q h; cases h
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s13_t : Tabs := (0,9,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RL (3,1)) (RL (9,12))) (RL (6,10))) (RN (RL (6,2)) (RL (9,0)))) (RN (RN (RL (3,2)) (RL (6,12))) (RN (RL (6,4)) (RL (9,1))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0 : List StP := [([w34,w44,w53,w68],[4,2,3,8,1,9,7,6,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G3x0_ok : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
noncomputable def s13_D3 : BTree StP := (BL s13_G3x0)
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_G3x0_ok)
theorem s13_L : LowN true s13_R s13_T 4 := lowSearchT s13_B s13_I3 0 rfl
def s14_T : Nat := 0x0ac0fac00ac0fac0
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,12,28)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x00000000aaaaaaaa,5,[1,3,2,4]),(0x00000000cccccccc,5,[0,2,3,4]),(0x0000000050505050,3,[1,3,4]),(0x00000000ffff0000,5,[0,1,2,3]),(0x0000000033003300,3,[0,2,4]),(0x000000000000ffff,4,[2,3,0,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_Y : ∀ q ∈ s14_Z, SliceN true s14_R s14_T q := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s14_B s10_B s10_L rfl,mkSlice (w := 2) s14_B s10_B s10_L rfl,mkSlice (w := 4) s14_B s0_B s0_L rfl,mkSlice (w := 16) s14_B s12_B s12_L rfl,mkSlice (w := 8) s14_B s0_B s0_L rfl,mkSlice (w := 0) s14_B s13_B s13_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (5,[]))) (RN (RL (4,[])) (RL (0,[(0,1,3)])))) (RN (RN (RL (2,[])) (RL (0,[(0,2,3)]))) (RL (0,[(2,0,1)])))) (RN (RN (RN (RL (1,[(2,0,1)])) (RL (3,[]))) (RN (RL (1,[])) (RL (1,[(0,2,3)])))) (RN (RN (RL (3,[(2,0,2)])) (RL (1,[(0,1,3)]))) (RL (3,[(2,1,3)])))))
def s14_t : Tabs := (14,44,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RN (RN (RL (6,4)) (RL (6,31))) (RL (25,1))) (RN (RN (RL (9,3)) (RL (22,0))) (RL (25,29)))) (RN (RN (RN (RL (12,8)) (RL (11,3))) (RL (9,29))) (RN (RL (9,24)) (RL (13,28))))) (RN (RN (RN (RN (RL (6,2)) (RL (9,2))) (RL (6,30))) (RN (RN (RL (9,0)) (RL (25,0))) (RL (7,4)))) (RN (RN (RN (RL (9,1)) (RL (12,29))) (RL (14,30))) (RN (RL (25,24)) (RL (14,28)))))) (RN (RN (RN (RN (RN (RL (9,8)) (RL (7,2))) (RL (6,0))) (RN (RN (RL (6,20)) (RL (22,1))) (RL (6,1)))) (RN (RN (RN (RL (12,28)) (RL (11,8))) (RL (11,10))) (RN (RL (22,20)) (RL (13,29))))) (RN (RN (RN (RN (RL (12,4)) (RL (9,31))) (RL (7,5))) (RN (RN (RL (6,5)) (RL (25,17))) (RL (9,10)))) (RN (RN (RN (RL (6,3)) (RL (12,30))) (RL (22,2))) (RN (RL (22,30)) (RL (22,18))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
noncomputable def s14_G3x0 : List StP := [([0x0ace0ace0ace0ace,w53,w68,w84],[2,26,6,1,4,10,7,42,17]),([w4,w10,w44,w68],[1,4,5,3,2,8,28,11,9]),([w1,w15,w34,w53],[5,1,4,7,9,12,27,18,8,34])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G3x0_ok : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
noncomputable def s14_D3 : BTree StP := (BL s14_G3x0)
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_G3x0_ok)
noncomputable def s14_G4x0 : List StP := [([w44,w53,0xf500f500f500f500,w68,w84],[5,1,6,3,2,11,38,35,10,24,4,13,43]),([w1,w10,w53,w68,w84],[6,1,4,2,5,3,9,10,8,11,13,24,17,0]),([w10,w44,w53,w66,w68],[1,2,5,6,4,3,28,8,13,11,31,9,19,0]),([w34,w50,w53,w68,w84],[4,2,6,7,1,18,27,26,13,5,10,41,17]),([w1,w34,w52,w53,w68],[2,1,4,6,5,3,12,10,9,29,8,11,21,0]),([w15,w34,w44,w53,w68],[2,1,3,5,6,19,29,40,7,12,8,33,0]),([w4,w34,w44,w53,w68],[2,1,4,7,6,21,39,31,3,12,36,9,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G4x0_ok : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
noncomputable def s14_D4 : BTree StP := (BL s14_G4x0)
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_G4x0_ok)
noncomputable def s14_G5x0 : List StP := [([w10,w44,w53,w68,w84],[7,16,1,2,6,5,32,23,22,15,14,8,47,46,48,0]),([0xaa00aa00aa00aa00,w44,w53,w68,w84],[3,1,22,25,4,16,15,14,11,47,49]),([w34,w39,w53,w68,w84],[7,2,20,5,25,16,15,14,18,47,49]),([w1,w34,w53,w68,w84],[3,2,6,1,4,44,32,14,9,15,49,51,52,0]),([w34,w44,w48,w53,w68,w84],[1,2,6,3,7,12,8,13,9,10,5,24,17,47,49,45,50,53,54]),([w34,w44,w52,w53,w68],[7,20,30,16,2,3,23,5,14,21,47,55,53,56,0]),([w34,w44,w53,w66,w68],[3,22,23,25,1,4,37,30,15,20,19,49,53,57,58,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x0_ok : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
noncomputable def s14_D5 : BTree StP := (BL s14_G5x0)
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_G5x0_ok)
noncomputable def s14_G6x0 : List StP := [([w34,w44,w53,w68,w84],[1,3,4,6,5,2,7,45,54,50,49,47,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x0_ok : K true s14_T s14_t 5 s14_D5 s14_G6x0 = true := rfl
noncomputable def s14_D6 : BTree StP := (BL s14_G6x0)
theorem s14_I6 : LevelNT true s14_T 6 s14_D6 := (LL s14_B s14_W s14_I5 s14_G6x0_ok)
theorem s14_L : LowN true s14_R s14_T 7 := lowSearchT s14_B s14_I6 0 rfl
def s15_T : Nat := 0x1e1e1e1e1e1e1e1e
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s15_B s8_B s8_L rfl
theorem s15_L : LowN true s15_R s15_T 4 := lowProjected (k := 3) s15_B s15_slice (by decide)
def s16_T : Nat := 0x07ea07ea07ea07ea
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x0000000000005555,4,[1,3,2]),(0x000000000000cccc,4,[0,2,3]),(0x0000000000000f0f,4,[0,3,1]),(0x0000000000003333,3,[0,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_Y : ∀ q ∈ s16_Z, SliceN true s16_R s16_T q := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s16_B s11_B s11_L rfl,mkSlice (w := 2) s16_B s15_B s15_L rfl,mkSlice (w := 0) s16_B s9_B s9_L rfl,mkSlice (w := 0) s16_B s0_B s0_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,0,1)]))) (RL (1,[(1,0,1)]))) (RN (RN (RL (2,[])) (RL (2,[(0,1,2)]))) (RL (0,[(0,0,2)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,1)]))) (RL (2,[(0,0,2)]))) (RN (RN (RL (3,[])) (RL (2,[(2,1,2)]))) (RL (2,[(2,0,2)])))))
def s16_t : Tabs := (12,33,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (10,2))) (RL (3,0))) (RN (RL (9,13)) (RL (5,0)))) (RN (RN (RL (6,2)) (RL (8,13))) (RN (RL (10,11)) (RL (3,15))))) (RN (RN (RN (RL (9,11)) (RL (3,2))) (RN (RL (5,13)) (RL (10,14)))) (RN (RN (RL (8,12)) (RL (6,15))) (RN (RL (5,12)) (RL (7,14)))))) (RN (RN (RN (RN (RL (6,4)) (RL (1,11))) (RN (RL (1,4)) (RL (8,14)))) (RN (RN (RL (6,14)) (RL (1,2))) (RN (RL (6,0)) (RL (6,12))))) (RN (RN (RN (RL (3,11)) (RL (8,11))) (RN (RL (8,0)) (RL (1,13)))) (RN (RN (RL (5,4)) (RL (7,11))) (RN (RL (1,12)) (RL (9,12))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s16_D2 : BTree StP := BL []
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := levelEmpty
noncomputable def s16_G3x0 : List StP := [([0x0f040f040f040f04,w34,w44,w68],[1,5,14,3,7,19,16,6]),([w40,w53,w68,w76],[20,2,4,15,1,10,25,6]),([w44,w53,w57,w76],[3,5,15,1,14,18,17,16,10,6]),([w14,w34,w40,w68],[1,14,3,21,7,4,16,6]),([w5,w14,w34,w44],[10,2,3,4,5,1,21,12]),([w33,w53,w68,w76],[20,5,15,1,14,18,17,16,10,23]),([w44,w53,0xfbaafbaafbaafbaa,w68],[20,5,1,15,14,17,18,10,16,6]),([w14,w34,w43,w68],[1,14,3,21,7,24,16,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G3x0_ok : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := rfl
noncomputable def s16_D3 : BTree StP := (BL s16_G3x0)
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_G3x0_ok)
noncomputable def s16_G4x0 : List StP := [([w34,w44,w53,0xf4f4f4f4f4f4f4f4,w68],[1,3,2,4,6,8,7]),([w34,w44,w53,w68,0xff44ff44ff44ff44],[1,3,5,13,7,10,30,6,2,4,34,36,0]),([w34,0xbb00bb00bb00bb00,w44,w53,w68],[1,2,3,5,7,13,10,31,6,4,35]),([w25,w44,w53,w68,w76],[7,5,4,1,13,15,2,31,20,17,6,35]),([w44,w53,w62,w68,w76],[3,2,13,32,4,8,5,15,10,6,36,0]),([w34,w40,w53,w68],[1,2,3,7,6,4,9,8,11,39,40,0]),([w34,w40,w53,w62,w68],[4,12,3,2,9,8,10,1,6,7,41]),([w20,w34,w53,w62,w68],[4,2,3,6,12,8,10,9,17,14,39]),([w14,w34,w44,w62,w68],[3,2,5,10,9,6,32,4,1,16,34,0]),([w34,w44,w53,w57,w68],[1,3,2,5,9,13,12,4,36,0]),([w34,w44,w53,w68,0xfffafffafffafffa],[3,2,8,4,6,10,21,1,5,12,37,35]),([w5,w34,w44,w53,w68],[13,8,3,2,7,5,4,12,34,0]),([w7,w34,w44,w53,w68],[2,3,1,4,6,13,7,12,10,25,35,37]),([w30,w44,w53,w68,w76],[2,5,7,20,15,4,18,22,1,23,36,0]),([w16,w34,w44,w53,w68],[8,13,2,3,11,4,7]),([w30,w34,w46,w53,w68],[5,3,7,1,4,20,30,17,10,23,14,11,42]),([w33,w34,w53,w68],[1,2,3,7,11,12,5,9,19,4,8,42,0]),([w30,w33,w34,w53,w68],[5,7,1,11,4,12,22,17,10,23,43,0]),([w34,w44,w53,w55,w68],[1,4,2,3,6,8,5]),([w34,0xaeaeaeaeaeaeaeae,w44,w53,w68],[3,2,9,4,6,7,1]),([w34,w44,w53,w68,0xff0cff0cff0cff0c],[1,7,2,3,19,4,10,33,29,5,11,35]),([w34,w44,w53,0xf300f300f300f300,w68],[1,7,5,2,4,22,10,33,3,18,11,34,36,0]),([w11,w14,w34,w44,w68],[19,5,14,7,28,1,6,3,29,21,26,4,35]),([w34,w44,0xeeaaeeaaeeaaeeaa,w53,w68],[2,3,5,9,12,4,1]),([w34,w44,w53,0xfcf0fcf0fcf0fcf0,w68],[1,6,2,12,8,22,15,5,44]),([w34,0xaaeeaaeeaaeeaaee,w44,w53,w68],[3,9,4,12,5,7,1,42]),([w34,w44,w53,0xf0fcf0fcf0fcf0fc,w68],[1,6,3,2,8,12,15,7]),([w32,w34,w44,w53,w68],[3,2,9,4,6,7,8]),([w34,w43,w53,w68],[1,2,3,7,6,13,12,9,8,11,27,44,0]),([w34,w43,w53,w68,w81],[1,3,2,8,6,15,24,7,12,45,0]),([w24,w34,w53,w68,w81],[1,8,2,11,7,6,26,24,14,18,44]),([w14,w34,w44,w68,w81],[1,2,7,6,11,21,26,24,22,10,25,14,28,36,0]),([w34,w36,w44,w53,w68],[2,3,5,9,6,4,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G4x0_ok : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
noncomputable def s16_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s16_G4x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LN (LN (LN (LN (LN (LN (LL s16_B s16_W s16_I3 s16_G4x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s16_G5x0 : List StP := [([w25,w34,w44,w53,w68],[7,4,5,6,1,3,9,8,2,37,35,34,36,0]),([w34,w44,w53,w62,w68],[2,6,3,12,8,9,4,34,38,36,37,35,0]),([w34,w44,w53,w68,w76],[2,3,5,9,13,4,11,1,34,37,35,36,0]),([w30,w34,w44,w53,w68],[2,5,7,3,1,4,11,8,13,19,34,35,37,36,0]),([w11,w34,w44,w53,w68],[1,11,4,13,7,2,9,6,5,37,36,35,34,0]),([w34,0xcc00cc00cc00cc00,w44,w53,w68],[1,5,13,9,2,12,11,8,27,3,37,35,34,36,0]),([w1,w34,w44,w53,w68],[1,7,5,19,12,3,11,9,8,13,2,37,35,34,36,0]),([w34,w44,w53,w68,w81],[1,2,3,13,7,6,11,9,27,5,36,35,34,37,0]),([w14,w34,w44,w53,w68],[1,2,3,13,5,6,11,7,10,36,34,37,35,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x0_ok : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
noncomputable def s16_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s16_G5x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LN (LN (LN (LN (LN (LN (LL s16_B s16_W s16_I4 s16_G5x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s16_G6x0 : List StP := [([w34,w44,w53,w68],[1,2,3,5,9,6,4,13,8,11,34,35,36,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G6x0_ok : K true s16_T s16_t 5 s16_D5 s16_G6x0 = true := rfl
noncomputable def s16_D6 : BTree StP := (BL s16_G6x0)
theorem s16_I6 : LevelNT true s16_T 6 s16_D6 := (LL s16_B s16_W s16_I5 s16_G6x0_ok)
theorem s16_L : LowN true s16_R s16_T 7 := lowSearchT s16_B s16_I6 0 rfl
def s17_T : Nat := 0x07eaffea07eaffea
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,11,27)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x00000000ffff0000,7,[0,1,2,3]) := mkSlice (w := 16) s17_B s16_B s16_L rfl
theorem s17_L : LowN true s17_R s17_T 8 := lowProjected (k := 7) s17_B s17_slice (by decide)
def s18_T : Nat := 0x6eee6eee6eee6eee
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0x000000000000f0f0,4,[0,1,3]) := mkSlice (w := 4) s18_B s9_B s9_L rfl
theorem s18_L : LowN true s18_R s18_T 5 := lowProjected (k := 4) s18_B s18_slice (by decide)
def s19_T : Nat := 0x2acceecc2acceecc
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,27,31),(3,1,9),(4,10,26)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x00000000aaaaaaaa,5,[1,3,2,4]) := mkSlice (w := 1) s19_B s18_B s18_L rfl
theorem s19_L : LowN true s19_R s19_T 6 := lowProjected (k := 5) s19_B s19_slice (by decide)
def s20_T : Nat := 0x002afccc002afccc
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,8,12),(3,4,12),(4,1,17)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_slice : SliceN true s20_R s20_T (0x00000000aaaaaaaa,7,[1,2,3,4]) := mkSlice (w := 1) s20_B s16_B s16_L rfl
theorem s20_L : LowN true s20_R s20_T 8 := lowProjected (k := 7) s20_B s20_slice (by decide)
def s21_T : Nat := 0x02fe02fe02fe02fe
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s21_B s0_B s0_L rfl
theorem s21_L : LowN true s21_R s21_T 4 := lowProjected (k := 3) s21_B s21_slice (by decide)
def s22_T : Nat := 0x2aee2aee2aee2aee
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_slice : SliceN true s22_R s22_T (0x000000000000f0f0,3,[0,1,3]) := mkSlice (w := 4) s22_B s0_B s0_L rfl
theorem s22_L : LowN true s22_R s22_T 4 := lowProjected (k := 3) s22_B s22_slice (by decide)
def s23_T : Nat := 0x002affee002affee
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,19,23),(3,0,8),(4,2,18)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x000000000f0f0f0f,4,[0,1,3,4]),(0x00000000f0f0f0f0,4,[0,1,3,4]),(0x0000000000ff00ff,4,[0,1,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_Y : ∀ q ∈ s23_Z, SliceN true s23_R s23_T q := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s23_B s3_B s3_L rfl,mkSlice (w := 4) s23_B s21_B s21_L rfl,mkSlice (w := 0) s23_B s22_B s22_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s23_t : Tabs := (3,10,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RN (RL (1,0)) (RL (19,27))) (RL (8,0))) (RN (RL (2,18)) (RL (19,18)))) (RN (RN (RN (RL (2,0)) (RL (21,23))) (RL (8,24))) (RN (RL (7,23)) (RL (19,23))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s23_D4 : BTree StP := BL []
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := levelEmpty
noncomputable def s23_G5x0 : List StP := [([w34,w44,w53,w68,w84],[1,2,8,5,3,10,9,4,7,6,12,13,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G5x0_ok : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := rfl
noncomputable def s23_D5 : BTree StP := (BL s23_G5x0)
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_G5x0_ok)
theorem s23_L : LowN true s23_R s23_T 6 := lowSearchT s23_B s23_I5 0 rfl
def s24_T : Nat := 0x0aea0aea0aea0aea
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s24_B s0_B s0_L rfl
theorem s24_L : LowN true s24_R s24_T 4 := lowProjected (k := 3) s24_B s24_slice (by decide)
def s25_T : Nat := 0x00eaeeea00eaeeea
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,9,25)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x000000000f0f0f0f,4,[0,1,3,4]) := mkSlice (w := 0) s25_B s24_B s24_L rfl
theorem s25_L : LowN true s25_R s25_T 5 := lowProjected (k := 4) s25_B s25_slice (by decide)
def s26_T : Nat := 0xfeeefaeafeeefaea
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0x0000000055555555,4,[1,2,3,4]) := mkSlice (w := 0) s26_B s13_B s13_L rfl
theorem s26_L : LowN true s26_R s26_T 5 := lowProjected (k := 4) s26_B s26_slice (by decide)
def s27_T : Nat := 0x02fcfefc02fcfefc
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,10,26)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0x000000000f0f0f0f,5,[0,1,3,4]) := mkSlice (w := 0) s27_B s10_B s10_L rfl
theorem s27_L : LowN true s27_R s27_T 6 := lowProjected (k := 5) s27_B s27_slice (by decide)
def s28_T : Nat := 0x0efe0efe0efe0efe
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_slice : SliceN true s28_R s28_T (0x0000000000003333,3,[0,2,3]) := mkSlice (w := 0) s28_B s0_B s0_L rfl
theorem s28_L : LowN true s28_R s28_T 4 := lowProjected (k := 3) s28_B s28_slice (by decide)
def s29_T : Nat := 0x2acc2acc2acc2acc
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0x000000000000aaaa,4,[1,3,2]) := mkSlice (w := 1) s29_B s9_B s9_L rfl
theorem s29_L : LowN true s29_R s29_T 5 := lowProjected (k := 4) s29_B s29_slice (by decide)
def stop_T : Nat := 0x07ea00eaffeafaea
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,8,24),(5,9,41)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x3333333333333333,7,[0,4,3,2,5]),(0x5555555555555555,7,[1,4,3,2,5]),(0x0c0c0c0c0c0c0c0c,5,[4,0,3,5]),(0xffff0000ffff0000,8,[0,1,2,3,5]),(0x0f0f0f0f0f0f0f0f,6,[4,0,1,3,5]),(0xffffffff00000000,8,[4,0,1,2,3]),(0xcc00cc00cc00cc00,4,[4,0,2,5]),(0xff00ff00ff00ff00,6,[4,0,1,2,5]),(0x0000ffff0000ffff,5,[0,2,1,3,5]),(0x1100110011001100,3,[4,2,5]),(0x00000000ffffffff,5,[0,2,3,4,1]),(0x4444444444444444,5,[4,2,3,5]),(0x0f0f00000f0f0000,5,[0,3,1,5]),(0xcccccccccccccccc,6,[4,0,2,3,5]),(0x0f000f000f000f00,4,[4,0,1,5]),(0x0000000055555555,4,[2,3,4,1]),(0x0000f0f00000f0f0,4,[0,1,3,5]),(0x3300330033003300,4,[4,0,2,5]),(0x0000555500005555,4,[2,1,3,5]),(0x0000505000005050,3,[1,3,5]),(0x0303030303030303,4,[4,0,3,5]),(0x0000303000003030,3,[0,3,5]),(0x0000333300003333,4,[0,2,3,5]),(0x0f0f0f0f00000000,5,[4,0,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s7_B s7_L rfl,mkSlice (w := 0) stop_B s14_B s14_L rfl,mkSlice (w := 2) stop_B s10_B s10_L rfl,mkSlice (w := 16) stop_B s17_B s17_L rfl,mkSlice (w := 0) stop_B s19_B s19_L rfl,mkSlice (w := 32) stop_B s20_B s20_L rfl,mkSlice (w := 10) stop_B s21_B s21_L rfl,mkSlice (w := 8) stop_B s23_B s23_L rfl,mkSlice (w := 0) stop_B s25_B s25_L rfl,mkSlice (w := 8) stop_B s0_B s0_L rfl,mkSlice (w := 0) stop_B s26_B s26_L rfl,mkSlice (w := 2) stop_B s10_B s10_L rfl,mkSlice (w := 16) stop_B s18_B s18_L rfl,mkSlice (w := 2) stop_B s27_B s27_L rfl,mkSlice (w := 8) stop_B s22_B s22_L rfl,mkSlice (w := 0) stop_B s13_B s13_L rfl,mkSlice (w := 4) stop_B s28_B s28_L rfl,mkSlice (w := 8) stop_B s3_B s3_L rfl,mkSlice (w := 0) stop_B s2_B s2_L rfl,mkSlice (w := 4) stop_B s0_B s0_L rfl,mkSlice (w := 0) stop_B s5_B s5_L rfl,mkSlice (w := 4) stop_B s0_B s0_L rfl,mkSlice (w := 0) stop_B s24_B s24_L rfl,mkSlice (w := 32) stop_B s29_B s29_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (3,[(1,2,3),(2,5,1)]))) (RL (0,[(0,1,2),(0,2,4)]))) (RN (RL (1,[(2,1,3),(3,0,3)])) (RL (1,[(1,2,3)])))) (RN (RN (RN (RL (13,[(2,0,2),(1,1,2)])) (RL (3,[(3,1,3),(1,5,0)]))) (RL (13,[(2,0,2)]))) (RN (RL (1,[(2,1,3),(0,3,4)])) (RL (5,[(1,2,4),(0,5,3)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (5,[(3,3,4),(0,0,4),(1,6,3)]))) (RL (3,[(3,2,3),(3,0,2)]))) (RN (RL (0,[(0,2,3),(0,1,2),(0,2,4)])) (RL (3,[])))) (RN (RN (RN (RL (0,[(2,1,3),(1,0,3)])) (RL (5,[(0,2,4)]))) (RL (7,[(2,1,2)]))) (RN (RL (3,[(1,0,2),(0,5,3),(0,6,4)])) (RL (7,[(1,2,3)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (5,[(2,3,4),(3,5,0)]))) (RL (3,[(3,0,2),(3,5,3)]))) (RN (RL (3,[(0,2,3),(1,0,2)])) (RL (5,[(3,1,4),(0,0,4)])))) (RN (RN (RN (RL (3,[(1,0,2),(0,3,4),(1,0,3)])) (RL (5,[(0,0,4),(1,5,3),(3,2,6)]))) (RL (0,[(1,0,2),(0,5,1)]))) (RN (RL (3,[(1,0,2),(0,5,4)])) (RL (3,[(3,1,3)]))))) (RN (RN (RN (RN (RL (5,[(2,0,3),(1,1,4),(1,1,3),(0,7,2)])) (RL (3,[(0,3,4),(1,5,2)]))) (RL (3,[(2,0,2)]))) (RN (RL (3,[(1,0,2)])) (RL (3,[(3,1,2),(3,5,3)])))) (RN (RN (RL (3,[(1,0,2),(0,5,1),(0,5,4)])) (RL (7,[(0,1,2)]))) (RN (RL (5,[(1,1,3),(2,5,4)])) (RL (5,[(0,3,4),(0,0,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[(0,0,2)])) (RL (5,[(1,3,4),(0,5,0)]))) (RL (3,[(1,0,2),(0,3,4),(2,5,6)]))) (RN (RL (3,[(0,3,4),(1,0,2),(0,6,1)])) (RL (0,[(0,1,2),(2,5,3)])))) (RN (RN (RN (RL (5,[(1,1,3),(1,1,4)])) (RL (5,[(0,0,4),(1,5,3),(0,2,6)]))) (RL (3,[(1,0,3),(0,5,4)]))) (RN (RL (1,[(2,1,3),(0,2,4),(3,6,3)])) (RL (3,[(1,1,3)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (5,[(2,0,3),(0,5,4)]))) (RL (13,[(0,0,3)]))) (RN (RL (5,[(1,1,3),(0,0,4),(2,6,3)])) (RL (3,[(1,1,2)])))) (RN (RN (RL (5,[(2,0,3),(1,1,3),(0,6,2)])) (RL (3,[(0,3,4),(3,0,3),(1,6,1)]))) (RN (RL (5,[(0,0,4),(1,1,3),(0,6,4)])) (RL (1,[(0,2,3),(3,5,1)])))))) (RN (RN (RN (RN (RN (RL (0,[(0,1,2)])) (RL (3,[(0,2,3),(1,2,3)]))) (RL (5,[(3,1,3),(3,5,0)]))) (RN (RL (11,[(0,1,3)])) (RL (3,[(3,0,3),(0,3,4),(1,6,0)])))) (RN (RN (RN (RL (1,[(1,0,2),(0,5,3)])) (RL (3,[(0,3,4),(1,5,0)]))) (RL (0,[(1,0,2),(0,5,4)]))) (RN (RL (5,[(0,3,4),(1,5,1)])) (RL (3,[(0,2,3),(1,5,0),(0,6,4)]))))) (RN (RN (RN (RN (RL (7,[(1,1,3)])) (RL (5,[(0,0,4),(1,5,1)]))) (RL (7,[(2,0,3)]))) (RN (RL (3,[(2,0,3),(1,0,2)])) (RL (3,[(3,1,2)])))) (RN (RN (RL (13,[])) (RL (1,[(2,0,2),(0,2,4)]))) (RN (RL (3,[(1,0,2),(3,5,3)])) (RL (3,[(0,3,4),(2,5,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (5,[(2,0,3),(1,3,4)]))) (RL (3,[(1,0,2),(0,3,4)]))) (RN (RL (3,[(1,0,2),(2,5,1),(0,5,4)])) (RL (5,[(3,1,4)])))) (RN (RN (RN (RL (5,[(2,1,4),(2,0,3),(1,1,3)])) (RL (5,[(0,0,4),(0,5,3)]))) (RL (5,[(2,1,4),(2,0,3)]))) (RN (RL (1,[(2,1,3),(0,2,4)])) (RL (5,[(1,2,4),(2,5,3)]))))) (RN (RN (RN (RN (RL (1,[(0,2,4)])) (RL (5,[(2,0,3),(2,5,1)]))) (RL (3,[(0,0,2),(0,3,4)]))) (RN (RL (1,[(2,2,3)])) (RL (3,[(1,1,2),(0,5,3)])))) (RN (RN (RN (RL (5,[(1,1,3),(0,5,2),(2,0,3),(3,7,4)])) (RL (3,[(0,3,4),(3,5,2)]))) (RL (0,[(3,0,2),(0,2,4)]))) (RN (RL (5,[(1,1,3),(0,5,4)])) (RL (5,[(0,3,4),(1,5,2)])))))) (RN (RN (RN (RN (RN (RL (3,[(1,0,1)])) (RL (3,[(2,2,3),(3,5,4)]))) (RL (3,[(3,0,2)]))) (RN (RL (5,[(0,3,4),(1,1,3)])) (RL (0,[(0,1,2),(1,5,3)])))) (RN (RN (RN (RL (1,[(0,0,3)])) (RL (5,[(0,0,4),(1,1,4)]))) (RL (5,[(1,1,4),(0,5,0),(1,3,6)]))) (RN (RL (0,[(2,1,3),(0,2,4)])) (RL (5,[(3,2,4),(0,0,4)]))))) (RN (RN (RN (RN (RL (5,[(1,1,4),(1,1,3),(0,6,2)])) (RL (3,[(0,3,4),(0,5,2)]))) (RL (3,[(0,2,3)]))) (RN (RL (2,[(3,0,2)])) (RL (3,[(3,1,2),(0,3,4)])))) (RN (RN (RL (3,[(0,3,4),(1,0,2),(2,6,1)])) (RL (5,[(3,1,4),(3,5,2)]))) (RN (RL (5,[])) (RL (5,[(0,3,4),(0,0,4),(1,6,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[(1,0,1),(0,5,3)])) (RL (3,[(2,2,3),(1,5,0)]))) (RL (3,[(1,2,3)]))) (RN (RL (1,[(3,2,3)])) (RL (5,[(2,0,3),(3,1,4)])))) (RN (RN (RN (RL (11,[(0,2,3)])) (RL (3,[(0,3,4),(1,2,3),(0,6,1)]))) (RL (0,[(0,2,4),(1,0,2)]))) (RN (RL (3,[(0,2,3),(1,5,0)])) (RL (5,[(1,2,4)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (1,[(2,1,3),(3,5,2)]))) (RL (5,[(2,1,4),(3,5,3)]))) (RN (RL (0,[(2,2,3)])) (RL (5,[(1,2,3),(0,0,4)])))) (RN (RN (RL (17,[])) (RL (20,[]))) (RN (RL (3,[(0,3,4),(0,2,3),(1,6,0)])) (RL (3,[(0,2,3),(0,3,4)])))))) (RN (RN (RN (RN (RN (RL (2,[(0,0,2)])) (RL (5,[(0,0,4),(2,5,3)]))) (RL (13,[(3,1,2)]))) (RN (RL (0,[(0,2,3),(0,1,2)])) (RL (3,[(0,3,4),(2,5,0)])))) (RN (RN (RN (RL (1,[(0,3,4),(1,0,2),(0,6,3)])) (RL (3,[(0,3,4),(1,5,1)]))) (RL (3,[(3,0,3),(1,5,1)]))) (RN (RL (3,[(1,0,2),(0,5,3)])) (RL (5,[(0,3,4)]))))) (RN (RN (RN (RN (RL (7,[(2,0,3),(1,1,3)])) (RL (3,[(0,0,3),(0,3,4)]))) (RL (0,[(1,0,2),(2,5,3)]))) (RN (RL (5,[(2,0,3),(1,1,3)])) (RL (5,[(1,3,4),(2,5,2)])))) (RN (RN (RL (5,[(1,1,3),(2,5,2)])) (RL (22,[]))) (RN (RL (3,[(1,0,2),(0,5,4),(3,6,3)])) (RL (5,[(1,3,4),(2,5,1)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (3,[(1,2,3),(0,5,4)]))) (RL (0,[(0,2,4),(1,5,0)]))) (RN (RL (5,[(2,0,3),(1,1,3),(2,6,2)])) (RL (5,[(3,1,4),(1,5,3)])))) (RN (RN (RN (RL (5,[(2,0,3),(1,1,3),(1,1,4)])) (RL (5,[(0,0,4),(2,5,2)]))) (RL (3,[(0,3,4),(1,0,3)]))) (RN (RL (12,[(0,1,3)])) (RL (3,[(1,1,3),(2,5,2)]))))) (RN (RN (RN (RN (RL (0,[(0,2,4)])) (RL (5,[(3,3,4)]))) (RL (5,[(3,3,4),(3,1,3)]))) (RN (RL (0,[(0,2,3),(0,2,4)])) (RL (3,[(2,2,3)])))) (RN (RN (RN (RL (5,[(1,1,3),(0,5,2),(2,0,3),(3,7,4),(1,6,8)])) (RL (3,[(0,3,4),(2,5,1)]))) (RL (5,[(0,0,4),(3,1,4),(1,6,2)]))) (RN (RL (5,[(1,1,3),(3,5,4)])) (RL (5,[(0,0,4),(0,3,4),(1,6,2)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (23,[]))) (RL (5,[(3,1,3),(3,5,4)]))) (RN (RL (5,[(1,1,3),(0,3,4),(3,6,0)])) (RL (0,[(0,1,2),(1,5,0)])))) (RN (RN (RN (RL (5,[(2,1,4),(1,1,3)])) (RL (1,[(0,1,2),(0,2,4)]))) (RL (7,[(1,0,3)]))) (RN (RL (4,[(0,3,4)])) (RL (5,[(3,2,4)]))))) (RN (RN (RN (RN (RL (0,[(0,2,3),(1,5,0)])) (RL (5,[(2,0,3),(0,1,4)]))) (RL (3,[(1,2,3),(1,5,0)]))) (RN (RL (1,[(2,1,3)])) (RL (5,[(3,2,3),(3,5,4)])))) (RN (RN (RL (3,[(1,0,2),(0,5,1)])) (RL (21,[]))) (RN (RL (3,[(3,2,3),(1,5,0)])) (RL (3,[(3,2,3),(1,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,2,3),(0,5,4)]))) (RL (3,[(0,3,4)]))) (RN (RL (0,[(0,2,3)])) (RL (0,[(2,1,3),(3,5,2)])))) (RN (RN (RN (RL (4,[(0,1,4)])) (RL (3,[(1,2,3),(0,5,1)]))) (RL (5,[(1,1,4)]))) (RN (RL (0,[(2,1,3)])) (RL (3,[(1,1,3),(0,5,4)]))))) (RN (RN (RN (RN (RL (0,[(1,0,3)])) (RL (5,[(2,0,3),(2,5,4)]))) (RL (19,[]))) (RN (RL (5,[(3,3,4),(1,1,3)])) (RL (5,[(1,2,3)])))) (RN (RN (RL (5,[(1,1,3),(0,5,2)])) (RL (3,[(3,0,3),(3,5,1)]))) (RN (RL (5,[(0,0,4)])) (RL (5,[(0,3,4),(3,5,0)])))))) (RN (RN (RN (RN (RN (RL (1,[(0,1,2)])) (RL (5,[(0,0,4),(2,5,3),(1,5,3)]))) (RL (5,[(3,1,3)]))) (RN (RL (11,[(0,0,2)])) (RL (5,[(2,3,4)])))) (RN (RN (RN (RL (16,[])) (RL (5,[(0,1,4)]))) (RL (1,[(1,0,2)]))) (RN (RL (1,[(0,2,3)])) (RL (5,[(0,0,4),(0,3,4),(1,6,1)]))))) (RN (RN (RN (RN (RL (3,[(1,0,2),(1,0,3)])) (RL (5,[(0,0,4),(2,5,1)]))) (RL (5,[(1,1,4),(2,5,3)]))) (RN (RL (5,[(2,0,3),(1,1,3),(2,6,4)])) (RL (5,[(3,2,3)])))) (RN (RN (RL (1,[(3,0,3),(0,2,4)])) (RL (3,[(3,0,3)]))) (RN (RL (13,[(0,3,4)])) (RL (0,[(1,2,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (3,[(0,0,3)])) (RL (0,[(1,2,3),(0,5,1)]))) (RL (1,[(0,2,4),(3,5,3)]))) (RN (RL (2,[(0,1,3)])) (RL (0,[(0,2,3),(3,5,1)])))) (RN (RN (RN (RL (14,[])) (RL (5,[(0,0,4),(1,5,3)]))) (RL (5,[(2,0,3),(1,1,4)]))) (RN (RL (5,[(1,1,3),(2,5,4),(0,0,4),(2,7,3)])) (RL (5,[(1,2,4),(0,5,0)]))))) (RN (RN (RN (RN (RL (2,[(0,2,3)])) (RL (3,[(2,0,2),(0,3,4)]))) (RL (5,[(2,0,3),(3,1,3)]))) (RN (RL (18,[])) (RL (5,[(1,2,3),(0,5,4)])))) (RN (RN (RN (RL (1,[(2,1,3),(0,0,3)])) (RL (5,[(1,3,4),(0,5,2)]))) (RL (5,[(3,1,4),(1,5,2)]))) (RN (RL (1,[(0,2,3),(0,1,2)])) (RL (3,[(0,3,4),(0,2,3),(1,6,1)])))))) (RN (RN (RN (RN (RN (RL (5,[(1,1,2)])) (RL (5,[(3,3,4),(1,5,1)]))) (RL (3,[(3,0,2),(0,3,4)]))) (RN (RL (1,[(0,3,4)])) (RL (4,[(0,0,3),(0,3,4)])))) (RN (RN (RN (RL (3,[(1,0,2),(2,5,1)])) (RL (5,[(0,1,4),(0,0,4)]))) (RL (5,[(1,1,4),(0,5,0)]))) (RN (RL (5,[(1,1,3)])) (RL (3,[(3,1,3),(0,3,4)]))))) (RN (RN (RN (RN (RL (4,[(2,1,2)])) (RL (5,[(2,0,3),(0,3,4)]))) (RL (1,[(0,1,2),(2,5,3)]))) (RN (RL (5,[(1,1,3),(2,0,3),(3,6,4)])) (RL (5,[(3,2,3),(3,5,0)])))) (RN (RN (RL (1,[(3,0,3)])) (RL (5,[(1,1,4),(3,1,4),(3,6,2)]))) (RN (RL (3,[(1,0,2),(3,5,3),(3,6,4)])) (RL (13,[(0,0,3),(0,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (5,[(1,1,2),(0,5,4)])) (RL (5,[(2,3,4),(1,5,1)]))) (RL (3,[(3,2,3)]))) (RN (RL (3,[(3,2,3),(1,0,2)])) (RL (5,[(2,3,4),(2,0,3)])))) (RN (RN (RN (RL (15,[])) (RL (3,[(0,3,4),(1,2,3),(2,6,1)]))) (RL (5,[(2,1,4)]))) (RN (RL (5,[(2,0,3)])) (RL (3,[(0,1,3)]))))) (RN (RN (RN (RN (RL (0,[(2,1,3),(0,2,3),(1,6,0)])) (RL (5,[(2,0,3),(3,5,4)]))) (RL (0,[(1,0,2)]))) (RN (RL (0,[(2,2,3),(0,2,4)])) (RL (3,[(1,1,2),(0,3,4)])))) (RN (RN (RL (0,[(1,0,3),(0,5,4)])) (RL (3,[(3,0,3),(3,5,1),(0,3,4)]))) (RN (RL (3,[(1,0,2),(2,5,3)])) (RL (3,[(3,2,3),(0,3,4)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (3,[(0,3,4),(1,2,3)]))) (RL (4,[(0,0,3)]))) (RN (RL (11,[(0,0,2),(0,2,3)])) (RL (3,[(3,0,3),(0,3,4),(1,0,3)])))) (RN (RN (RN (RL (5,[(0,3,4),(1,1,3),(0,6,2)])) (RL (5,[(3,2,4),(1,5,1)]))) (RL (2,[(0,2,3),(0,0,2)]))) (RN (RL (1,[(0,2,4),(0,5,3)])) (RL (3,[(0,2,3),(1,5,1)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (5,[(0,0,4),(1,5,2)]))) (RL (3,[(1,0,3)]))) (RN (RL (12,[(0,0,3)])) (RL (3,[(1,1,3),(0,5,2)])))) (RN (RN (RL (12,[(2,0,2)])) (RL (3,[(3,0,3),(0,3,4)]))) (RN (RL (5,[(1,1,3),(0,0,4)])) (RL (5,[(1,3,4)]))))))))))
def stop_t : Tabs := (308,203,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (6,4)) (RL (6,16))) (RN (RL (37,36)) (RL (33,59)))) (RN (RN (RL (56,40)) (RL (56,43))) (RL (9,40)))) (RN (RN (RN (RL (57,61)) (RL (3,16))) (RL (58,60))) (RN (RN (RL (25,41)) (RL (14,0))) (RL (57,8))))) (RN (RN (RN (RN (RL (9,41)) (RL (17,20))) (RN (RL (24,59)) (RL (56,42)))) (RN (RN (RL (24,10)) (RL (7,59))) (RL (14,40)))) (RN (RN (RN (RL (24,18)) (RL (19,0))) (RL (9,4))) (RN (RN (RL (24,40)) (RL (25,0))) (RL (33,4)))))) (RN (RN (RN (RN (RN (RL (12,4)) (RL (11,10))) (RN (RL (6,36)) (RL (38,4)))) (RN (RN (RL (9,0)) (RL (58,42))) (RL (24,44)))) (RN (RN (RN (RL (6,18)) (RL (7,41))) (RL (22,4))) (RN (RN (RL (6,46)) (RL (21,45))) (RL (6,8))))) (RN (RN (RN (RN (RL (1,41)) (RL (33,45))) (RL (13,44))) (RN (RN (RL (17,16)) (RL (12,36))) (RL (24,41)))) (RN (RN (RN (RL (56,60)) (RL (33,8))) (RL (58,46))) (RN (RN (RL (11,41)) (RL (26,0))) (RL (57,40))))))) (RN (RN (RN (RN (RN (RN (RL (57,59)) (RL (6,42))) (RN (RL (3,8)) (RL (37,61)))) (RN (RN (RL (35,59)) (RL (56,46))) (RL (14,10)))) (RN (RN (RN (RL (24,0)) (RL (5,44))) (RL (17,4))) (RN (RN (RL (12,41)) (RL (19,16))) (RL (1,20))))) (RN (RN (RN (RN (RL (12,8)) (RL (28,8))) (RN (RL (56,59)) (RL (58,40)))) (RN (RN (RL (11,43)) (RL (9,47))) (RL (14,46)))) (RN (RN (RN (RL (1,16)) (RL (24,62))) (RL (38,46))) (RN (RN (RL (6,10)) (RL (25,43))) (RL (37,4)))))) (RN (RN (RN (RN (RN (RL (12,44)) (RL (13,45))) (RN (RL (56,41)) (RL (38,36)))) (RN (RN (RL (12,40)) (RL (1,40))) (RL (5,8)))) (RN (RN (RN (RL (26,10)) (RL (9,59))) (RL (57,44))) (RN (RN (RL (17,41)) (RL (24,42))) (RL (14,8))))) (RN (RN (RN (RN (RL (27,59)) (RL (58,44))) (RL (26,2))) (RN (RN (RL (57,45)) (RL (12,60))) (RL (38,2)))) (RN (RN (RN (RL (35,43)) (RL (38,44))) (RL (6,43))) (RN (RN (RL (26,8)) (RL (26,62))) (RL (1,45)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (24,8)) (RL (6,34))) (RN (RL (38,34)) (RL (35,34)))) (RN (RN (RL (3,59)) (RL (56,45))) (RL (13,40)))) (RN (RN (RN (RL (58,59)) (RL (5,36))) (RL (9,44))) (RN (RN (RL (3,41)) (RL (14,42))) (RL (57,43))))) (RN (RN (RN (RN (RL (1,4)) (RL (21,4))) (RN (RL (28,4)) (RL (56,48)))) (RN (RN (RL (11,59)) (RL (9,10))) (RL (14,44)))) (RN (RN (RN (RL (1,2)) (RL (22,0))) (RL (9,45))) (RN (RN (RL (5,45)) (RL (25,8))) (RL (33,44)))))) (RN (RN (RN (RN (RN (RL (1,0)) (RL (12,45))) (RN (RL (56,16)) (RL (38,32)))) (RN (RN (RL (12,0)) (RL (1,32))) (RL (3,43)))) (RN (RN (RN (RL (1,8)) (RL (7,45))) (RL (28,20))) (RN (RN (RL (17,0)) (RL (22,20))) (RL (13,41))))) (RN (RN (RN (RN (RL (24,16)) (RL (37,44))) (RL (24,60))) (RN (RN (RL (37,45)) (RL (12,46))) (RL (33,0)))) (RN (RN (RN (RL (3,2)) (RL (35,47))) (RL (1,44))) (RN (RN (RL (22,2)) (RL (26,16))) (RL (1,36))))))) (RN (RN (RN (RN (RN (RN (RL (6,2)) (RL (6,44))) (RN (RL (11,8)) (RL (38,0)))) (RN (RN (RL (57,60)) (RL (57,16))) (RL (21,20)))) (RN (RN (RN (RL (9,8)) (RL (6,32))) (RL (19,59))) (RN (RN (RL (24,4)) (RL (19,18))) (RL (5,20))))) (RN (RN (RN (RN (RL (5,4)) (RL (28,44))) (RL (3,0))) (RN (RN (RL (26,59)) (RL (12,2))) (RL (22,18)))) (RN (RN (RN (RL (6,0)) (RL (26,60))) (RL (51,59))) (RN (RN (RL (33,32)) (RL (25,59))) (RL (37,41)))))) (RN (RN (RN (RN (RN (RL (57,41)) (RL (15,59))) (RN (RL (24,2)) (RL (49,41)))) (RN (RN (RL (5,41)) (RL (3,32))) (RL (12,20)))) (RN (RN (RN (RL (26,18)) (RL (12,10))) (RL (58,62))) (RN (RN (RL (9,43)) (RL (24,61))) (RL (28,60))))) (RN (RN (RN (RN (RL (33,41)) (RL (1,43))) (RL (33,36))) (RN (RN (RL (6,20)) (RL (13,4))) (RL (56,62)))) (RN (RN (RN (RL (56,44)) (RL (56,8))) (RL (6,47))) (RN (RN (RL (35,41)) (RL (33,43))) (RL (5,0))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0 : List StP := [([w6,w17,w40,w76],[22,1,73,2,10,34,95,83])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G3x0_ok : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
noncomputable def stop_D3 : BTree StP := (BL stop_G3x0)
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_G3x0_ok)
noncomputable def stop_G4x0 : List StP := [([w6,w40,w53,w76,w84],[22,73,1,14,12,2,94,103,34,101,0]),([w34,0xf8c8ffc8f8c8ffc8,w62,w68,w85],[8,64,19,2,9,10,6,51,11,253]),([w6,w34,w44,w48,w66],[4,10,19,5,44,1,13,38,34,36,156,72,101]),([w44,w53,w56,w59,w66],[3,1,4,19,8,13,6,40,10,52,53]),([w0,w44,w53,w59,w66],[19,3,4,1,13,53,144,94,6,34,78,52,109])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_G4x1 : List StP := [([w17,w40,w62,w67,w76],[2,1,22,3,13,10,14,71,55,67,95,0]),([w17,w20,w62,w67,w76],[8,2,10,14,13,1,22,50,67,73,95]),([w17,w44,w56,w62,w76],[1,2,22,10,13,4,41,55,21,83,50,25,44,95])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x1_ok : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
noncomputable def stop_G4x2 : List StP := [([w6,w17,w44,w62,w76],[10,1,2,14,13,34,50,22,41,109,113,73,25,0]),([w6,w17,w34,w40,w68],[9,2,1,3,10,5,42,11,13,109,19,0]),([w6,w17,w20,w34,w68],[28,2,1,9,10,73,5,14,129,101]),([w6,w18,w34,w44,w68],[4,10,44,1,5,9,21,62,48,85,104,19,25]),([w6,w12,w34,w44,w68],[4,10,44,1,3,9,42,2,19]),([w6,w34,w44,w49,w68],[4,9,10,1,44,2,113,63,72,19,5]),([w6,0x0fff00fafffffafa,w34,w44,w68],[10,1,5,44,2,21,4,151,42,113,63,25,303])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x2_ok : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := rfl
noncomputable def stop_D4 : BTree StP := (BN (BL stop_G4x0) (BN (BL stop_G4x1) (BL stop_G4x2)))
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LL stop_B stop_W stop_I3 stop_G4x0_ok) (LN (LL stop_B stop_W stop_I3 stop_G4x1_ok) (LL stop_B stop_W stop_I3 stop_G4x2_ok)))
noncomputable def stop_G5x0 : List StP := [([w40,w53,w62,w67,w76,w84],[2,3,1,13,14,12,22,67,103,40,94,87,71,53,55,0]),([w20,w53,w62,w67,w76,w84],[2,3,1,13,14,12,67,22,28,40,94,87,73,161,53,55,0]),([w44,w53,w56,w62,w76,w84],[3,2,1,14,12,8,13,22,67,40,94,103,87,44,53,0]),([w6,w44,w53,w62,w76,w84],[12,3,14,1,2,13,94,40,22,34,73,78,87,109,113,0]),([w34,w40,w53,w56,w68,w84],[6,3,1,11,2,9,14,7,5,10,22,27,47,13,49]),([w8,w34,w40,w53,w68,w84],[6,1,11,2,3,20,9,13,56,7,5,49,10,27,127,47,34]),([w6,w34,w40,w53,w68,w84],[7,12,1,3,5,2,14,9,42,10,184,116,101,0]),([w20,w34,w53,w56,w68,w84],[76,28,1,9,5,14,12,7,11,61,85,48,67,145,153,129,154,13,49,42]),([w8,w20,w34,w53,w68,w84],[1,76,28,9,13,68,12,56,90,5,42,49,11,50,85,48,145,153,40,129,154,55,34]),([w6,w20,w34,w53,w68,w84],[9,1,5,2,12,73,14,155,61,7,42,78,85,0]),([w6,w34,w44,w48,w68,w84],[4,10,1,2,44,78,9,14,90,21,36,156,25,48,5,0]),([w6,w14,w34,w44,w68,w84],[4,10,44,1,3,2,9,21,78,14,5,74,0]),([w44,w53,w56,w59,w68,w84],[3,1,4,6,14,9,51,10,59,21,62,44,13,49,42,22,27,54,19,0]),([w8,w34,w44,w53,w57,w84],[6,7,1,4,13,3,9,53,56,5,42,19,10,27,54,21,62,55,34]),([w5,w8,w34,w44,w53,w84],[12,1,11,2,20,53,9,13,5,34,56,38,19,170,116,119,48,47]),([w8,w34,0xcdcccdccffccffcc,w53,w68,w84],[6,4,20,3,1,56,13,9,171,25,151,187,10,27,54,40,21,62,55,34]),([w8,w34,0xc8ccc8cc00cc00cc,w53,w68,w84],[6,4,11,13,1,20,9,56,5,175,49,26,10,27,54,50,48,85,21,62,55,34]),([w7,w34,w46,w53,w67,w84],[13,8,6,132,3,1,25,4,67,14,117,72,10,54,21,34,383]),([w30,w46,w53,w67,w75,w84],[4,8,13,6,75,3,1,25,5,117,72,40,10,21,96,34,54]),([w30,w33,w53,w67,w75,w84],[4,5,1,6,13,11,25,22,104,19,50,26,48,85,40,10,21,62,96,55,34,27,54,391]),([w30,w44,w53,w59,w67,w84],[1,14,4,6,7,8,3,13,25,59,22,19,10,21,96,54,34]),([w7,w44,w53,w59,w67,w84],[1,13,8,3,6,14,4,25,59,22,19,10,40,21,53,54,34,312]),([w8,w44,w53,w59,w68,w84],[1,4,6,3,9,13,20,56,82,14,42,49,10,40,21,62,27,54,55,34]),([w0,w44,w53,w59,w68,w84],[1,4,2,14,3,9,36,44,56,82,6,42,53,113,312,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w34,w40,w48,w61,w68,w84],[6,3,7,2,28,11,14,16,9,36,27,38,47,49,250]),([w44,w53,w57,w59,w66,w85],[3,1,4,19,9,8,16,6,124,10,52,130,37,110,0]),([w30,w44,w53,w66,w67,w73],[1,5,18,4,29,13,8,6,114,50,26,34,2,96]),([w34,w41,w53,w67,w68,w78],[6,3,1,7,9,5,12,22,63,52,32,11,13,19,498])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w34,w44,w48,w62,w66,w67],[3,8,13,10,5,19,1,7,4,36,6,38,47,283,284,0]),([w34,w44,w53,w56,w66,w68],[6,11,1,3,9,8,7,2,4,10,22,37,47,13,19]),([w34,w44,w53,w57,w66,w67],[6,8,7,3,1,4,19,5,9,10,38,52,13,322]),([w8,w34,w44,w53,w66,w68],[6,1,4,9,8,11,20,2,56,5,26,10,41,50,13,47,34]),([w6,w34,w44,w53,w66,w68],[7,12,44,1,3,78,2,5,9,42,13,19,0]),([w34,w46,w53,w66,w67],[12,8,132,1,3,72,75,4,17,15,379]),([w44,w53,w59,w66,w67],[3,1,36,4,6,19,13,18,8,15,79,12,147,407,0]),([w34,w44,w53,w59,w66,w67],[1,3,4,17,19,8,7,13,6,5,53]),([w34,w53,w64,w66,w67],[8,13,6,4,81,1,3,19,12,18,132,15,283,407])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([0x0ff000f00ff000f0,w34,w44,w68,w78,w85],[6,1,52,9,16,12,7,32,143,4,136,26,64,11,119,69])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w34,w44,w53,w56,w57,w66],[6,8,3,1,4,19,9,7,5,10,38,52,13,0]),([w34,w46,w53,w63,w68,w84],[6,7,3,1,4,25,16,9,10,27,54,117,21,62,49,42]),([w30,w34,w38,w44,w53,w67],[1,4,7,5,6,13,11,22,104,19,25,27,54,26,10,48,85,21,62,55,34,50]),([w30,w44,w53,w66,w67,w75],[1,5,18,4,2,33,13,6,11,41,50,26,32,40,10,96]),([w44,w53,w59,w63,w68,w84],[3,1,4,6,9,14,16,10,130,59,21,62,44,27,54,49,42]),([w44,w53,w58,w59,w66,w68],[3,1,4,9,6,2,16,8,51,10,87,59,44,37,19,0]),([w34,w44,w53,w58,w66,w68],[6,9,11,1,8,5,7,2,4,26,10,22,61,41,64,47,13,19]),([w34,w44,w48,w66,w67,w80],[6,19,1,5,131,4,40,26,36,71,10,81,72,32,39,38,140,52,13,284])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_G5x5 : List StP := [([w34,w41,w48,w68,w78,w85],[6,7,3,9,16,52,1,32,87,10,128,143,28,5,11]),([w12,w34,w44,w67,w68,w78],[6,1,3,11,9,4,32,7,162,136,52,2,22,37,10,13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x5_ok : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
noncomputable def stop_G5x6 : List StP := [([w30,w34,w44,w53,w67,w78],[1,7,13,5,6,12,32,8,22,52,19,26,163,50,63,4,379]),([w22,w34,w53,w67,w68,w78],[6,1,3,32,7,9,5,12,2,22,52,28,13,189,499]),([w13,w34,w44,w67,w68,w78],[6,1,4,33,3,162,32,9,77,7,22,37,10,58,454])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x6_ok : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
noncomputable def stop_G5x7 : List StP := [([w30,w34,w44,w49,w53,w67],[1,2,11,7,34,4,8,6,20,72,19,26,10,63])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x7_ok : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
noncomputable def stop_G5x8 : List StP := [([w17,w44,w62,w67,w76],[1,2,22,3,18,10,24,13,8,84,23,4,95,234,238,0]),([w8,w17,w34,w44,w62,w68],[1,8,9,13,2,3,4,11,10,82,56,5,34,6,95]),([w6,w17,w34,w44,w62,w68],[2,1,5,3,14,10,8,9,42,51,4,44,0]),([w6,w17,w34,w44,w67,w68],[2,10,18,1,3,4,11,21,9,57,160,5,19,70]),([w8,w17,w34,w44,w53,w68],[6,1,9,13,4,2,11,20,49,56,5,27,41,21,34,26,10,50]),([w6,w17,w34,w44,w53,w68],[9,1,3,5,12,44,14,7,42,2,101]),([w3,w17,w30,w34,w44,w67],[1,6,5,2,13,4,11,21,10,40,19,27,41,55,22,25,26,164,50,403]),([0x05000000ff00ff00,w17,w34,w44,w53,w68],[6,1,9,13,4,2,11,20,57,56,5,27,41,21,34,26,10,50])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x8_ok : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
noncomputable def stop_G5x9 : List StP := [([w34,w44,w48,w66,w67,w78],[6,1,7,18,5,15,3,13,36,81,28,32,52,38,19,284])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x9_ok : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
noncomputable def stop_G5x10 : List StP := [([w17,w40,w62,w68,w76,w85],[2,9,1,20,3,16,10,71,35,83,57,28,22,89,121,227,228,0]),([w17,w20,w62,w68,w76,w85],[8,1,3,68,16,10,2,28,35,83,20,148,73,89,13,126,121,0]),([w17,w44,w57,w62,w76,w85],[1,2,9,22,10,16,4,41,200,21,83,57,64,25,69,20,89,157,121,0]),([w34,w40,w49,w62,w68,w85],[9,10,3,8,35,19,2,1,6,51,28,5,11,254,0]),([w17,w34,w40,w57,w68,w85],[6,28,3,2,9,11,14,27,32,57,22,51,38,70,249,227,256]),([w20,w34,w49,w62,w68,w85],[3,10,8,2,35,19,1,28,11,76,126,51,5,148,196]),([w6,w17,w34,w44,w68],[4,2,44,10,3,1,14,15,5,9,8,23,24,304,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x10_ok : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
noncomputable def stop_G5x11 : List StP := [([w12,w34,w44,w62,w67,w68],[1,3,11,10,8,2,4,9,19,6,51,89,13,234,0]),([w17,w34,w44,w62,w68,w70],[8,1,5,9,2,3,4,10,11,19,6,51,13,234,297]),([w12,w30,w34,w44,w53,w67],[1,7,5,6,2,4,8,13,11,41,32,22,26,10,50,379]),([w12,w34,w44,w67,w68,w80],[6,1,3,11,2,33,4,71,19,98,39,22,37,10,40,9]),([w17,w34,w44,w53,w68,0xff05ff0005050000],[6,1,5,9,14,57,7,11,109,183,101,42,26,10,22,28,25,61])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x11_ok : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := rfl
noncomputable def stop_G5x12 : List StP := [([w17,w44,w61,w62,w68,w76],[1,2,3,4,9,20,16,10,49,21,35,83,44,121,89,0]),([w34,w44,w49,w61,w62,w68],[3,10,8,35,19,2,1,126,51,6,63,11,28,5,111])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x12_ok : K true stop_T stop_t 4 stop_D4 stop_G5x12 = true := rfl
noncomputable def stop_G5x13 : List StP := [([w34,w44,w49,w62,w67,w68],[3,10,11,8,1,2,4,9,6,51,19,63,5,34,234,0]),([w34,w44,w49,w67,w68,w80],[6,1,2,11,4,20,39,26,98,10,63,105,72,19,33,5,169,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x13_ok : K true stop_T stop_t 4 stop_D4 stop_G5x13 = true := rfl
noncomputable def stop_G5x14 : List StP := [([w17,w34,w40,w62,w67,w68],[8,10,1,3,11,2,5,9,14,6,51,28,13,0]),([w17,w20,w34,w62,w67,w68],[8,2,5,9,1,3,10,28,19,11,76,51,177,13,0]),([w18,w34,w44,w62,w67,w68],[1,3,4,10,9,5,11,115,83,21,62,57,42,104,19,6,51,13,234,0]),([w17,w34,w44,w56,w62,w68],[8,1,3,2,5,10,4,11,9,19,51,6,13,297,0]),([w17,w44,w62,w67,w68,w75],[1,2,4,3,18,33,5,19,11,13,51,10,244]),([w17,w34,w44,w67,w68,w83],[1,2,3,10,18,4,11,49,9,5,19,21,6,13,297]),([w17,w34,w44,w53,w56,w68],[6,1,2,11,9,5,7,4,27,41,21,49,19,26,10,22,61,25,13]),([w17,w34,w44,w67,w68,w72],[6,18,1,2,33,5,11,4,41,19,105,39,25,131,9]),([w17,w34,w44,w67,w76,w80],[1,2,22,18,33,5,11,4,41,19,39,6,149,25,131,13]),([w17,w34,w44,w68,w74,w82],[6,1,2,5,33,39,11,4,27,41,19,26,22,98,10,25,105,40,9]),([w17,w30,w34,w46,w53,w67],[13,7,8,2,4,6,3,21,67,5,117,172,76,10,28]),([w17,w30,w33,w34,w53,w67],[13,2,4,1,7,6,11,5,19,114,27,21,55,25,22,26,50,10]),([w18,w30,w34,w44,w53,w67],[1,4,13,5,6,7,11,104,19,27,54,48,85,21,62,55,34,22,25,26,10,50]),([w17,w30,w44,w53,w67,w75],[5,18,1,2,4,13,6,41,21,55,27,11,50,26,40,10,96]),([w17,w30,w34,w44,w67,w80],[2,1,5,6,33,39,4,40,11,19,27,41,22,25,26,10,149,13]),([w18,w34,w44,w67,w68,w80],[6,1,33,5,4,39,11,27,48,136,19,62,26,98,22,10,105,25,40,9]),([w17,w34,w44,w53,0xfa00ff0000000000,w68],[6,1,2,11,9,5,7,4,27,41,21,57,19,26,10,22,61,25,13]),([w17,w34,w44,w54,w67,w68],[6,1,2,4,9,5,39,11,27,41,21,49,19,26,10,22,61,25,13]),([w17,w31,w34,w44,w67,w68],[2,1,4,6,9,5,11,39,21,27,41,49,19,10,26,22,61,25,13]),([w17,w34,w42,w67,w68,w80],[6,2,1,3,33,5,14,27,98,39,22,10,128,28,40,9]),([w17,w23,w34,w67,w68,w80],[33,6,1,2,5,14,12,39,27,105,11,98,22,40,56]),([w17,w34,w35,w44,w67,w68],[8,1,3,4,10,2,5,9,11,19,6,51,13,239,297])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x14_ok : K true stop_T stop_t 4 stop_D4 stop_G5x14 = true := rfl
noncomputable def stop_G5x15 : List StP := [([w6,w34,w44,w53,w68,w69],[12,44,1,5,78,14,7,2,61,9,42,155,25,41,304]),([w34,w44,w53,w67,w68,w69],[6,2,11,1,7,5,4,9,26,10,22,27,61,25,41,21,13,57,19]),([w30,w34,w44,w53,w67,w71],[1,4,7,2,13,5,6,11,22,25,19,26,10,27,50,41,21,55])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x15_ok : K true stop_T stop_t 4 stop_D4 stop_G5x15 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G5x0) (BL [])) (BL stop_G5x1)) (BN (BN (BL stop_G5x2) (BL stop_G5x3)) (BL stop_G5x4))) (BL [])) (BL stop_G5x5)) (BN (BN (BN (BL stop_G5x6) (BN (BN (BL stop_G5x7) (BL stop_G5x8)) (BL stop_G5x9))) (BL [])) (BN (BN (BN (BL stop_G5x10) (BL stop_G5x11)) (BN (BL stop_G5x12) (BN (BL stop_G5x13) (BL stop_G5x14)))) (BL stop_G5x15))))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) levelEmpty) (LL stop_B stop_W stop_I4 stop_G5x1_ok)) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x2_ok) (LL stop_B stop_W stop_I4 stop_G5x3_ok)) (LL stop_B stop_W stop_I4 stop_G5x4_ok))) levelEmpty) (LL stop_B stop_W stop_I4 stop_G5x5_ok)) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x6_ok) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x7_ok) (LL stop_B stop_W stop_I4 stop_G5x8_ok)) (LL stop_B stop_W stop_I4 stop_G5x9_ok))) levelEmpty) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x10_ok) (LL stop_B stop_W stop_I4 stop_G5x11_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x12_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x13_ok) (LL stop_B stop_W stop_I4 stop_G5x14_ok)))) (LL stop_B stop_W stop_I4 stop_G5x15_ok))))
noncomputable def stop_G6x0 : List StP := [([w44,w53,w62,w67,w76,w84],[3,2,1,22,36,13,12,24,18,8,84,23,103,147,53,239,242,243,244,245,0]),([w34,w40,w53,w62,w67,w68,w84],[2,3,1,9,5,14,8,7,12,17,10,6,11,13,262,0]),([w20,w34,w53,w66,w68,w85],[12,7,75,5,1,3,15,28,17,31,2,8,19,218,212,247]),([w20,w34,w53,w67,w68,w84],[12,8,75,28,17,9,5,2,1,3,14,7,15,13,223,212,265,266]),([w20,w34,w53,w62,w67,w68,w84],[2,1,3,9,5,14,8,7,12,17,10,76,28,13,272,0]),([w34,w44,w48,w62,w66,w68,w85],[3,7,10,8,16,2,17,1,4,9,6,89,11,5,111,19,281,282,275,213,0]),([w34,w44,w48,w62,w67,w68,w84],[3,2,10,9,1,4,17,14,7,6,115,11,5,59,21,13,57,242,232,285,0]),([w14,w34,w44,w62,w67,w68,w84],[3,2,1,4,10,17,9,5,7,36,14,6,115,38,21,127,57,74,232,291,0]),([w34,w44,w53,w56,w68,w84],[6,1,3,4,17,2,7,5,15,24,8,20,30,12,45,23,13,224,315,316,317,0]),([w34,w44,w53,w56,w57,w68,w84],[6,3,1,4,17,2,8,14,9,7,20,22,5,318,0]),([w34,w44,w53,w57,w66,w68,w85],[6,7,3,1,4,17,8,2,20,22,166,5,19,320,306,319,0]),([w34,w44,w53,w57,w67,w68,w84],[6,3,1,4,17,2,8,9,14,20,7,22,5,70,318,322,0]),([w34,w44,w53,w56,w62,w68,w84],[3,2,1,5,8,17,12,14,9,7,10,6,4,13,324,0]),([w7,w34,w44,w53,w67,w68,w84],[1,8,3,9,6,4,2,5,7,20,11,14,10,38,21,13,74,318,329,221,232]),([w34,w44,w53,w61,w68,0xfffafffaff00ff00,w84],[6,11,1,2,9,4,20,16,199,7,26,10,27,64,48,21,173,49,5,35,317,249,308]),([w8,w34,w44,w53,w68,w84],[6,1,4,8,3,7,15,17,53,84,23,20,11,30,12,13,45,5,224,330,0]),([w8,w34,w44,w53,w62,w68,w84],[1,2,9,13,3,8,7,53,17,12,56,5,10,6,4,34,317,0]),([w44,w53,w62,w67,w68,w75,w84],[3,2,1,18,36,14,12,9,5,4,82,10,97,125,13,7,49,116,333,312,244,0]),([w34,w44,w53,w67,w68,w83,w84],[3,2,1,12,18,14,5,33,7,9,6,4,32,13,221,329,324,0]),([w6,w34,w44,w53,w68,w84],[7,44,12,3,1,78,14,2,15,5,191,24,23,336,335,324,243,0]),([w6,w34,w44,w53,w62,w68,w84],[1,5,2,3,14,7,12,9,8,17,42,10,44,78,318,0]),([w6,w34,w44,w53,w67,w68,w84],[18,12,3,1,29,2,14,5,9,70,57,160,243,337,0]),([w34,w44,w53,w67,w68,w72,w84],[6,29,18,1,2,5,14,33,7,36,112,106,25,48,39,4,53,9,221,329,354,0]),([w34,w44,w53,w67,w76,w80,w84],[1,2,22,29,18,5,14,33,7,36,6,112,150,25,48,40,4,53,13,370,242,0]),([w34,w46,w53,w66,w68,w85],[12,7,75,1,3,159,15,4,17,2,8,16,72,218,380,378,381,0]),([w34,w46,w53,w67,w68,w84],[12,8,75,4,17,9,1,3,25,2,7,15,13,223,380,383,384,0]),([w30,w34,w46,w53,w67,w84],[13,8,17,4,6,1,3,25,2,7,84,67,5,12,45,220,384,383,0]),([w30,w33,w34,w53,w67,w84],[4,13,8,17,6,1,3,2,7,14,5,84,11,30,12,45,25,22,382,392,384,388,390,387,0]),([w26,w30,w34,w44,w53,w67,w84],[1,13,2,7,3,8,4,14,5,11,22,25,59,6,10,21,242,382,395,0]),([w7,w30,w34,w44,w53,w67,w84],[1,13,8,2,4,7,3,5,14,11,38,6,10,21,239,242,382,398,315,0]),([w30,w34,w44,w48,w53,w67,w84],[1,7,8,13,14,6,3,4,22,25,5,59,19,176,10,54,11,21,34,242,382,395,0]),([w14,w30,w34,w44,w53,w67,w84],[1,58,2,3,5,6,9,4,7,11,74,10,27,21,181,239,395,223,0]),([w30,w44,w53,w67,w75,w84],[1,5,18,4,29,8,3,23,13,6,84,30,58,12,45,222,408,0]),([w30,w34,w44,w53,w67,w80,w84],[1,2,5,6,14,7,12,29,33,58,22,25,26,27,112,150,48,40,4,13,382,242,0]),([w3,w30,w34,w44,w53,w67,w84],[3,2,1,14,6,5,12,13,29,4,58,22,25,164,27,127,55,395,409,0]),([w30,w44,w53,w67,w68,w75,w84],[1,4,2,3,18,6,11,9,97,5,125,118,10,13,7,37,408,333,411,0]),([0x00fc00fcfcfcfcfc,w34,w44,w53,w67,w68,w84],[6,3,1,29,4,2,18,14,5,12,23,43,13,57,9]),([w34,w44,w53,w67,w68,0xff30ff3030303030,w84],[6,29,4,3,2,5,33,12,14,7,76,77,22,27,174,190,1,63,58,9,426]),([w44,w53,w59,w66,w68,w85],[3,1,36,4,6,9,18,2,16,8,15,23,31,19,347,232,441,306,0]),([w44,w53,w59,w67,w68,w84],[3,1,36,4,6,2,18,9,14,8,15,24,23,13,309,232,312,322,0]),([w34,w44,w53,w59,w66,w68,w85],[1,3,4,17,7,2,8,16,9,6,19,319,321,0]),([w34,w44,w53,w59,w67,w68,w84],[1,3,4,17,2,8,14,7,9,6,5,13,232,318,371,0]),([w34,w53,w64,w66,w68,w85],[9,4,81,6,1,3,8,16,2,18,15,10,19,281,347,444,443,445,0]),([w34,w53,w64,w67,w68,w84],[8,4,81,6,1,3,9,14,18,2,15,10,13,242,309,444,446,447,0]),([w34,w44,w48,w67,w68,w80,w84],[6,1,2,29,14,7,4,26,36,77,22,10,27,81,106,25,48,39,5,11,40,9,140,59,21,285,0]),([w14,w34,w44,w67,w68,w80,w84],[6,1,2,3,4,29,20,7,5,39,14,77,10,27,58,9,140,38,74,21,291,0]),([w34,w44,w53,w66,w67,w68,w73],[1,3,4,29,18,7,9,5,8,36,71,6,2,13,365,0]),([w22,w34,w53,w66,w68,w85],[17,9,28,1,3,16,6,63,5,18,15,7,203,12,281,460,212,218]),([w34,0xddccddcccccccccc,w53,w67,w68,w84],[12,2,75,4,17,9,5,8,1,3,24,106,15,223,383,212]),([w34,w44,w53,w54,w67,w68,w84],[6,1,3,2,9,14,7,5,12,33,22,27,29,4,13,0]),([0xbbaabbaaaaaaaaaa,w44,w53,w67,w68,w84],[29,33,4,97,6,5,18,24,1,75,2,107,15,12,167,242,212,223,507]),([w44,w53,0xfaaafaaaaaaaaaaa,w67,w68,w84],[3,1,12,36,4,18,8,5,24,9,23,15,13,243,239]),([w34,w53,0xfcccfccccccccccc,w67,w68,w84],[8,11,12,9,1,81,3,5,2,14,18,15,13,242,239,446]),([w31,w34,w44,w53,w67,w68,w84],[3,1,17,2,9,14,7,29,5,33,6,12,22,27,13,0]),([w34,w42,w53,w67,w68,w80,w84],[6,2,3,1,14,5,12,33,7,29,77,22,27,39,11,58,9,426,0]),([w23,w34,w53,w67,w68,w84],[17,8,28,6,1,3,56,14,5,18,2,7,188,12,144,242,212,223,426]),([w23,w34,w53,w67,w68,w80,w84],[6,2,1,5,14,12,33,29,7,112,106,77,22,27,39,28,58,56,511,0]),([w34,w35,w44,w53,w67,w68,w84],[3,17,2,1,12,9,5,14,8,29,6,134,7,90,13,239,221,329,324,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w34,w44,w53,w68,w74,w82,w84],[6,1,5,2,7,29,14,12,33,26,22,77,27,112,25,106,48,39,4,58,9,376,242,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w44,w53,w61,w62,w68,w76,w84],[3,2,1,9,20,36,16,12,8,68,82,4,122,10,44,123,22,5,35,138,241,0]),([w34,w40,w53,w61,w68,w84],[3,45,15,14,1,31,11,7,2,17,65,20,8,249,259,260,0]),([w20,w34,w53,w61,w68,w84],[5,8,7,65,28,17,2,16,1,3,14,68,179,15,271,270,249,0]),([w34,w44,w53,w57,w66,w85],[3,15,6,16,1,19,5,4,17,8,7,30,60,31,79,249,319,320,0]),([w34,w44,w53,w57,w61,w68,w84],[6,7,3,1,4,17,2,8,14,20,146,22,5,318,241,249,0]),([w5,w34,w44,w53,w61,w68,w84],[20,3,1,11,9,2,12,14,7,4,116,47,49,249,318,308,0]),([w8,w34,w44,w53,w61,w68,w84],[6,1,4,8,17,2,20,16,11,9,5,26,146,110,69,197,64,48,13,35,271,259,224]),([w30,w34,w38,w44,w53,w68,w85],[8,1,4,9,2,11,7,16,6,20,5,26,10,37,48,21,35,64,69,206,394,0]),([w34,w44,w53,w58,w68,w84],[6,1,3,4,17,7,5,2,15,16,8,24,30,12,20,45,23,241,312,440,318,317,0]),([w28,w34,w44,w53,w66,w67,w68],[1,4,29,3,9,120,6,18,2,10,8,186,22,37,13,212,332,490,395])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w34,w44,w48,w61,w62,w68,w84],[3,2,10,7,16,14,17,1,9,4,6,115,11,5,111,49,21,280,249,0]),([w44,w53,w58,w59,w68,w84],[3,1,36,4,14,2,142,9,6,8,15,30,24,23,7,12,20,45,44,440,312,241,0]),([w34,w44,w53,w58,w59,w68,w84],[1,3,4,17,14,16,2,8,7,9,6,312])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w34,0xaf000000af000000,w44,w53,w68,w85],[1,12,7,18,3,15,4,17,2,8,5,31,23,19,239,219]),([w34,w37,w44,w53,w67,w68],[1,12,7,3,18,15,4,17,2,8,5,24,23,13,239,302,344]),([w30,w34,w44,w53,w66,w67],[102,4,8,1,17,3,5,2,6,7,15,22,12,220,407,395,404,0]),([w21,w34,w44,w53,w66,w67],[9,17,8,6,4,5,1,79,18,15,22,3,283,379,332]),([w34,w44,w48,w53,w66,w67],[7,1,12,3,18,15,5,19,4,8,79,38,52,407,337,455,284,321,0]),([w34,w44,w53,w66,w67,w68,w75],[1,3,4,29,2,18,33,5,36,125,97,9,6,19,13,7,502,0]),([w34,w44,w53,w66,w67,w68,w80],[6,1,3,2,29,5,33,12,7,71,77,22,39,4,19,58,9,212,332,321,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w34,w44,w53,w68,0xff505050ff505050,w85],[16,9,3,2,6,1,32,18,5,23,43,87,8,31,4,353,239]),([w30,w44,w53,w66,w68,w73,w85],[1,4,29,9,18,6,8,16,7,71,5,114,64,26,69,35,2,42,37,405,0]),([w12,w34,w44,w68,w78,w85],[6,18,1,9,3,4,5,31,15,32,11,66,93,287,472,473,249,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w40,w53,w62,w68,w76,w84,w85],[2,9,3,1,16,12,36,20,68,11,122,10,82,22,71,5,35,138,123,57,229,230,0]),([w20,w53,w62,w68,w76,w84,w85],[2,9,3,1,16,12,36,68,20,28,122,10,82,67,161,73,5,35,138,123,57,231,0]),([w44,w53,w57,w62,w76,w84,w85],[3,2,9,1,14,12,8,16,22,67,124,122,103,87,51,82,20,5,157,123,0]),([w34,w40,w48,w62,w68,w84,w85],[7,2,10,3,16,14,17,1,8,9,6,28,11,5,246,248,249,251,0]),([w34,w40,w53,w57,w68,w84,w85],[6,3,1,7,17,2,14,8,9,20,22,70,249,229,257,0]),([w20,w34,w53,w57,w68,w84,w85],[76,28,17,1,3,7,2,8,14,68,67,168,5,70,231,266,249,0]),([w44,w53,w57,w59,w68,w84,w85],[3,1,4,36,2,9,8,14,6,20,16,22,110,70,312,0]),([w34,w44,w53,w62,w68,w70,w84],[3,5,9,2,1,14,8,7,12,17,10,6,4,13,232,258,212,318,324,0]),([w34,w44,w53,w63,w68,w84],[3,45,24,15,1,16,4,17,7,2,30,60,20,8,23,249,327,318,317]),([w34,w44,w53,w62,w66,w67,w68],[3,1,8,9,5,2,17,12,7,10,6,4,19,13,232,332,212,0]),([w7,w34,w46,w53,w68,w84,w85],[8,9,6,16,2,4,7,3,1,68,11,25,10,37,124,21,35,386,383,0]),([w30,w44,w53,w59,w68,w84,w85],[1,4,6,8,9,3,2,16,14,7,21,110,35,220,206,229,0]),([w30,w34,w44,w53,w63,w68,w84],[1,4,9,8,11,7,2,16,6,20,5,26,10,37,69,64,48,21,35,389,315,0]),([w7,w44,w53,w59,w68,w84,w85],[1,8,9,3,4,2,16,6,20,14,10,124,21,130,37,110,35,206,229,220,312,0]),([w34,0xafaa0000afaa0000,w44,w53,w68,w85],[1,12,7,18,3,5,92,15,2,4,17,8,23,239]),([w44,w53,0xfaaaaaaafaaaaaaa,w66,w68,w85],[1,12,7,3,18,15,11,2,5,31,36,8,23,4,19,239,306]),([w29,w34,w44,w53,w66,w67,w68],[1,4,29,3,2,6,33,18,7,10,8,9,134,22,37,19,13,212,332,503]),([w13,w34,w44,w53,w66,w67,w68],[6,1,3,18,2,4,33,29,9,10,7,90,59,38,19,58,452,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w34,w44,w53,w61,w66,w68],[3,15,6,16,1,4,17,5,7,2,8,30,65,20,31,23,19,249,308,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w12,w17,w34,w44,w53,w67,w68],[6,1,3,18,9,15,4,5,2,21,10,39,13,301,475]),([0x0f00000000000000,w17,w34,w44,w53,w67,w68],[6,1,3,18,4,2,9,5,33,15,21,57,19,10,39,38,13,484,483]),([w34,0xddccccccddcccccc,w53,w66,w68,w85],[12,7,75,5,1,3,15,4,17,16,41,8,72,218,212,378]),([0xbbaaaaaabbaaaaaa,w44,w53,w66,w68,w85],[12,7,18,5,1,75,15,4,29,16,23,71,79,218,212,492]),([w34,w41,w53,w68,w78,w85],[6,5,7,18,32,16,1,3,9,2,8,91,107,47,93,63,11,249,496,406,497,0]),([0x0fff0000ffff0000,w34,w44,w53,w67,w68],[8,3,1,4,6,5,24,18,9,11,108,23,15,12,7,13,243,486,474,449])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w17,w34,w44,w53,w62,w67,w68],[1,3,8,5,9,2,14,7,12,47,4,13,239,310,223,0]),([w12,w30,w34,w44,w53,w68,w85],[1,9,4,8,2,11,7,6,16,41,32,35,20,5,26,10,37,64,69,218,400,0]),([w17,w30,w34,w44,w53,w67,w68],[1,3,8,4,2,9,7,11,6,21,20,5,10,37,13,223,310,360,0]),([w17,w34,w44,w53,w67,w68,w75],[1,3,2,4,5,33,18,9,125,21,19,97,6,118,38,13,7,367,309,0]),([w17,w29,w34,w44,w53,w67,w68],[1,2,4,6,33,5,9,11,27,41,21,19,18,7,26,10,134,22,61,25,118,13,223,310,485,0]),([w17,w34,w44,w53,w67,w68,w80],[6,1,3,2,5,14,33,12,7,27,32,77,22,4,58,223,310]),([w34,w44,w53,w67,w68,w78],[6,1,7,18,43,2,32,5,3,8,23,47,93,52,4,13,239,475,379,495,0]),([w12,w34,w44,w53,w66,w67,w68],[6,1,3,18,9,4,15,29,2,10,139,39,59,38,74,13,450,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w17,w34,w44,w57,w62,w68,w85],[8,1,9,3,2,10,14,4,6,51,11,5,59,111,70,249,209,296,298,0]),([w17,w34,w44,w53,w57,w68,w85],[6,1,3,7,2,4,8,14,9,21,20,22,11,70,249,306,307,0]),([w17,w30,w34,w46,w53,w68,w85],[9,8,4,2,7,16,6,11,3,1,21,35,68,25,10,37,385,0]),([w17,w30,w33,w34,w53,w68,w85],[9,8,4,1,2,16,7,11,6,114,21,35,20,5,26,64,69,10,37,378,0]),([w18,w30,w34,w44,w53,w68,w85],[8,1,4,9,2,16,7,11,6,48,21,35,20,5,26,10,37,64,69,206,399,0]),([w17,w34,w44,w53,0xfa00ff00fa00ff00,w68,w85],[6,1,3,9,8,11,20,4,7,14,54,21,2,42,10,5,70,358,219,307,0]),([w3,w17,w34,w44,w67,w68],[6,3,1,18,14,2,4,9,5,8,15,23,21,10,11,39,24,13,239,304,486,484,403,0]),([w34,w44,w53,w66,w67,w68,w78],[6,1,18,3,29,9,15,5,12,32,7,4,74,2,13,212,332,337,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w34,w44,0xcf000000cf000000,w53,w68,w85],[9,11,8,12,1,88,3,2,5,16,18,15,19,281,239,219]),([w34,w44,w45,w53,w67,w68],[8,11,12,7,18,5,2,24,88,1,3,15,13,242,239,423]),([w34,w44,w53,w68,0xff303030ff303030,w85],[12,7,43,3,5,31,2,30,4,47,8,23,60,239,406,352]),([w34,w53,0xfcccccccfccccccc,w66,w68,w85],[9,11,12,8,1,81,3,2,5,16,18,15,19,281,239,443])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_G6x12 : List StP := [([w34,w44,w49,w62,w68,w85],[1,7,10,11,66,2,19,35,15,3,8,23,80,5,235,294,234,295,275,0]),([w30,w34,w44,w49,w53,w68,w85],[1,4,9,8,11,2,7,6,35,20,19,26,10,185,63,193,69,16,294,401,0]),([w17,w34,w44,w53,w68,0xfff0ffff00000000],[3,15,14,1,6,4,7,11,2,16,8,5,12,24,66,23,21,30,60,287,360,461])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
noncomputable def stop_G6x13 : List StP := [([w17,w44,w62,w68,w76,w85],[1,4,2,9,3,18,16,10,8,15,92,20,23,80,83,89,234,235,237,236,0]),([w17,w34,w40,w62,w68,w85],[2,5,9,10,1,3,8,11,31,14,7,15,80,6,28,249,252,256,255,0]),([w17,w20,w34,w62,w68,w85],[2,5,9,8,1,3,10,14,28,16,7,15,80,198,11,76,119,249,268,267,252,269,0]),([w18,w34,w44,w62,w68,w85],[14,137,182,15,3,4,16,2,7,8,11,80,66,249,206,234,276,277,0]),([w5,w17,w34,w44,w62,w68,w85],[2,3,9,1,10,8,14,11,4,20,119,249,297,234,276,0]),([0x000f00000f0f0000,w17,w34,w44,w53,w67,w68],[6,1,5,14,9,45,7,33,11,2,15,201,32,42,26,10,22,28,61,25,13,223,310,456])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
noncomputable def stop_G6x14 : List StP := [([w34,w44,w48,w66,w68,w78,w85],[6,1,9,18,29,3,15,4,16,36,81,32,5,11,7,52,2,59,282,453,0]),([w12,w34,w44,w53,w67,w68],[6,1,3,18,4,9,2,5,8,15,7,23,11,32,19,10,13,239,301,379,474,0]),([w17,w34,w44,w53,0xfafaffff00000000,w68],[1,5,7,3,12,16,2,4,8,15,30,20,11,24,23,21,60,66,299,308,219,0]),([w9,w17,w34,w44,w53,w67,w68],[1,9,5,14,6,8,7,11,2,45,54,114,47,42,26,10,22,28,61,25,13,223,310,479,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x14_ok : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
noncomputable def stop_G6x15 : List StP := [([w12,w34,w44,w62,w68,w85],[1,9,3,4,10,2,5,8,31,11,7,80,66,19,249,218,234,276,288,0]),([w17,w34,w44,w61,w62,w68],[2,1,5,3,10,8,9,24,4,16,11,15,7,80,111,249,271,300,298,0]),([w17,w34,w44,w53,w61,w68],[1,5,7,65,3,16,15,30,20,24,21,299,249,0]),([w12,w27,w34,w44,w68,w85],[1,3,9,6,18,16,5,2,11,66,8,15,7,23,31,32,19,10,239,287]),([w17,w34,w44,w53,w68,w74],[1,12,7,3,15,5,18,2,16,8,4,24,23,21,11,239,368,302,0]),([w34,w44,w53,w68,0xfffaf0f0fffaf0f0,w85],[6,16,9,3,1,5,2,32,7,30,8,60,23,43,47,93,31,4,249,373,374])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x15_ok : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
noncomputable def stop_G6x16 : List StP := [([w30,w34,w44,w53,w68,w78,w85],[1,9,47,8,7,16,32,2,6,46,20,5,26,37,163,64,63,69,4,218,406,0]),([w34,w44,w48,w68,w78,w85],[7,6,52,8,4,1,16,9,32,3,47,20,12,60,143,5,11,218,373,454,0]),([w14,w34,w44,w68,w78,w85],[20,9,3,1,4,5,8,46,60,32,7,30,91,43,47,93,52,249,373,476]),([w34,w44,w49,w53,w67,w68],[1,20,3,4,7,30,2,43,19,11,8,18,23,79,10,5,34,301,360,483,0]),([w22,w34,w53,w68,w78,w85],[16,9,3,6,1,12,5,2,20,28,353,218,500,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x16_ok : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
noncomputable def stop_G6x17 : List StP := [([w17,w34,w44,w62,w67,w68],[2,1,3,4,10,9,5,8,24,11,15,23,13,302,301,298,223,234,0]),([w17,w27,w34,w44,w67,w68],[1,3,6,18,2,9,5,24,11,8,7,15,4,23,21,10,13,239,302,350,351,0]),([0x0f0a00000f0a0000,w34,w44,w53,w68,w85],[6,1,3,5,92,9,18,4,2,8,7,15,11,12,23,66,32,360,359,219,357]),([w17,w34,w44,w53,w67,w76],[1,3,22,2,4,13,18,5,24,8,7,84,11,23,21,6,53,239,302,365,366,0]),([w17,w30,w34,w44,w53,w67],[1,13,3,5,6,8,23,4,7,24,84,11,12,45,21,22,30,302,395,360,307,0]),([w18,w34,w44,w53,w67,w68],[6,2,1,3,4,18,9,5,24,8,7,15,11,108,12,23,13,360,309,449,0]),([w17,w34,w44,w53,w68,w79],[45,3,14,15,1,46,7,2,4,8,30,65,23,21,11,24,249,360,309]),([w17,w34,w44,w67,w68,w80],[6,18,2,1,3,4,5,8,24,39,11,23,118,178,40,301,462,0]),([w13,w17,w34,w44,w53,w67,w68],[6,1,3,18,2,33,4,5,9,21,19,10,7,90,38,58,484,487])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x17_ok : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
noncomputable def stop_G6x18 : List StP := [([w34,w44,w53,w67,w68,w71],[1,12,7,3,18,15,4,17,2,5,8,24,23,13,239,468,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x18_ok : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BN (BL stop_G6x6) (BL stop_G6x7)))) (BL [])) (BL stop_G6x8)) (BN (BN (BN (BL stop_G6x9) (BL stop_G6x10)) (BL stop_G6x11)) (BN (BN (BN (BN (BL stop_G6x12) (BL stop_G6x13)) (BL stop_G6x14)) (BN (BL stop_G6x15) (BN (BL stop_G6x16) (BL stop_G6x17)))) (BL stop_G6x18))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x2_ok) (LL stop_B stop_W stop_I5 stop_G6x3_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LL stop_B stop_W stop_I5 stop_G6x7_ok)))) levelEmpty) (LL stop_B stop_W stop_I5 stop_G6x8_ok)) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x9_ok) (LL stop_B stop_W stop_I5 stop_G6x10_ok)) (LL stop_B stop_W stop_I5 stop_G6x11_ok)) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x12_ok) (LL stop_B stop_W stop_I5 stop_G6x13_ok)) (LL stop_B stop_W stop_I5 stop_G6x14_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x15_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x16_ok) (LL stop_B stop_W stop_I5 stop_G6x17_ok)))) (LL stop_B stop_W stop_I5 stop_G6x18_ok))))
noncomputable def stop_G7x0 : List StP := [([w34,w44,w47,w53,w66,w68,w85],[4,5,8,17,9,16,2,30,18,15,26,3,6,1,19,220,218,214]),([w34,w44,w47,w53,w67,w68,w84],[4,5,9,17,8,30,18,2,24,15,26,3,6,1,13,220,223,215]),([w34,w44,w53,w62,w66,w68,w85],[3,15,16,1,12,2,17,5,8,7,19,249,218,331,217,232,216,281,213,292,0]),([w34,w44,w53,w62,w67,w68,w84],[1,2,3,7,5,12,17,24,15,8,13,222,334,223,243,232,221,242,311,0]),([w27,w34,w44,w53,w66,w68,w85],[3,15,16,1,2,6,18,5,9,17,12,4,128,8,23,31,19,353,239,0]),([w27,w34,w44,w53,w67,w68,w84],[7,5,2,6,18,3,1,17,8,15,14,12,13,223,239,222,343,243,345,0]),([w34,w44,w53,w67,w76,w84],[1,3,4,17,2,22,7,102,5,18,24,6,8,53,365,222,213,242,370,243,239,371,0]),([w34,w44,w53,w68,0xffaa0000ffaa0000,w85],[3,17,9,1,4,92,8,5,18,23,15,6,217,375,249,213,372,281,0]),([w30,w34,w44,w53,w66,w68,w85],[4,43,1,8,3,17,6,16,2,7,15,20,5,12,37,46,220,393,404,216,347,249,0]),([w30,w34,w44,w53,w67,w84],[8,3,17,13,11,1,5,24,6,7,22,2,30,12,222,395,242,220,398,243,213,0]),([w30,w34,w44,w53,w67,w68,w84],[4,43,1,8,3,17,6,7,20,5,2,12,37,220,395,398,213,221,309,0]),([w34,w44,w53,w65,w66,w68,w85],[6,7,18,2,5,4,16,1,8,9,88,3,19,218,249,212,216,281,418]),([w34,w44,w53,w65,w67,w68,w84],[6,2,18,4,9,14,88,1,8,5,15,12,3,13,223,242,212,221,419,224,417,0]),([w19,w34,w44,w53,w66,w68,w85],[18,15,31,2,5,6,1,11,4,8,28,93,19,389,281,239,0]),([w19,w34,w44,w53,w67,w68,w84],[12,7,5,18,4,2,88,1,8,13,242,239,422,221,224,425,0]),([w21,w34,w44,w53,w66,w68,w85],[9,17,8,4,6,1,31,18,23,20,15,3,79,281,218,216,438,436,213,0]),([w21,w34,w44,w53,w67,w68,w84],[17,8,9,4,6,1,18,24,20,3,23,102,242,439,223,221,437,213,0]),([w34,w44,w48,w53,w66,w68,w85],[6,1,7,3,15,2,4,18,16,8,23,10,31,19,347,213,339,452,217,216,319,352,282,358,0]),([w34,w44,w48,w53,w67,w68,w84],[6,1,2,3,7,15,4,18,14,8,10,24,23,5,13,309,213,450,222,221,442,329,285,456,0]),([w34,w44,w53,w68,w79,w84],[6,1,4,7,3,5,17,65,46,8,9,461,223,213,243,465,249,0]),([w14,w34,w44,w53,w66,w68,w85],[1,12,7,3,18,15,5,2,46,4,8,11,16,23,91,38,74,239,249,339,0]),([w14,w34,w44,w53,w67,w68,w84],[1,12,7,3,18,15,2,4,5,8,11,38,239,451,477,223,291,222,0]),([w34,w44,w53,w67,w68,w75,w84],[3,17,8,1,4,5,24,18,9,97,6,43,23,135,7,243,504,369,333,329,309,0]),([w29,w34,w44,w53,w67,w68,w84],[1,4,2,29,3,6,5,9,24,12,20,18,33,30,43,23,135,13,224,222,410,221,505,329,309,398,0]),([w34,w44,w53,w67,w68,0xffccffcccccccccc,w84],[17,2,6,4,18,5,3,107,24,15,8,11,1,102,242,221,223,212,506,434]),([0x3300330000000000,w34,w44,w53,w67,w68,w84],[17,8,4,6,1,43,5,18,24,2,15,3,102,242,223,221,212,509,222,508,437,0]),([w34,w44,0xf000f00000000000,w53,w67,w68,w84],[1,3,12,4,9,5,18,11,2,43,24,23,29,7,39,13,239,243,486,221,222,329,477,0]),([w34,w44,w53,w67,w68,w80,w84],[6,1,2,3,18,5,29,24,8,7,12,17,135,88,107,23,39,484,309,459,224,221,222,329,0]),([w3,w34,w44,w53,w67,w68,w84],[12,1,3,18,14,2,29,9,5,8,15,23,4,17,88,24,90,13,239,484,335,510,329,221,224,409,0]),([w13,w34,w44,w53,w67,w68,w84],[3,8,1,6,4,18,5,24,7,11,108,12,23,29,9,107,90,58,243,456,442,329,221,484,309,477,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w34,w44,w53,w68,0xffccffcc00000000,w84],[12,5,7,1,3,4,31,194,17,2,8,206,433,226,213])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w34,w44,w53,w61,w68,w84],[3,16,8,1,9,17,4,5,65,20,2,279,308,271,259,249,224,0]),([w34,w44,w53,w61,w62,w68,w84],[24,3,15,100,1,16,2,17,7,8,65,249,279,271,311,280,259,308,0]),([w34,w37,w44,w53,w68,w85],[12,5,7,1,17,20,2,3,4,206,235,344,293,0]),([w34,w44,w53,w68,w74,w84],[3,17,8,1,4,16,9,6,7,18,12,5,2,222,368,213,242,376,224,239,0]),([w34,w44,w53,w68,0xffcc0000ffcc0000,w85],[12,5,7,2,17,4,180,24,1,3,15,206,431,226,213]),([w34,w44,w53,w68,0xfff00000fff00000,w85],[6,1,4,2,3,5,17,100,7,8,86,15,16,464,218,213,287,463,249,338,339])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w34,w44,w53,w68,0xff0fff0f00000000,w84],[12,5,7,1,4,3,17,16,9,2,8,206,470,469,213]),([w34,w44,w53,w66,w68,w73,w85],[3,15,16,4,17,1,18,8,5,7,31,71,6,2,353,488,363,405,281,0]),([w28,w34,w44,w53,w66,w68,w85],[120,3,6,16,1,4,29,5,43,8,31,18,30,20,35,249,217,489,216,207,281,393,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w34,w44,0xee00ee00ee00ee00,w53,w68,w84,w85],[6,4,2,7,17,1,3,15,5,8,202,45,60,212,206,208,210,211]),([w44,w53,w62,w68,w76,w84,w85],[1,7,20,18,16,12,2,3,36,8,15,92,100,65,142,10,22,239,226,240,209,233,0]),([w34,w40,w53,w62,w68,w84,w85],[14,3,15,100,1,2,31,17,7,8,6,249,246,257,225,247,258,261,0]),([w20,w34,w53,w68,w84,w85],[12,5,7,1,3,28,68,17,2,206,247,263,266,0]),([w20,w34,w53,w62,w68,w84,w85],[14,3,15,100,1,2,16,17,8,7,65,28,249,206,266,263,261,212,247,0]),([w34,w44,w48,w62,w68,w84,w85],[7,14,2,16,8,10,1,4,17,15,3,66,137,80,108,5,206,232,274,278,276,226,273,275,0]),([w14,w34,w44,w62,w68,w84,w85],[3,15,137,86,4,1,158,17,2,7,8,80,66,38,249,206,286,289,232,290,275,0]),([w34,w44,w53,w57,w68,w84,w85],[6,1,3,4,17,2,7,14,8,15,24,30,22,23,313,318,314,249,232,204,264,306,0]),([w34,w44,w53,w57,w62,w68,w84,w85],[3,7,2,1,12,17,8,14,9,6,70,249,313,318,209,323,0]),([w5,w34,w44,w53,w62,w68,w84,w85],[3,2,9,1,12,17,14,8,10,20,11,249,324,232,314,209,258,212,0]),([w7,w34,w44,w53,w68,w84,w85],[3,45,15,16,1,8,86,4,17,7,23,30,60,31,20,11,14,249,317,264,204,232,325,314,328,0]),([w34,0xaf00af00af00af00,w44,w53,w68,w84,w85],[1,12,7,3,4,17,15,2,5,8,91,30,60,14,23,239,340,286,341,204,264,0]),([w14,w27,w34,w44,w68,w84,w85],[1,6,7,3,15,141,2,86,17,8,4,108,30,45,60,23,11,14,10,66,158,239,286,346,348,349,290,0]),([w16,w34,w44,w53,w68,w84,w85],[3,15,20,16,2,1,86,7,4,65,8,133,31,23,21,66,249,213,286,361,362,356,264,0]),([w34,w46,w53,w68,w84,w85],[12,46,7,1,3,4,17,25,68,2,206,378,383,377,0]),([w30,w34,w46,w53,w68,w84,w85],[8,9,17,16,4,6,1,3,7,68,25,12,37,46,220,378,383,385,206,0]),([w30,w33,w34,w53,w68,w84,w85],[4,43,8,1,3,17,16,6,7,20,5,12,37,46,220,385,390,378,386,389,0]),([w26,w30,w34,w44,w53,w68,w84,w85],[1,2,9,7,3,4,8,16,6,20,14,10,37,21,35,220,286,226,393,206,386,0]),([w34,w44,w53,w55,w68,w84,w85],[3,45,15,16,8,86,1,11,29,4,220,249,397]),([w7,w30,w34,w44,w53,w68,w84,w85],[1,8,9,4,2,3,7,16,6,5,10,37,21,35,220,239,226,313,398,389,0]),([w30,w34,w44,w48,w53,w68,w84,w85],[1,8,9,4,7,3,2,6,16,20,14,10,37,46,21,35,220,206,273,328,226,393,0]),([w14,w30,w34,w44,w53,w68,w84,w85],[1,2,7,3,9,6,4,8,46,11,16,5,10,141,21,195,239,249,393,206,290,0]),([w34,w44,w53,0xfc00fc00fc00fc00,w68,w84,w85],[6,4,2,9,1,14,8,7,16,60,10,66,212,206,414,273,226,415]),([w34,w44,0xcf00cf00cf00cf00,w53,w68,w84,w85],[7,12,1,4,5,99,26,239,226,420,421,0]),([w34,w44,w51,w68,w84,w85],[30,23,4,24,16,17,43,3,8,7,273,428,427,209,213,248]),([0x0f0c0f0c0f0c0f0c,w34,w44,w68,w84,w85],[6,38,7,4,17,28,3,2,9,141,8,206,429,430,213]),([w44,w53,w59,w68,w84,w85],[12,142,7,4,36,14,1,3,2,20,8,206,306,312,232,0]),([w34,w44,w53,w59,w68,w84,w85],[7,46,2,14,8,4,17,1,3,15,206,312,306,313,232,328,0]),([w34,w53,w64,w68,w84,w85],[16,8,9,6,152,1,3,159,12,4,14,20,226,443,446,209,0]),([w32,w34,w44,w53,w68,w84,w85],[3,15,16,8,17,99,1,23,86,9,6,30,60,31,353,213,458,204,264]),([w24,w34,w53,w68,w84,w85],[12,5,7,1,3,28,23,43,17,192,8,206,460,426,213]),([w34,0xaafaaafaaafaaafa,w44,w53,w68,w84,w85],[43,14,46,8,17,99,12,2,15,1,100,65,220,206,466,467,204]),([w34,w44,w53,w68,0xff0f0000ff0f0000,w85],[12,5,7,1,4,17,3,16,2,8,9,206,235,468,213]),([w34,w36,w44,w53,w68,w84,w85],[1,7,3,5,15,4,17,20,18,31,2,8,23,86,239,328,471,249,204,264,0]),([w34,w44,w53,w66,w67,w68],[6,1,3,4,17,18,2,7,15,8,5,12,13,213,212,332,501,239,337,321,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w12,w17,w34,w44,w53,w68,w85],[3,15,16,1,6,18,5,4,7,11,31,2,21,10,287,235,480,364,305,338,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w17,w34,w44,w53,w62,w68,w85],[14,3,15,1,16,2,12,8,7,65,47,4,249,206,298,239,235,305,0]),([w17,w34,w44,w53,w68,w76,w85],[1,7,3,15,16,20,18,4,2,8,11,92,23,21,6,239,293,367,235,363,219,305,364,0]),([w17,w30,w34,w44,w53,w68,w85],[1,9,3,8,4,6,16,23,7,11,92,15,12,46,45,21,20,30,293,402,206,249,305,235,393,360,0]),([w17,w34,w44,w53,w68,w81,w85],[3,15,6,2,46,12,1,5,8,32,20,4,353,206,462,235,360,339,305,0]),([w12,w14,w34,w44,w53,w68,w85],[18,3,15,6,1,7,5,2,46,8,23,11,16,4,91,38,249,239,235,0]),([w34,w44,0xf0000000f0000000,w53,w66,w68,w85],[120,12,1,3,18,5,31,4,2,11,23,43,29,32,19,239,287,494,216,339,217,352,0]),([w4,w34,w44,w53,w66,w68,w85],[3,18,15,16,6,1,7,5,2,8,4,29,23,31,139,19,249,239,338]),([w12,w34,w44,w53,w66,w68,w85],[18,3,15,16,6,1,4,5,7,11,31,29,2,139,74,249,474,287,358,218,400,339,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w34,w44,w45,w53,w68,w85],[5,7,12,1,2,3,4,20,11,21,235,226,423,0]),([w34,w44,w53,w66,w68,0xffccccccffcccccc,w85],[9,17,16,4,6,18,3,23,5,15,11,165,1,79,281,216,218,212,491,432])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w17,w34,w44,w62,w68,w85],[3,9,16,24,8,1,4,11,10,2,293,298,206,235,249,252,0]),([w17,w27,w34,w44,w68,w85],[1,5,7,6,20,21,2,3,10,11,4,235,206,351,293,0]),([w18,w34,w44,w53,w68,w85],[1,5,12,7,4,16,2,8,21,9,3,235,206,449,360,448,339,0]),([w14,w17,w34,w44,w53,w68,w85],[45,1,3,15,7,5,46,30,60,11,21,91,239,249,235,339]),([w34,w44,w49,w53,w68,w85],[7,1,20,3,4,30,19,11,35,2,23,43,8,10,5,235,483,401,294,482,360,339,0]),([w34,w44,w53,w66,w68,w78,w85],[3,16,9,6,18,1,29,15,5,31,12,88,32,4,74,353,495,218,406,338,216,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w12,w34,w44,w53,w68,w85],[6,1,3,4,18,5,2,7,11,8,15,16,32,10,474,218,249,287,400,235,338,360,0]),([w9,w17,w34,w44,w53,w68,w85],[1,5,9,12,3,16,4,7,24,30,20,11,2,47,15,235,219,478,206,305,293,356,360,0]),([0x000f0000000f0000,w17,w34,w44,w53,w68,w85],[3,15,16,1,6,4,5,2,7,11,45,12,31,14,23,32,19,30,287,481,360,339,206,305,338,0]),([w17,w34,w44,w53,w67,w68],[6,1,3,18,4,2,9,5,8,7,11,12,21,14,223,301,302,310,239,307,337,0]),([w34,w44,w53,w68,w78,w85],[6,1,5,31,2,3,32,12,9,47,20,8,93,7,23,495,353,218,406,339,373,338,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([0x3300000033000000,w34,w44,w53,w66,w68,w85],[17,9,4,6,120,16,1,18,5,23,165,3,79,281,216,218,212,493,217,435,436,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BL stop_G7x2)) (BN (BL stop_G7x3) (BN (BL stop_G7x4) (BL [])))) (BL [])) (BL stop_G7x5)) (BN (BN (BL stop_G7x6) (BL stop_G7x7)) (BN (BN (BL stop_G7x8) (BL stop_G7x9)) (BL stop_G7x10))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LL stop_B stop_W stop_I6 stop_G7x2_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x3_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) levelEmpty))) levelEmpty) (LL stop_B stop_W stop_I6 stop_G7x5_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x6_ok) (LL stop_B stop_W stop_I6 stop_G7x7_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x8_ok) (LL stop_B stop_W stop_I6 stop_G7x9_ok)) (LL stop_B stop_W stop_I6 stop_G7x10_ok))))
noncomputable def stop_G8x0 : List StP := [([w34,w44,w53,w66,w68,w85],[6,1,4,3,17,18,2,5,31,7,15,12,8,23,321,216,217,213,412,0]),([w34,w44,w53,w67,w68,w84],[6,1,4,3,17,18,7,5,43,2,24,12,8,23,337,221,222,213,326,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w34,w44,w47,w53,w68,w84,w85],[5,7,2,4,11,30,3,133,6,17,206,214,215,205,204,213,0]),([w34,w44,w53,w62,w68,w84,w85],[1,5,7,24,3,8,17,12,2,16,9,292,311,205,206,225,249,226,213,204,0]),([w27,w34,w44,w53,w68,w84,w85],[5,7,6,1,3,17,20,12,2,206,342,345,205,213,0]),([w34,w44,w53,w68,w76,w84,w85],[1,4,20,3,16,17,2,7,43,133,6,46,213,363,369,205,226,355,209,0]),([w30,w34,w44,w53,w68,w84,w85],[1,4,9,6,3,16,11,8,7,12,46,20,2,30,393,398,220,205,226,204,213,209,0]),([w34,w44,w53,w65,w68,w84,w85],[6,5,2,7,16,1,4,12,20,9,152,3,11,99,206,416,226,417,204,213,0]),([w19,w34,w44,w53,w68,w84,w85],[5,9,8,12,4,3,20,1,11,7,30,28,99,226,209,424,425,213,204,0]),([w34,w44,w53,w68,w77,w84,w85],[12,7,91,17,4,24,2,25,1,5,206,432,226,434,213,0]),([w21,w34,w44,w53,w68,w84,w85],[9,17,8,20,4,6,1,3,24,31,226,206,436,437,204,0]),([w34,w44,w48,w53,w68,w84,w85],[7,12,16,1,4,14,3,2,8,9,5,59,206,358,442,213,205,313,204,339,0]),([w34,w44,w53,w68,w81,w84,w85],[6,1,11,3,5,7,12,17,2,99,46,8,9,59,4,213,338,459,206,457,249,396,204,339,0]),([w2,w34,w44,w53,w68,w84,w85],[12,7,16,1,3,11,14,4,5,2,9,17,8,38,206,413,213,409,205,0]),([w14,w34,w44,w53,w68,w84,w85],[6,1,7,3,4,5,20,2,9,12,46,8,38,339,477,206,213,290,286,249,239,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w17,w34,w44,w53,w68,w85],[6,1,5,3,2,4,24,7,11,45,12,16,8,20,21,9,307,206,235,293,305,412,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BL stop_G8x0) (BN (BL []) (BN (BL stop_G8x1) (BL [])))) (BL [])) (BL [])) (BL stop_G8x2))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LN levelEmpty (LN (LL stop_B stop_W stop_I7 stop_G8x1_ok) levelEmpty))) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I7 stop_G8x2_ok))
noncomputable def stop_G9x0 : List StP := [([w34,w44,w53,w68,w84,w85],[6,1,4,5,3,17,16,2,7,43,30,12,20,24,8,23,412,326,204,205,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_D9 : BTree StP := (BL stop_G9x0)
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_G9x0_ok)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (570269312131726058 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0x07ea00eaffeafaea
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
    let r0 : Row := ⟨1, by decide⟩
    let r1 : Row := ⟨41, by decide⟩
    let r2 : Row := ⟨57, by decide⟩
    let r3 : Row := ⟨59, by decide⟩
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

def witness : Circuit := ⟨[⟨.or, [0,2]⟩,⟨.or, [0,3]⟩,⟨.and, [1,6]⟩,⟨.or, [8,7]⟩,⟨.or, [8,2]⟩,⟨.not, [10]⟩,⟨.and, [11,4]⟩,⟨.and, [3,5]⟩,⟨.not, [13]⟩,⟨.and, [6,14]⟩,⟨.or, [15,12]⟩,⟨.and, [16,9]⟩], 17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_129266__k12

theorem PEqualNP.Outside.V_meta_129266__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (570269312131726058 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (570269312131726058 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129266__k12.LB.upper, PEqualNP.Outside.V_meta_129266__k12.LB.lower⟩

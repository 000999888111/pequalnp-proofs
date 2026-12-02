import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127041__k12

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
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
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
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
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
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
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
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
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
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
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
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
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
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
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
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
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
    have := congrArg (bit ⟨127, by omega⟩) h_eq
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
def w0:=0xffff0000ffff0000ffff0000ffff0000
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w3:=0xcccccccccccccccccccccccccccccccc
def w4:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w5:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w6:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w7:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w8:=0xfafafafafafafafafafafafafafafafa
def w9:=0xfffffafafffffafafffffafafffffafa
def w10:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w11:=0x30303030303030303030303030303030
def w12:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w13:=0xfafa0000fafa0000fafa0000fafa
def w14:=0xff00aa00ff00aa00ff00aa00ff00aa
def w15:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w16:=0xf0f00000f0f00000f0f00000f0f0
def w17:=0xaaaa0000aaaa0000aaaa0000aaaa
def w18:=0x33332222333322223333222233332222
def w19:=0x50505050505050505050505050505050
def w20:=0x3f3f2a2a3f3f2a2a3f3f2a2a3f3f2a2a
def w21:=0xcccc8888cccc8888cccc8888cccc8888
def w22:=0xffff5050ffff5050ffff5050ffff5050
def w23:=0xff00f000ff00f000ff00f000ff00f000
def w24:=0x5050000050500000505000005050
def w25:=0xff00f000ff00f000ff00f000ff00f0
def w26:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w27:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w28:=0xc0c0d0d0c0c0d0d0c0c0d0d0c0c0d0d0
def w29:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w30:=0x55005500550055005500550055005500
def w31:=0x55555050555550505555505055555050
def w32:=0x32323232323232323232323232323232
def w33:=0xcfcf8a8acfcf8a8acfcf8a8acfcf8a8a
def w34:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w35:=0xafafaaaaafafaaaaafafaaaaafafaaaa
def w36:=0xf0f00000f0f00000f0f00000f0f0000
def w37:=0xff00fa00ff00fa00ff00fa00ff00fa00
def w38:=0x33333030333330303333303033333030
def w39:=0x3f3f30303f3f30303f3f30303f3f3030
def w40:=0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w41:=0xff00fa00ff00fa00ff00fa00ff00fa
def w42:=0x33333232333332323333323233333232
def w43:=0xffff3030ffff3030ffff3030ffff3030
def w44:=0xf000f000f000f000f000f000f000f00
def w45:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w46:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w47:=0xf000f000f000f000f000f000f000f000
def w48:=0xff000000ff000000ff000000ff0000
def w49:=0x30307070303070703030707030307070
def w50:=0xff00af00ff00af00ff00af00ff00af00
def w51:=0x22222222222222222222222222222222
def w52:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w53:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w54:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w55:=0xffff5500ffff5500ffff5500ffff5500
def w56:=0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w57:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w58:=0xccccdcdcccccdcdcccccdcdcccccdcdc
def w59:=0xcececececececececececececececece
def w60:=0xf0f05050f0f05050f0f05050f0f05050
def w61:=0xffff0a0affff0a0affff0a0affff0a0a
def w62:=0x30302020303020203030202030302020
def w63:=0xccccc8c8ccccc8c8ccccc8c8ccccc8c8
def w64:=0xddccddccddccddccddccddccddccddcc
def w65:=0xf0f00000f0f00000f0f00000f0f00000
def w66:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w67:=0x5500000055000000550000005500
def w68:=0x55550000555500005555000055550000
def w69:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w70:=0xcfcfcececfcfcececfcfcececfcfcece
def w71:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w72:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w73:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w74:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w75:=0xffff2222ffff2222ffff2222ffff2222
def w76:=0xffffaa00ffffaa00ffffaa00ffffaa00
def w77:=0xf000f000f000f000f000f000f000f0
def w78:=0xff003000ff003000ff003000ff0030
def w79:=0xff50fa00ff50fa00ff50fa00ff50fa
def w80:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w81:=0xf0f5a5a0f0f5a5a0f0f5a5a0f0f5a5a
def w82:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w83:=0xd5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0
def w84:=0xf5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0
def w85:=0xffffff00ffffff00ffffff00ffffff00
def w86:=0xa0a00000a0a00000a0a00000a0a
def w87:=0xeeee0000eeee0000eeee0000eeee
def w88:=0x22332222223322222233222222332222
def w89:=0x3f002a003f002a003f002a003f002a00
def w90:=0x3f3f3a3a3f3f3a3a3f3f3a3a3f3f3a3a
def w91:=0x50f050f050f050f050f050f050f050f0
def w92:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w93:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w94:=0xfafa0000fafa0000fafa0000fafa0000
def w95:=0xfafffafafafffafafafffafafafffafa
def w96:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w97:=0xffffeeeeffffeeeeffffeeeeffffeeee
def w98:=0xf0000000f0000000f0000000f00
def w99:=0xfaf00000faf00000faf00000faf0
def w100:=0x3f002a003f002a003f002a003f002a
def w101:=0xf050f000f050f000f050f000f050f0
def w102:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w103:=0x5050000050500000505000005050000
def w104:=0xa0f0a0a0a0f0a0a0a0f0a0a0a0f0a0a
def w105:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w106:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w107:=0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0
def w108:=0x33003300330033003300330033003300
def w109:=0x3f3f20203f3f20203f3f20203f3f2020
def w110:=0x55505550555055505550555055505550
def w111:=0x55555500555555005555550055555500
def w112:=0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w113:=0xc0c0c4c4c0c0c4c4c0c0c4c4c0c0c4c4
def w114:=0xcacacacacacacacacacacacacacacaca
def w115:=0xcccc8c8ccccc8c8ccccc8c8ccccc8c8c
def w116:=0xccccd8d8ccccd8d8ccccd8d8ccccd8d8
def w117:=0xccccddccccccddccccccddccccccddcc
def w118:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w119:=0xcfcf0000cfcf0000cfcf0000cfcf0000
def w120:=0xcfcfcacacfcfcacacfcfcacacfcfcaca
def w121:=0xd0c0d0c0d0c0d0c0d0c0d0c0d0c0d0c0
def w122:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w123:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w124:=0xf3f3f2f2f3f3f2f2f3f3f2f2f3f3f2f2
def w125:=0xff00ee00ff00ee00ff00ee00ff00ee00
def w126:=0xff00ff50ff00ff50ff00ff50ff00ff50
def w127:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w128:=0xfff0faf0fff0faf0fff0faf0fff0faf0
def w129:=0xfffff000fffff000fffff000fffff000
def w130:=0xff000000ff000000ff000000ff00
def w131:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w132:=0xff50f000ff50f000ff50f000ff50f0
def w133:=0x22322232223222322232223222322232
def w134:=0x32322222323222223232222232322222
def w135:=0x3f002f003f002f003f002f003f002f00
def w136:=0x3f0030003f0030003f0030003f003000
def w137:=0x44444444444444444444444444444444
def w138:=0x8acf8a8a8acf8a8a8acf8a8a8acf8a8a
def w139:=0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
def w140:=0xa0f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0
def w141:=0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w142:=0xafaf0000afaf0000afaf0000afaf0000
def w143:=0xc0c08080c0c08080c0c08080c0c08080
def w144:=0xc0c0c8c8c0c0c8c8c0c0c8c8c0c0c8c8
def w145:=0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
def w146:=0xcccccececccccececccccececccccece
def w147:=0xcfcfdadacfcfdadacfcfdadacfcfdada
def w148:=0xefefaaaaefefaaaaefefaaaaefefaaaa
def w149:=0xf0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0
def w150:=0xf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
def w151:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w152:=0xff000f00ff000f00ff000f00ff000f00
def w153:=0xff00f500ff00f500ff00f500ff00f500
def w154:=0xff00fa50ff00fa50ff00fa50ff00fa50
def w155:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w156:=0xfffafffafffafffafffafffafffafffa
def w157:=0xffffbabaffffbabaffffbabaffffbaba
def w158:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def w159:=0x5454000054540000545400005454
def w160:=0x5a5a00005a5a00005a5a00005a5a
def w161:=0xf5f00000f5f00000f5f00000f5f0
def w162:=0xfcfc0000fcfc0000fcfc0000fcfc
def w163:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w164:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w165:=0xff002200ff002200ff002200ff0022
def w166:=0xff00a000ff00a000ff00a000ff00a0
def w167:=0xff0aaa00ff0aaa00ff0aaa00ff0aaa
def w168:=0xff0afa00ff0afa00ff0afa00ff0afa
def w169:=0x5050500050505000505050005050500
def w170:=0x505fafa0505fafa0505fafa0505fafa
def w171:=0xa0a5a5a0a0a5a5a0a0a5a5a0a0a5a5a
def w172:=0xa0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa
def w173:=0xa0afafa0a0afafa0a0afafa0a0afafa
def w174:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w175:=0xf0f02020f0f02020f0f02020f0f0202
def w176:=0xf0f05000f0f05000f0f05000f0f0500
def w177:=0xf0f0a000f0f0a000f0f0a000f0f0a00
def w178:=0xf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e
def w179:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w180:=0xfff0aaa0fff0aaa0fff0aaa0fff0aaa
def w181:=0x30333030303330303033303030333030
def w182:=0x31313030313130303131303031313030
def w183:=0x32327272323272723232727232327272
def w184:=0x33303330333033303330333033303330
def w185:=0x33330000333300003333000033330000
def w186:=0x33333300333333003333330033333300
def w187:=0x33337272333372723333727233337272
def w188:=0x37372222373722223737222237372222
def w189:=0x37373232373732323737323237373232
def w190:=0x3f3f2a003f3f2a003f3f2a003f3f2a00
def w191:=0x3f3f32323f3f32323f3f32323f3f3232
def w192:=0x3f3f7a7a3f3f7a7a3f3f7a7a3f3f7a7a
def w193:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w194:=0x50005050500050505000505050005050
def w195:=0x5050f0f05050f0f05050f0f05050f0f0
def w196:=0x5050fafa5050fafa5050fafa5050fafa
def w197:=0x50555050505550505055505050555050
def w198:=0x50fa50fa50fa50fa50fa50fa50fa50fa
def w199:=0x50ff505050ff505050ff505050ff5050
def w200:=0x5500f5f05500f5f05500f5f05500f5f0
def w201:=0x55555a5a55555a5a55555a5a55555a5a
def w202:=0x55ff50f055ff50f055ff50f055ff50f0
def w203:=0x5f5f0a0a5f5f0a0a5f5f0a0a5f5f0a0a
def w204:=0x5f5f50505f5f50505f5f50505f5f5050
def w205:=0x5f5f5a5a5f5f5a5a5f5f5a5a5f5f5a5a
def w206:=0x70707070707070707070707070707070
def w207:=0x88888888888888888888888888888888
def w208:=0x8888aaaa8888aaaa8888aaaa8888aaaa
def w209:=0x8aca8aca8aca8aca8aca8aca8aca8aca
def w210:=0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w211:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w212:=0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w213:=0xaa00faf0aa00faf0aa00faf0aa00faf0
def w214:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w215:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w216:=0xaaffa0f0aaffa0f0aaffa0f0aaffa0f0
def w217:=0xafafa0a0afafa0a0afafa0a0afafa0a0
def w218:=0xafafaf00afafaf00afafaf00afafaf00
def w219:=0xafafafaaafafafaaafafafaaafafafaa
def w220:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w221:=0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
def w222:=0xc000d500c000d500c000d500c000d500
def w223:=0xc0c0cacac0c0cacac0c0cacac0c0caca
def w224:=0xc0c0d0c0c0c0d0c0c0c0d0c0c0c0d0c0
def w225:=0xc0c0d5c0c0c0d5c0c0c0d5c0c0c0d5c0
def w226:=0xc4c0c4c0c4c0c4c0c4c0c4c0c4c0c4c0
def w227:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w228:=0xc8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0
def w229:=0xc8c8d8d8c8c8d8d8c8c8d8d8c8c8d8d8
def w230:=0xcaca8a8acaca8a8acaca8a8acaca8a8a
def w231:=0xcccc8080cccc8080cccc8080cccc8080
def w232:=0xcccc8800cccc8800cccc8800cccc8800
def w233:=0xcccc8a8acccc8a8acccc8a8acccc8a8a
def w234:=0xccccc000ccccc000ccccc000ccccc000
def w235:=0xcccccfcccccccfcccccccfcccccccfcc
def w236:=0xccccd0d0ccccd0d0ccccd0d0ccccd0d0
def w237:=0xcece8a8acece8a8acece8a8acece8a8a
def w238:=0xcfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0
def w239:=0xcfcc8a88cfcc8a88cfcc8a88cfcc8a88
def w240:=0xcfcc8f88cfcc8f88cfcc8f88cfcc8f88
def w241:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w242:=0xcfcfcf00cfcfcf00cfcfcf00cfcfcf00
def w243:=0xcfcfcfcccfcfcfcccfcfcfcccfcfcfcc
def w244:=0xd0c0d0d0d0c0d0d0d0c0d0d0d0c0d0d0
def w245:=0xddc8ddc8ddc8ddc8ddc8ddc8ddc8ddc8
def w246:=0xddccd0c0ddccd0c0ddccd0c0ddccd0c0
def w247:=0xddddd0d0ddddd0d0ddddd0d0ddddd0d0
def w248:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w249:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w250:=0xf050f050f050f050f050f050f050f050
def w251:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w252:=0xf0f0f5f0f0f0f5f0f0f0f5f0f0f0f5f0
def w253:=0xf0f0fefef0f0fefef0f0fefef0f0fefe
def w254:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w255:=0xf0ffa0aaf0ffa0aaf0ffa0aaf0ffa0aa
def w256:=0xf5f5a0a0f5f5a0a0f5f5a0a0f5f5a0a0
def w257:=0xf5f5f5f0f5f5f5f0f5f5f5f0f5f5f5f0
def w258:=0xfa00fafafa00fafafa00fafafa00fafa
def w259:=0xfaaafafafaaafafafaaafafafaaafafa
def w260:=0xfafa0a0afafa0a0afafa0a0afafa0a0a
def w261:=0xfafa5050fafa5050fafa5050fafa5050
def w262:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w263:=0xfafafa00fafafa00fafafa00fafafa00
def w264:=0xfafafaaafafafaaafafafaaafafafaaa
def w265:=0xfcfca8a8fcfca8a8fcfca8a8fcfca8a8
def w266:=0xff000000ff000000ff000000ff000000
def w267:=0xff00fc00ff00fc00ff00fc00ff00fc00
def w268:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w269:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w270:=0xffc0ffd0ffc0ffd0ffc0ffd0ffc0ffd0
def w271:=0xffccccccffccccccffccccccffcccccc
def w272:=0xffccffccffccffccffccffccffccffcc
def w273:=0xffff2020ffff2020ffff2020ffff2020
def w274:=0xffff50f0ffff50f0ffff50f0ffff50f0
def w275:=0xffff5a5affff5a5affff5a5affff5a5a
def w276:=0xffff7070ffff7070ffff7070ffff7070
def w277:=0xffffa0f0ffffa0f0ffffa0f0ffffa0f0
def w278:=0xffffafaaffffafaaffffafaaffffafaa
def w279:=0xffffccccffffccccffffccccffffcccc
def w280:=0xffffd0d0ffffd0d0ffffd0d0ffffd0d0
def w281:=0xffffe0e0ffffe0e0ffffe0e0ffffe0e0
def w282:=0xfffff2f2fffff2f2fffff2f2fffff2f2
def w283:=0xfffff5f0fffff5f0fffff5f0fffff5f0
def w284:=0xfffffaaafffffaaafffffaaafffffaaa
def w285:=0xfffffaf0fffffaf0fffffaf0fffffaf0
def w286:=0xffffffff00000000ffffffff00000000
def s1_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,4,s1_C.map (mkCut true s1_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w4,w3,w1],[1,2,4,3])]
noncomputable def s1_D2:=(BL s1_G2x0)
theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
theorem s1_L : LowN true s1_R s1_T 3 := lowSearchT s1_B s1_I2 63 (rfl)
def s2_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,5,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w4,w227],[1,2]),([w211,w3],[1,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w105,w4,w3],[1,2,5,3,0]),([w4,w7,w3],[1,2,4]),([w27,w4,w3],[3,4,2]),([w26,w4,w3],[3,4,1,5,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w4,w3,w1],[1,2,3,4,5,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x6060606060606060606060606060606
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,7,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (1,0)) (RL (1,4))) (RN (RL (2,6)) (RL (1,3)))) (RN (RN (RL (2,3)) (RL (1,5))) (RL (2,0)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0:=[([w26,w105],[1,2]),([w8,w74],[1,2])]
noncomputable def s3_D1:=(BL s3_G1x0)
theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := rfl
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0:=[([w26,w3,w1],[4,1,2,5,3,0]),([w3,w1,w8],[4,5,2,1,3,0]),([w4,w1,w74],[1,2,3,6,0]),([w105,w4,w1],[1,2,3,5,0])]
noncomputable def s3_D2:=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w4,w3,w1],[1,4,3,6,2,7,0])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x6fe06fe06fe06fe06fe06fe06fe06fe
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x55555555555555555555555555555555,3,[1,2,3]),(0x33333333333333333333333333333333,3,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s2_B s2_L rfl,mkSlice (w:=8) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s4_t : Tabs := (4,9,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (1,0)) (RL (4,0))) (RL (10,14))) (RN (RL (9,13)) (RL (2,0)))) (RN (RN (RL (9,11)) (RL (4,12))) (RN (RL (3,11)) (RL (10,11))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D3 : BTree StP := BL []
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := levelEmpty
noncomputable def s4_G4x0:=[([w4,w3,w46,w1,w2],[3,4,6,5,9,10,2,1])]
noncomputable def s4_D4:=(BL s4_G4x0)
theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
noncomputable def s4_G5x0:=[([w4,w3,w1,w2],[1,13,7,12,3,5,8,6,2,4,10,11,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 5 (rfl)
def s5_T : Nat := 0xbcbcbcbcbcbcbcbcbcbcbcbcbcbcbcbc
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,10,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RL (2,1)) (RL (2,0))) (RL (5,6))) (RN (RL (3,6)) (RL (5,1)))) (RN (RN (RN (RL (4,1)) (RL (7,6))) (RL (2,6))) (RN (RL (3,1)) (RL (4,6))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D0 : BTree StP := BL []
theorem s5_I0 : LevelNT true s5_T 0 s5_D0 := levelEmpty
noncomputable def s5_G1x0:=[([w206,w3],[1,3,2]),([w193,w1],[1,3,2])]
noncomputable def s5_D1:=(BL s5_G1x0)
theorem s5_C1x0 : K true s5_T s5_t 0 s5_D0 s5_G1x0 = true := rfl
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := (LL s5_B s5_W s5_I0 s5_C1x0)
noncomputable def s5_G2x0:=[([w27,w3,w1],[1,5,7,3,2,0]),([w19,w3,w1],[1,8,2]),([w207,w3,w1],[2,4,3,5,1,0]),([w137,w3,w1],[2,6,1])]
noncomputable def s5_D2:=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0:=[([w4,w3,w1],[9,10,6,7,4,8,0])]
noncomputable def s5_D3:=(BL s5_G3x0)
theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchT s5_B s5_I3 63 (rfl)
def s6_T : Nat := 0x3efe3efe3efe3efe3efe3efe3efe3efe
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s2_B s2_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s6_t : Tabs := (1,0,s6_C.map (mkCut true s6_Z),RE,RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D3 : BTree StP := BL []
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := levelEmpty
noncomputable def s6_G4x0:=[([w4,w3,w1,w2],[1])]
noncomputable def s6_D4:=(BL s6_G4x0)
theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
theorem s6_L : LowN true s6_R s6_T 5 := lowSearchT s6_B s6_I4 5 (rfl)
def s7_T : Nat := 0xbcfcbcfcbcfcbcfcbcfcbcfcbcfcbcfc
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s2_B s2_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s7_t : Tabs := (1,0,s7_C.map (mkCut true s7_Z),RE,RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w4,w3,w1,w2],[1])]
noncomputable def s7_D4:=(BL s7_G4x0)
theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,7,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D0 : BTree StP := BL []
theorem s8_I0 : LevelNT true s8_T 0 s8_D0 := levelEmpty
noncomputable def s8_G1x0:=[([w59,w1],[1,3]),([w3,w93],[1,3,2])]
noncomputable def s8_D1:=(BL s8_G1x0)
theorem s8_C1x0 : K true s8_T s8_t 0 s8_D0 s8_G1x0 = true := rfl
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := (LL s8_B s8_W s8_I0 s8_C1x0)
noncomputable def s8_G2x0:=[([w26,w3,w1],[2,3,1,5,0]),([w3,w1,w8],[2,3,4]),([w3,w46,w1],[4,5,2]),([w51,w3,w1],[4,5,3,1,0])]
noncomputable def s8_D2:=(BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0:=[([w4,w3,w1],[1,2,6,4,7,0])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 63 (rfl)
def s9_T : Nat := 0xbc00bc00bc00bc00bc00bc00bc00bc
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s3_B s3_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0:=[([w4,w3,w1,w2],[1])]
noncomputable def s9_D4:=(BL s9_G4x0)
theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchT s9_B s9_I4 5 (rfl)
def s10_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,8,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D0 : BTree StP := BL []
theorem s10_I0 : LevelNT true s10_T 0 s10_D0 := levelEmpty
noncomputable def s10_G1x0:=[([w248,w1],[1,2]),([w4,w220],[1,3,2])]
noncomputable def s10_D1:=(BL s10_G1x0)
theorem s10_C1x0 : K true s10_T s10_t 0 s10_D0 s10_G1x0 = true := rfl
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := (LL s10_B s10_W s10_I0 s10_C1x0)
noncomputable def s10_G2x0:=[([w4,w7,w1],[1,2,3,4,6,0]),([w11,w4,w1],[1,5,3]),([w4,w46,w1],[3,4,1]),([w137,w4,w1],[3,4,7,2,0])]
noncomputable def s10_D2:=(BL s10_G2x0)
set_option maxHeartbeats 0 in theorem s10_C2x0 : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := rfl
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_C2x0)
noncomputable def s10_G3x0:=[([w4,w3,w1],[1,2,4,6,8,5,0])]
noncomputable def s10_D3:=(BL s10_G3x0)
theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 63 (rfl)
def s11_T : Nat := 0x3ee03ee03ee03ee03ee03ee03ee03ee
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s10_B s10_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0:=[([w4,w3,w1,w2],[1])]
noncomputable def s11_D4:=(BL s11_G4x0)
theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchT s11_B s11_I4 5 (rfl)
def s12_T : Nat := 0x7aa07aa07aa07aa07aa07aa07aa07aa
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s12_B s10_B s10_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s12_t : Tabs := (1,0,s12_C.map (mkCut true s12_Z),RE,RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D3 : BTree StP := BL []
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := levelEmpty
noncomputable def s12_G4x0:=[([w4,w3,w1,w2],[1])]
noncomputable def s12_D4:=(BL s12_G4x0)
theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_C4x0)
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchT s12_B s12_I4 5 (rfl)
def s13_T : Nat := 0x3fdafa003fdafa003fdafa003fdafa
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,5,13),(4,0,16)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,2,4,3]),(0x550055005500550055005500550055,4,[2,4,1]),(0xff000000ff000000ff000000ff00,4,[1,0,2]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,2,4,1]),(0xffff0000ffff0000ffff0000ffff,5,[1,0,2,3]),(0xcc00cc00cc00cc00cc00cc00cc00cc,4,[0,2,4]),(0x3333000033330000333300003333,4,[0,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[1,0,2,4]),(0x33003300330033003300330033003300,4,[0,2,4]),(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0x55555555555555555555555555555555,5,[2,1,3,4]),(0x44444444444444444444444444444444,4,[2,3,4]),(0x3030303030303030303030303030303,3,[0,4,3]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,3,[0,4,3]),(0x11111111111111111111111111111111,3,[2,4,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s4_B s4_L rfl,mkSlice (w:=0) s13_B s2_B s2_L rfl,mkSlice (w:=8) s13_B s5_B s5_L rfl,mkSlice (w:=0) s13_B s6_B s6_L rfl,mkSlice (w:=0) s13_B s7_B s7_L rfl,mkSlice (w:=2) s13_B s8_B s8_L rfl,mkSlice (w:=0) s13_B s2_B s2_L rfl,mkSlice (w:=8) s13_B s9_B s9_L rfl,mkSlice (w:=8) s13_B s3_B s3_L rfl,mkSlice (w:=2) s13_B s11_B s11_L rfl,mkSlice (w:=0) s13_B s12_B s12_L rfl,mkSlice (w:=2) s13_B s10_B s10_L rfl,mkSlice (w:=0) s13_B s1_B s1_L rfl,mkSlice (w:=2) s13_B s1_B s1_L rfl,mkSlice (w:=0) s13_B s1_B s1_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (7,[(1,1,3)]))) (RN (RL (14,[])) (RL (6,[(2,0,2)])))) (RN (RN (RL (5,[(1,0,2)])) (RL (0,[(1,0,2),(1,1,2),(3,3,5)]))) (RL (11,[(3,1,2)])))) (RN (RN (RN (RL (2,[])) (RL (1,[(2,0,2),(3,3,1)]))) (RN (RL (6,[(0,1,2)])) (RL (8,[(1,1,2)])))) (RN (RN (RL (7,[])) (RL (3,[(1,0,2)]))) (RL (5,[(1,0,1)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (3,[(1,0,1)]))) (RN (RL (1,[(0,0,2)])) (RL (9,[(1,0,1)])))) (RN (RN (RL (4,[])) (RL (0,[(1,0,2)]))) (RL (2,[(0,0,2),(3,3,1)])))) (RN (RN (RN (RL (13,[])) (RL (1,[(2,1,2)]))) (RL (0,[(1,0,2),(2,4,3)]))) (RN (RN (RL (3,[])) (RL (0,[(1,0,2),(2,0,2)]))) (RL (0,[(1,1,2),(3,3,4)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (5,[(2,0,2)]))) (RN (RL (0,[(1,0,2),(0,3,4)])) (RL (4,[(0,1,3)])))) (RN (RN (RL (10,[])) (RL (0,[(2,0,2)]))) (RL (8,[(1,0,2)])))) (RN (RN (RN (RL (1,[])) (RL (3,[(1,0,1),(0,1,3)]))) (RL (2,[(3,0,1)]))) (RN (RN (RL (0,[])) (RL (4,[(2,2,3)]))) (RL (6,[(0,0,2)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (7,[(2,1,3)]))) (RN (RL (2,[(0,0,2)])) (RL (10,[(3,2,3)])))) (RN (RN (RL (9,[])) (RL (4,[(2,1,3)]))) (RL (1,[(0,1,2)])))) (RN (RN (RN (RL (8,[])) (RL (0,[(1,0,2),(1,1,2),(3,3,4)]))) (RL (0,[(1,0,1)]))) (RN (RN (RL (2,[(3,0,2)])) (RL (0,[(1,0,1),(0,0,1)]))) (RL (1,[(2,0,2)])))))))
def s13_t : Tabs := (53,61,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RN (RL (20,22)) (RL (15,10))) (RN (RL (6,2)) (RL (21,23)))) (RN (RN (RL (1,0)) (RL (19,2))) (RN (RL (17,25)) (RL (11,31))))) (RN (RN (RN (RL (9,13)) (RL (19,26))) (RN (RL (12,8)) (RL (11,27)))) (RN (RN (RL (9,25)) (RL (12,2))) (RN (RL (20,0)) (RL (7,8)))))) (RN (RN (RN (RN (RL (16,24)) (RL (3,23))) (RN (RL (19,23)) (RL (11,2)))) (RN (RN (RL (19,22)) (RL (19,24))) (RN (RL (11,10)) (RL (12,29))))) (RN (RN (RN (RL (7,22)) (RL (11,26))) (RN (RL (3,2)) (RL (1,25)))) (RN (RN (RL (9,24)) (RL (18,23))) (RL (14,10)))))) (RN (RN (RN (RN (RN (RL (5,13)) (RL (7,2))) (RN (RL (5,0)) (RL (4,8)))) (RN (RN (RL (4,0)) (RL (17,24))) (RN (RL (18,2)) (RL (3,8))))) (RN (RN (RN (RL (12,13)) (RL (15,31))) (RN (RL (7,23)) (RL (16,8)))) (RN (RN (RL (18,22)) (RL (18,26))) (RL (15,27))))) (RN (RN (RN (RN (RL (15,13)) (RL (14,30))) (RN (RL (6,22)) (RL (18,24)))) (RN (RN (RL (16,0)) (RL (21,22))) (RN (RL (12,25)) (RL (1,8))))) (RN (RN (RN (RL (12,28)) (RL (9,2))) (RN (RL (20,28)) (RL (12,0)))) (RN (RN (RL (9,8)) (RL (12,24))) (RL (1,2))))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D1 : BTree StP := BL []
theorem s13_I1 : LevelNT true s13_T 1 s13_D1 := levelEmpty
noncomputable def s13_G2x0:=[([w13,w109,w2],[4,1,9,2,3])]
noncomputable def s13_D2:=(BL s13_G2x0)
theorem s13_C2x0 : K true s13_T s13_t 1 s13_D1 s13_G2x0 = true := rfl
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := (LL s13_B s13_W s13_I1 s13_C2x0)
noncomputable def s13_G3x0:=[([w192,w15,w2,w0],[1,3,5,4,2,7,28,73]),([w20,w1,w37,w0],[1,10,4,5,7,15]),([w20,w1,w50,w0],[1,10,4,5,7,15]),([w20,w1,w2,w273],[1,16,3,10,7,15,2]),([w90,w1,w12,w0],[1,3,5,4,2,7,15,65])]
noncomputable def s13_G3x1:=[([w13,w14,w18,w1],[2,4,11,5,1,23,63]),([w13,w79,w3,w1],[3,1,2,4,11,5]),([w13,w7,w2,w56],[9,2,5,4,1,12,3,0]),([w14,w10,w28,w0],[3,15,7,18,1,4,11]),([w13,w14,w3,w15],[10,2,4,11,5,1,9]),([w109,w8,w2,w0],[1,9,4,2,3,7,63,0]),([w13,w41,w3,w15],[3,1,2,4,11,5]),([w135,w20,w1,w0],[3,5,7,15,10,76,74]),([w13,w20,w1,w2],[4,3,2,5,1,11,62,78]),([w13,w41,w18,w1],[3,1,2,4,11,5]),([w13,w10,w18,w2],[5,11,1,4,10,2,3]),([w13,w39,w4,w2],[4,1,3,2,62,64])]
noncomputable def s13_G3x2:=[([w147,w1,w2,w0],[1,11,2,3,18,73]),([w120,w1,w12,w0],[1,10,4,2,3,11]),([w147,w15,w2,w0],[1,11,4,2,3,18])]
noncomputable def s13_D3:=(BN (BN (BL s13_G3x0) (BL s13_G3x1)) (BL s13_G3x2))
set_option maxHeartbeats 0 in theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C3x1 : K true s13_T s13_t 2 s13_D2 s13_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C3x2 : K true s13_T s13_t 2 s13_D2 s13_G3x2 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LN (LN (LL s13_B s13_W s13_I2 s13_C3x0) (LL s13_B s13_W s13_I2 s13_C3x1)) (LL s13_B s13_W s13_I2 s13_C3x2))
noncomputable def s13_G4x0:=[([w229,w1,w2,w0,w5],[4,11,2,5,1,9,3,18,16,63,62]),([w171,w3,w8,w2,w0],[2,7,5,11,18,12,3,68]),([w10,w3,w8,w12,w0],[1,11,10,5,4,2,3,17,7,29,67]),([w13,w35,w3,w1,w2],[6,4,5,1,12,19,3,2]),([w21,w1,w2,w22,w5],[5,2,7,11,9,1,4,18,3,16,68,62]),([w14,w20,w4,w1,w0],[10,2,1,3,36,13,5,66])]
noncomputable def s13_G4x1:=[([w13,w3,w15,w2,w5],[1,10,2,7,3,12,4,11,5,26,6,0]),([w3,w15,w8,w12,w0],[1,2,3,7,12,5,11,9,23,4,18]),([w14,w3,w15,w8,w0],[2,1,3,7,5,10,11,4,27,14,0]),([w32,w35,w1,w2,w0],[4,5,1,6,3,2,8,13,62,63,65]),([w170,w4,w3,w1,w2],[6,5,4,1,19,3,9,11,2,72,76,74]),([w13,w41,w4,w3,w1],[2,6,4,5,14,1,3,7,8]),([w116,w1,w2,w0,w5],[1,11,2,5,9,3,63,18,16,12,66]),([w13,w3,w1,w12,w9],[1,11,5,4,3,2,12,26,29,76,0]),([w82,w7,w2,w0,w9],[3,1,4,2,5,7,28,18,17,9,16,12])]
noncomputable def s13_G4x2:=[([w13,w32,w1,w2,w5],[4,11,3,7,12,6,5,2,62]),([w13,w18,w1,w2,w5],[3,7,11,5,26,4,1,2,12,62,0]),([w14,w18,w1,w8,w0],[3,1,2,7,11,5,27,4,16,10,0]),([w189,w4,w1,w2,w0],[4,23,5,8,6,3,2,13,73,76]),([w191,w4,w1,w2,w0],[4,5,6,8,23,2,3,68,7,76]),([w78,w11,w1,w43,w5],[6,3,11,17,1,95,7,62,102,66]),([w63,w1,w12,w0,w9],[5,11,1,4,2,3,10,16,12,65])]
noncomputable def s13_G4x3:=[([w27,w7,w2,w0,w9],[3,1,4,2,5,7,28,18,17,9,16,12]),([w188,w1,w8,w2,w0],[1,2,3,7,4,11,5,23,41,63,78]),([w240,w1,w2,w0,w5],[10,2,11,43,9,67,63,12,69]),([w21,w1,w12,w0,w9],[5,11,1,4,2,3,23,10,16,12]),([w239,w1,w2,w0,w5],[10,2,11,1,15,21,7,9,6,63,62]),([w16,w10,w3,w12,w0],[1,2,3,4,9,11,5,7]),([w3,w15,w40,w2,w0],[1,2,3,7,12,4,11,5,9,63,68])]
noncomputable def s13_G4x4:=[([w10,w18,w8,w2,w0],[5,10,11,1,4,2,3,18,7,63,0]),([w13,w3,w1,w2,w5],[2,7,5,1,12,11,6,4,3,26]),([w13,w3,w1,w12,w5],[1,11,7,5,4,12,2,3,26,29,6,67]),([w3,w1,w2,w61,w22],[18,1,4,11,2,3,8,64]),([w116,w1,w2,w0,w9],[2,5,11,1,4,3,18,9,16,12,73]),([w13,w3,w15,w2,w9],[1,3,11,5,4,2,12,26,29,64,0]),([w13,w42,w1,w2,w5],[4,11,3,7,26,6,5,1,2]),([w13,w3,w1,w37,w5],[1,11,2,7,12,5,6,4,26,66]),([w45,w3,w1,w12,w0],[9,2,12,5,14,1,4,3,7]),([w35,w3,w1,w37,w0],[9,5,3,1,4,17,8,15,74,72]),([w88,w1,w95,w2,w0],[7,11,5,1,4,8,10,65,26,69,64])]
noncomputable def s13_G4x5:=[([w16,w10,w18,w2,w0],[1,2,3,4,11,5,7,62]),([w25,w4,w146,w1,w0],[2,1,32,8,21,14,6,7,68,71,69])]
noncomputable def s13_G4x6:=[([w13,w14,w4,w3,w1],[2,6,4,3,1,5,14,7,67]),([w25,w4,w59,w1,w0],[2,1,32,8,13,6,67,69,64]),([w21,w1,w2,w55,w5],[10,3,11,1,9,8,66,5,65,63,62]),([w89,w20,w1,w0,w5],[10,5,7,15,9,20,84]),([w21,w1,w37,w0,w5],[10,3,11,1,4,5,9,12,62,65,69]),([w21,w1,w50,w0,w5],[10,3,11,1,4,5,9,12,62,65,69]),([w10,w28,w2,w0,w5],[2,4,3,1,5,10,11,18,20,63,64,0]),([w63,w15,w2,w0,w9],[2,5,11,1,4,3,18,9,16,12,68])]
noncomputable def s13_G4x7:=[([w21,w15,w2,w0,w9],[2,5,11,1,4,3,18,9,16,12,68]),([w13,w18,w1,w2,w9],[3,1,11,5,4,2,12,26,73,0]),([w63,w1,w37,w0,w5],[10,1,3,11,4,9,5,12,62,65,69]),([w4,w3,w1,w154,w0],[9,1,5,14,4,2,3,7,12]),([w42,w35,w1,w2,w0],[4,5,1,6,3,2,8,15,62,63,65]),([w34,w244,w1,w2,w0],[16,25,7,13,1,5,18,3,10,2,62,63,74])]
noncomputable def s13_G4x8:=[([w20,w1,w8,w2,w0],[1,3,2,7,13,63,4,78,62,0]),([w41,w32,w4,w1,w0],[1,2,3,6,5,4,8,13,11,69]),([w39,w19,w4,w2,w0],[1,4,24,2,8,22,6]),([w10,w18,w124,w2,w0],[5,3,7,39,1,4,10,65,18,21])]
noncomputable def s13_G4x9:=[([w112,w7,w8,w2,w0],[3,28,12,25,4,1,63]),([w90,w4,w1,w2,w0],[4,17,3,2,8,5,13,63,76]),([w4,w121,w2,w0,w6],[9,2,4,1,3,5,7,8,17,63,65,64]),([w20,w30,w1,w2,w0],[1,10,36,21,7,13,69,65,78]),([w20,w1,w12,w0],[10,1,7,15,3,5,2,91,65,66,84]),([w67,w20,w1,w2,w0],[10,1,21,7,15,36,66,69,79,65]),([w7,w1,w12,w0,w9],[3,7,15,2,11,1,4,10,16,12,0]),([w14,w28,w1,w0,w5],[1,5,2,3,7,15,16,10,36,84,65,0]),([w4,w7,w2,w96,w6],[9,2,4,1,13,3,16,6,17,65]),([w4,w7,w37,w0,w6],[9,2,4,1,3,5,10,7,28,17,12]),([w4,w7,w153,w0,w6],[9,2,4,1,3,6,7,28,17,12,65,69])]
noncomputable def s13_G4x10:=[([w13,w4,w7,w2,w6],[3,4,1,5,12,2,62,64,0]),([w83,w1,w2,w0,w5],[1,10,5,7,13,62,65,69,63,78]),([w17,w20,w1,w2,w5],[5,10,2,1,62,20,36,78,66]),([w236,w1,w2,w0,w5],[1,11,2,5,9,3,63,18,16,12,66]),([w69,w3,w2,w0,w9],[1,2,5,11,4,3,16,10,12,65]),([w7,w1,w2,w22,w5],[20,16,3,2,1,4,5,11,62,63]),([w28,w1,w2,w0,w5],[3,1,5,2,16,7,15,18,63,66,62,65]),([w28,w2,w0,w5,w6],[2,1,9,3,5,66,10,16,20,15,62,70,63]),([w28,w1,w12,w0,w5],[4,5,1,3,2,9,10,7,15,18,16,12,79]),([w13,w41,w3,w1,w5],[2,1,5,7,6,11,4,12,66,0]),([w10,w4,w28,w2,w0],[18,2,20,3,1,4,5,14,7,63])]
noncomputable def s13_G4x11:=[([w13,w3,w1,w2,w75],[2,5,1,26,6,11,3,43,62,73]),([w13,w10,w3,w2,w5],[1,10,2,5,7,11,6,4,3,12,29,0]),([w121,w1,w2,w0,w5],[3,1,10,5,7,15,16,63,62,65]),([w7,w1,w2,w55,w5],[9,36,7,15,1,4,10,5,11]),([w7,w1,w37,w0,w5],[3,4,10,1,9,5,7,15,11,12,69,0]),([w7,w1,w50,w0,w5],[3,4,10,1,5,7,15,11,12,64,65,69,0]),([w225,w1,w2,w0,w5],[1,10,3,5,7,15,62,40,12,63,65]),([w143,w15,w2,w0,w9],[3,7,28,2,11,1,4,18,9,16,12,0]),([w224,w1,w2,w0,w5],[3,1,10,5,7,15,16,63,62,65]),([w39,w31,w4,w2,w0],[4,1,2,3,8,22,6])]
noncomputable def s13_G4x12:=[([w39,w4,w8,w2,w0],[4,3,2,8,63,7,28,62,67,64,0]),([w13,w36,w11,w4,w2],[3,2,4,1,12,19,13,62,64,0]),([w20,w29,w1,w2,w0],[1,5,7,13,10,66,2]),([w24,w20,w1,w2,w0],[3,1,5,4,2,6,10,20,7,15,88,64,0]),([w14,w20,w1,w0],[88,1,3,2,16,7,15,10,5,79]),([w7,w15,w2,w0,w9],[3,5,1,4,2,11,17,7,28,18,9,16,12])]
noncomputable def s13_G4x13:=[([w41,w42,w4,w1,w0],[1,2,3,4,5,6,8,13,11,69]),([w4,w83,w2,w0,w6],[9,2,1,8,5,66,40,7,17,25,12,78,65]),([w89,w20,w1,w2,w0],[10,15,7,5,3,58,88,76]),([w20,w222,w1,w2,w0],[10,38,15,21,1,3,40,9,7,74,79]),([w20,w47,w1,w2,w0],[4,38,15,3,10,65,5,2,7,61]),([w44,w20,w1,w2,w0],[16,1,15,7,5,3,10,2,45]),([w100,w20,w1,w0,w5],[10,15,5,7,2,3,20,79,69]),([w28,w1,w2,w0,w9],[3,7,15,2,11,1,4,18,16,12,62,65]),([w20,w4,w1,w12,w0],[1,10,20,13,5,66,78,62]),([w79,w4,w3,w1,w0],[2,1,3,4,14,5,7,20,16]),([w168,w4,w3,w1,w0],[3,1,6,19,21,4,8,7,74])]
noncomputable def s13_G4x14:=[([w13,w14,w3,w1,w5],[1,11,7,5,4,6,2,3,12,67,0]),([w28,w15,w2,w0,w5],[1,3,10,2,5,4,18,9,16,12,63]),([w10,w18,w28,w2,w0],[3,15,7,5,18,11,1,43,21,10,65]),([w4,w28,w2,w0,w6],[9,2,4,1,3,5,7,20,63,78,65,64]),([w16,w39,w4,w2,w6],[2,9,6,4,1,3,35,57,62]),([w16,w25,w4,w7,w6],[9,1,4,6,2,3,12,57,69])]
noncomputable def s13_G4x15:=[([w3,w1,w2,w0,w275],[18,1,4,11,2,3,12]),([w13,w52,w1,w2,w5],[3,7,5,1,12,11,6,4,2,41]),([w183,w1,w2,w0,w5],[4,11,2,5,1,6,23,3,78]),([w13,w21,w1,w2,w5],[3,7,5,11,12,6,4,1,2,26]),([w135,w28,w1,w0,w5],[5,2,16,15,7,3,10,1,18,12,66,65,0]),([w18,w15,w2,w0,w9],[2,11,5,1,4,3,34,23,27,26,64]),([w3,w1,w154,w0,w5],[5,1,3,11,4,9,23,18,12,62,74]),([w115,w1,w2,w22,w5],[5,1,2,9,11,4,3,18,16,7,68,62]),([w24,w17,w14,w3,w1],[1,3,2,4,11,5,6,20,36,8,10]),([w4,w53,w1,w37,w0],[4,9,5,2,12,1,10,8,7,69,65])]
noncomputable def s13_G4x16:=[([w3,w1,w2,w22,w5],[5,1,2,9,11,4,3,18,16,7,68,72]),([w7,w8,w2,w0,w56],[2,4,9,1,3,5,7,18,63,99,0]),([w7,w1,w8,w12,w0],[2,7,12,3,11,4,1,10,93]),([w3,w1,w12,w22,w5],[5,1,7,11,4,9,23,18,3,2,16,67]),([w10,w62,w1,w2,w0],[3,2,7,15,11,18,4,1,62]),([w33,w15,w1,w2,w0],[1,3,2,7,15,64,11]),([w14,w3,w15,w0,w9],[4,5,11,1,2,3,9,10,27,33,0]),([w13,w63,w1,w2,w5],[4,3,7,5,12,11,6,1,2,26]),([w79,w3,w1,w0,w9],[4,5,11,1,2,3,16,27,33,76,0]),([w3,w1,w50,w22,w5],[5,1,2,9,11,4,7,18,16,68,66,67])]
noncomputable def s13_G4x17:=[([w3,w1,w12,w0,w9],[1,5,11,4,2,3,9,10,16,12,65]),([w100,w20,w1,w0],[10,15,7,2,3,16,88,4,5,79]),([w3,w1,w125,w0,w9],[1,2,5,11,4,9,3,10,16,12,73]),([w10,w18,w2,w0,w9],[2,1,5,11,4,3,18,10,21,73,0]),([w14,w18,w1,w0,w9],[4,5,11,1,2,3,23,16,10,0]),([w167,w3,w1,w0,w5],[10,11,1,4,67,6,70]),([w81,w3,w2,w0,w9],[1,2,11,5,4,18,3,33,29,64]),([w14,w42,w1,w0,w5],[1,5,11,2,27,6,66,8,63,65]),([w42,w1,w12,w0,w9],[11,5,1,4,2,3,9,17,27,26]),([w3,w1,w50,w0,w9],[1,2,5,11,4,3,16,10,12,65]),([w117,w1,w2,w0,w9],[1,2,5,11,4,3,27,10,12,64,76]),([w3,w149,w2,w0,w9],[1,2,5,11,4,3,16,10,12,65]),([w81,w4,w3,w2,w0],[5,1,4,18,2,3,8,12,7,28,71,73])]
noncomputable def s13_G4x18:=[([w100,w20,w4,w1,w0],[10,13,20,2,3,5,4,69,76])]
noncomputable def s13_G4x19:=[([w64,w1,w2,w0,w9],[1,2,5,11,4,9,10,8,7,12,69]),([w18,w1,w2,w0,w9],[2,11,5,1,4,3,10,27,26,64,65]),([w3,w15,w2,w22,w5],[1,10,3,7,2,9,5,11,4,18,16,68]),([w20,w19,w1,w2,w0],[1,3,20,15,24,4,5,63,78]),([w10,w11,w1,w12,w0],[3,2,15,7,11,10,4,1,0]),([w18,w1,w37,w0,w9],[11,5,1,4,2,3,9,10,27,26]),([w41,w18,w1,w0,w9],[4,5,11,1,2,3,16,21,65,0]),([w18,w1,w12,w0,w9],[11,5,1,4,2,3,9,10,27,26]),([w41,w42,w1,w0,w5],[1,5,2,11,6,3,27,66,8,65]),([w58,w1,w2,w0,w9],[1,2,5,11,4,3,16,18,12,65]),([w79,w3,w1,w12,w0],[7,15,5,11,1,4,3]),([w79,w3,w1,w0,w5],[3,5,1,11,4,16,67,27,33,20]),([w10,w70,w1,w12,w0],[3,2,15,7,1,9,11,10,17,4])]
noncomputable def s13_G4x20:=[([w83,w1,w8,w2,w0],[4,25,7,12,2,63,78,65,69]),([w10,w3,w2,w22,w5],[1,10,3,11,5,18,4,20,2,8,64]),([w14,w3,w1,w22,w5],[4,5,11,1,16,8,3,2,9,27]),([w4,w246,w1,w2,w0],[4,5,9,2,12,8,10,16,7,75,68,76])]
noncomputable def s13_G4x21:=[([w87,w14,w3,w1,w5],[1,10,7,11,4,8,27,2,5,71,65]),([w3,w15,w2,w0,w9],[1,2,5,11,4,3,9,18,16,12,68]),([w187,w1,w2,w0,w5],[1,11,2,5,6,23,3,66,8]),([w17,w14,w21,w1,w5],[10,11,5,63,62,12,36,67,66,69]),([w42,w15,w2,w0,w9],[2,11,5,1,4,3,34,23,27,26,64]),([w3,w15,w37,w0,w9],[1,5,11,4,2,3,9,23,18,16,12]),([w3,w15,w12,w0,w9],[1,5,11,4,2,3,9,23,18,16,12]),([w58,w1,w126,w0,w5],[5,1,2,11,16,3,66,18,12,68,65]),([w115,w1,w50,w0,w5],[10,1,3,11,4,9,5,12,62,65,69]),([w3,w1,w126,w22,w5],[5,1,2,9,11,4,7,18,16,66,68])]
noncomputable def s13_G4x22:=[([w3,w71,w2,w0,w9],[4,3,5,11,44,9,2,18,16,12,73]),([w14,w32,w1,w0,w5],[1,5,11,4,2,27,6,8,63,65]),([w18,w1,w2,w22,w5],[11,2,5,20,27,1,4,3,64]),([w14,w3,w1,w43,w5],[11,7,1,3,27,6,2,101,63,67,65]),([w3,w150,w2,w0,w9],[1,2,5,11,4,3,16,18,12,65]),([w41,w3,w15,w0,w9],[4,5,11,1,2,3,9,16,27,33,0]),([w81,w3,w2,w0,w5],[11,1,2,10,4,3,18,33,28]),([w10,w3,w12,w0,w9],[1,11,5,4,2,3,10,17,33,29,76]),([w14,w58,w1,w0,w5],[1,5,11,2,27,63,17,36,66,65,69]),([w58,w1,w2,w22,w5],[5,1,2,9,11,4,3,18,16,7,68,63]),([w140,w3,w95,w2,w0],[1,7,28,9,5,11,4,16,18,12,68])]
noncomputable def s13_G4x23:=[([w4,w63,w1,w37,w0],[4,9,5,2,12,1,10,8,7,69,65]),([w20,w1,w12,w0,w5],[10,5,7,15,1,9,84,20]),([w28,w1,w270,w0,w5],[7,9,15,2,3,21,4,5,18,16,12,67,88]),([w245,w1,w8,w2,w0],[4,7,12,11,5,9,1,8,69,78]),([w20,w1,w12,w2,w0],[1,10,7,15,5,66,3]),([w18,w116,w1,w2,w0],[5,11,3,15,7,1,9,16,27,65]),([w89,w20,w1,w0],[10,7,15,5,3,2,1,88,65,91]),([w39,w4,w2,w0,w9],[3,1,4,2,7,28,9,17,31,63,0]),([w90,w4,w2,w0,w6],[4,3,1,2,17,5,7,28,13])]
noncomputable def s13_G4x24:=[([w20,w28,w1,w2,w0],[3,7,15,5,16,1,18,10,2,65,88,0]),([w119,w33,w1,w2,w5],[10,2,11,3,63,6,70]),([w13,w34,w3,w1,w2],[7,12,1,5,6,11,4,26,74]),([w90,w1,w2,w0,w5],[1,3,5,17,7,15,6,8,62,66,0]),([w52,w1,w8,w12,w0],[2,7,12,3,4,5,11,1,10,65]),([w21,w1,w8,w12,w0],[1,2,3,7,12,5,11,9,23,4,10]),([w20,w1,w2,w0,w9],[3,7,15,1,5,11,4,2,10,73,88,0]),([w14,w20,w1,w0,w5],[10,2,1,3,5,7,15,36,66,79,69]),([w89,w20,w4,w1,w0],[10,20,13,5,49,78,62,67,74]),([w14,w4,w28,w1,w0],[2,16,22,13,1,4,5,86,64]),([w13,w7,w1,w2,w5],[3,7,12,6,2,4,1,11,5,62,0]),([w17,w14,w7,w1,w5],[4,10,5,1,2,3,12,11,8,36,69])]
noncomputable def s13_G4x25:=[([w26,w20,w1,w2,w0],[25,7,13,2,1,9,5,4,10,63]),([w20,w15,w1,w2,w0],[1,3,2,7,15,64,4,5]),([w10,w113,w1,w12,w0],[3,15,7,2,1,5,10,17,4,65]),([w4,w7,w23,w0,w9],[1,4,3,5,7,28,9,17,21,12]),([w16,w4,w7,w23,w6],[9,6,1,4,2,3,35,13,65]),([w209,w57,w1,w2,w0],[2,12,7,3,1,64,78,69])]
noncomputable def s13_G4x26:=[([w120,w1,w2,w0,w5],[1,10,2,11,3,6,63,8,0]),([w14,w70,w1,w0,w5],[1,10,11,2,66,6,16,8,63,65]),([w39,w4,w1,w23,w0],[4,9,8,6,17,65,7,35,64,62]),([w16,w4,w83,w2,w0],[9,2,1,5,13,12,8,66,40,65,78]),([w33,w1,w2,w0,w5],[10,2,11,3,1,70,6,63]),([w24,w33,w1,w2,w0],[3,2,1,18,11,4,10,6,8,70,0]),([w33,w1,w12,w0,w5],[10,11,2,3,1,6,66,65,98]),([w10,w49,w2,w0,w5],[3,2,4,11,1,10,5,34,6,8,62,64]),([w14,w49,w1,w0,w5],[1,11,3,2,16,6,15,9,10,7,8,66]),([w132,w4,w3,w1,w0],[2,9,1,5,14,4,20,7,71,64]),([w25,w42,w4,w1,w0],[1,2,23,5,4,8,13,6,68,63,69])]
noncomputable def s13_G4x27:=[([w109,w4,w1,w2,w0],[2,9,20,3,64,72,7,78,76,74,0]),([w114,w1,w2,w0,w5],[4,10,2,11,1,3,6,9,90,63]),([w237,w1,w2,w0,w5],[10,2,11,1,3,70,6,66,63]),([w14,w59,w1,w0,w5],[10,11,1,67,66,6,16]),([w14,w62,w1,w0,w5],[10,11,2,63,5,6,36,66,67,65]),([w33,w1,w12,w0],[9,10,2,3,15,1,11,7,70,98]),([w4,w33,w1,w12,w0],[10,2,3,13,1,14,66,11,18,7,98]),([w138,w34,w1,w2,w0],[10,2,11,7,8,25,24,6,73]),([w4,w120,w1,w2,w0],[10,3,2,8,13,6,1,18,62]),([w10,w20,w1,w2,w0],[2,15,7,3,1,5,10,18,4,73]),([w16,w28,w2,w0,w5],[1,3,5,2,9,66,7,16,12,63,62]),([w33,w148,w1,w2,w0],[2,10,11,3,63,24])]
noncomputable def s13_G4x28:=[([w25,w32,w4,w1,w0],[1,2,23,5,4,8,13,6,64,63,69]),([w16,w4,w7,w2,w55],[9,5,4,1,2,3,8,16,62]),([w33,w1,w2,w43,w5],[3,15,11,17,2,6,70,1]),([w233,w1,w2,w0,w5],[10,2,11,1,3,70,6,66,63]),([w190,w4,w1,w2,w0],[1,5,9,20,13,10,72,42,78]),([w14,w11,w1,w43,w5],[2,16,6,3,15,7,65,101,66]),([w17,w14,w3,w15,w1],[3,1,2,7,16,4,10,8,36,17,5]),([w49,w4,w1,w12,w0],[9,12,2,4,1,14,22,10,11,78,64])]
noncomputable def s13_G4x29:=[([w13,w64,w1,w2,w0],[5,11,1,4,2,25,7]),([w13,w18,w1,w2,w0],[4,2,3,11,5,1,7]),([w13,w58,w1,w2,w0],[2,5,11,1,4,3,7]),([w10,w64,w1,w2,w0],[1,2,25,7,13,9,5,10,17,4,73]),([w10,w18,w1,w2,w0],[3,1,2,7,15,5,10,18,4,73,62]),([w10,w18,w1,w12,w0],[3,15,7,1,2,5,23,10,18,4,79]),([w81,w3,w1,w2,w0],[18,1,2,3,7,15,5,10,34,4,75,73]),([w10,w58,w1,w2,w0],[3,1,2,7,15,5,18,10,4,73,64]),([w107,w4,w3,w1,w23],[6,1,9,4,29,30,66]),([w104,w88,w1,w2,w0],[1,2,25,7,13,5,10,18,4,73,62]),([w62,w20,w1,w2,w0],[3,7,2,15,16,1,5,11,10,62,65,0])]
noncomputable def s13_G4x30:=[([w13,w3,w71,w2,w0],[2,5,11,4,44,3,7]),([w13,w3,w1,w2,w22],[5,11,9,2,4,1,3,7,72]),([w13,w3,w15,w2,w0],[11,5,2,4,1,3,7]),([w136,w39,w4,w1,w0],[9,20,6,17,2,3,1,12,7,35,74,65])]
noncomputable def s13_G4x31:=[([w13,w3,w1,w2,w56],[9,2,7,1,11,12,3,6,4,26,0]),([w136,w39,w4,w0,w6],[9,6,20,8,7,35,92,65]),([w160,w3,w1,w2,w0],[18,1,2,11,4,3,8,64,73,71,76,74]),([w99,w3,w1,w2,w5],[7,5,1,9,11,6,4,23,66]),([w16,w3,w1,w23,w5],[1,23,6,4,66,11,82]),([w81,w3,w15,w2,w0],[3,28,7,1,2,5,9,18,34,4,68]),([w99,w3,w1,w12,w5],[1,7,5,11,4,9,2,3,23,29,6,66]),([w10,w49,w4,w2,w0],[2,3,8,6,1,4,5,7,64,62,78])]
noncomputable def s13_G4x32:=[([w13,w3,w1,w2,w76],[9,5,1,12,11,6,4,15,26]),([w13,w3,w1,w2,w55],[9,2,12,5,11,1,4,3,74]),([w13,w3,w1,w12,w0],[2,5,11,1,4,3,7]),([w13,w3,w1,w50,w0],[3,5,11,1,4,2,7]),([w10,w3,w1,w125,w0],[3,1,2,7,15,9,5,10,17,4,73]),([w10,w3,w1,w12,w0],[1,2,3,7,15,9,5,10,17,4,65]),([w10,w3,w1,w50,w0],[3,1,2,7,15,5,10,17,4,64,65]),([w10,w117,w1,w2,w0],[3,1,2,7,15,9,5,10,17,4,73])]
noncomputable def s13_G4x33:=[([w62,w1,w2,w0,w9],[2,3,7,5,1,4,11,28,10,16,12,65,0]),([w10,w28,w1,w2,w0],[3,7,15,2,5,10,4,1,0]),([w31,w4,w7,w23,w0],[4,1,3,5,8,22,6]),([w35,w59,w1,w2,w0],[10,3,6,1,8,13,2,67,62,66]),([w14,w4,w33,w1,w0],[2,3,10,19,8,6,7,67,66]),([w4,w223,w2,w0,w6],[1,3,6,2,10,62,7,28,18,21,12,66]),([w39,w4,w23,w0,w6],[9,6,4,1,2,3,7,28,31,35,65]),([w11,w15,w2,w0,w9],[2,3,11,6,1,4,10,34,9,16,12]),([w49,w1,w12,w0,w5],[4,11,1,2,3,9,10,15,7,34,12,70,69]),([w14,w10,w18,w1,w0],[2,4,3,7,15,1,16,5,10,84,0]),([w138,w4,w1,w2,w0],[1,10,24,8,6,25,13,18,2,72,75])]
noncomputable def s13_G4x34:=[([w49,w1,w2,w276,w5],[2,6,9,3,7,15,62]),([w62,w15,w2,w0,w9],[2,3,28,7,5,1,4,34,9,16,12,0]),([w11,w1,w2,w22,w5],[8,9,2,3,1,4,11,5,63,62]),([w20,w27,w1,w2,w0],[4,2,3,20,15,63,5,7,67,62]),([w4,w7,w2,w61,w6],[3,6,1,4,10,13,2,17,64,62]),([w10,w7,w1,w12,w0],[3,15,7,2,5,17,4,1,0]),([w11,w1,w12,w0,w9],[2,3,15,7,5,1,4,17,16,12,0]),([w49,w15,w2,w0,w5],[1,2,10,3,11,6,9,16,12,62]),([w35,w70,w1,w2,w0],[1,10,3,6,2,8,15,63,65,62])]
noncomputable def s13_G4x35:=[([w205,w3,w1,w2,w0],[8,18,1,4,11,2,3,12,71]),([w19,w33,w1,w2,w0],[1,3,8,24,15,64,2,63]),([w13,w27,w7,w2,w0],[5,2,4,1,3,18,9,28,12,0]),([w17,w49,w1,w2,w5],[2,3,12,8,7,15,4,78,75]),([w10,w21,w1,w12,w0],[3,15,7,1,2,9,5,10,34,4,70]),([w10,w18,w2,w0,w6],[23,3,1,11,2,4,10,18,21,15,62]),([w101,w10,w3,w12,w0],[4,7,15,1,9,5,11,2,65]),([w201,w3,w1,w2,w0],[8,18,1,4,14,2,3,12,71]),([w13,w25,w4,w3,w1],[2,8,6,4,3,1,13,5,14]),([w230,w1,w54,w2,w0],[2,11,10,3,12,7,1,73,66]),([w78,w3,w1,w43,w5],[1,11,9,3,39,6,95,102,62,63,67,66])]
noncomputable def s13_G4x36:=[([w14,w33,w1,w0,w5],[10,11,2,63,70,8,67,66]),([w10,w3,w12,w128,w0],[9,1,15,5,7,4,10,17,3,29,65]),([w13,w11,w1,w2,w5],[3,7,12,6,2,4,5,62,78]),([w132,w3,w1,w0,w5],[3,5,1,11,4,9,67,23,33,20]),([w13,w69,w3,w2,w0],[2,5,11,1,4,3,7]),([w13,w48,w29,w3,w1],[4,5,11,1,2,7,16,9,25]),([w10,w3,w12,w0,w6],[9,1,2,11,4,3,10,17,33,15])]
noncomputable def s13_D4:=(BN (BN (BN (BN (BN (BN (BL s13_G4x0) (BL s13_G4x1)) (BN (BL s13_G4x2) (BL s13_G4x3))) (BN (BN (BL s13_G4x4) (BL s13_G4x5)) (BN (BL s13_G4x6) (BL s13_G4x7)))) (BN (BN (BN (BL s13_G4x8) (BL s13_G4x9)) (BL s13_G4x10)) (BN (BN (BL s13_G4x11) (BL s13_G4x12)) (BN (BL s13_G4x13) (BL s13_G4x14))))) (BN (BN (BN (BN (BL s13_G4x15) (BL s13_G4x16)) (BN (BL s13_G4x17) (BL s13_G4x18))) (BN (BN (BL s13_G4x19) (BL s13_G4x20)) (BN (BL s13_G4x21) (BL s13_G4x22)))) (BN (BL s13_G4x23) (BL s13_G4x24)))) (BN (BN (BN (BN (BL s13_G4x25) (BL s13_G4x26)) (BN (BL s13_G4x27) (BL s13_G4x28))) (BN (BN (BL s13_G4x29) (BL s13_G4x30)) (BN (BL s13_G4x31) (BL s13_G4x32)))) (BN (BN (BL s13_G4x33) (BL s13_G4x34)) (BN (BL s13_G4x35) (BL s13_G4x36)))))
set_option maxHeartbeats 0 in theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x1 : K true s13_T s13_t 3 s13_D3 s13_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x2 : K true s13_T s13_t 3 s13_D3 s13_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x3 : K true s13_T s13_t 3 s13_D3 s13_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x4 : K true s13_T s13_t 3 s13_D3 s13_G4x4 = true := rfl
theorem s13_C4x5 : K true s13_T s13_t 3 s13_D3 s13_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x6 : K true s13_T s13_t 3 s13_D3 s13_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x7 : K true s13_T s13_t 3 s13_D3 s13_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x8 : K true s13_T s13_t 3 s13_D3 s13_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x9 : K true s13_T s13_t 3 s13_D3 s13_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x10 : K true s13_T s13_t 3 s13_D3 s13_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x11 : K true s13_T s13_t 3 s13_D3 s13_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x12 : K true s13_T s13_t 3 s13_D3 s13_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x13 : K true s13_T s13_t 3 s13_D3 s13_G4x13 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x14 : K true s13_T s13_t 3 s13_D3 s13_G4x14 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x15 : K true s13_T s13_t 3 s13_D3 s13_G4x15 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x16 : K true s13_T s13_t 3 s13_D3 s13_G4x16 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x17 : K true s13_T s13_t 3 s13_D3 s13_G4x17 = true := rfl
theorem s13_C4x18 : K true s13_T s13_t 3 s13_D3 s13_G4x18 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x19 : K true s13_T s13_t 3 s13_D3 s13_G4x19 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x20 : K true s13_T s13_t 3 s13_D3 s13_G4x20 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x21 : K true s13_T s13_t 3 s13_D3 s13_G4x21 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x22 : K true s13_T s13_t 3 s13_D3 s13_G4x22 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x23 : K true s13_T s13_t 3 s13_D3 s13_G4x23 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x24 : K true s13_T s13_t 3 s13_D3 s13_G4x24 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x25 : K true s13_T s13_t 3 s13_D3 s13_G4x25 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x26 : K true s13_T s13_t 3 s13_D3 s13_G4x26 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x27 : K true s13_T s13_t 3 s13_D3 s13_G4x27 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x28 : K true s13_T s13_t 3 s13_D3 s13_G4x28 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x29 : K true s13_T s13_t 3 s13_D3 s13_G4x29 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x30 : K true s13_T s13_t 3 s13_D3 s13_G4x30 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x31 : K true s13_T s13_t 3 s13_D3 s13_G4x31 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x32 : K true s13_T s13_t 3 s13_D3 s13_G4x32 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x33 : K true s13_T s13_t 3 s13_D3 s13_G4x33 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x34 : K true s13_T s13_t 3 s13_D3 s13_G4x34 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x35 : K true s13_T s13_t 3 s13_D3 s13_G4x35 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x36 : K true s13_T s13_t 3 s13_D3 s13_G4x36 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LN (LN (LN (LN (LN (LN (LL s13_B s13_W s13_I3 s13_C4x0) (LL s13_B s13_W s13_I3 s13_C4x1)) (LN (LL s13_B s13_W s13_I3 s13_C4x2) (LL s13_B s13_W s13_I3 s13_C4x3))) (LN (LN (LL s13_B s13_W s13_I3 s13_C4x4) (LL s13_B s13_W s13_I3 s13_C4x5)) (LN (LL s13_B s13_W s13_I3 s13_C4x6) (LL s13_B s13_W s13_I3 s13_C4x7)))) (LN (LN (LN (LL s13_B s13_W s13_I3 s13_C4x8) (LL s13_B s13_W s13_I3 s13_C4x9)) (LL s13_B s13_W s13_I3 s13_C4x10)) (LN (LN (LL s13_B s13_W s13_I3 s13_C4x11) (LL s13_B s13_W s13_I3 s13_C4x12)) (LN (LL s13_B s13_W s13_I3 s13_C4x13) (LL s13_B s13_W s13_I3 s13_C4x14))))) (LN (LN (LN (LN (LL s13_B s13_W s13_I3 s13_C4x15) (LL s13_B s13_W s13_I3 s13_C4x16)) (LN (LL s13_B s13_W s13_I3 s13_C4x17) (LL s13_B s13_W s13_I3 s13_C4x18))) (LN (LN (LL s13_B s13_W s13_I3 s13_C4x19) (LL s13_B s13_W s13_I3 s13_C4x20)) (LN (LL s13_B s13_W s13_I3 s13_C4x21) (LL s13_B s13_W s13_I3 s13_C4x22)))) (LN (LL s13_B s13_W s13_I3 s13_C4x23) (LL s13_B s13_W s13_I3 s13_C4x24)))) (LN (LN (LN (LN (LL s13_B s13_W s13_I3 s13_C4x25) (LL s13_B s13_W s13_I3 s13_C4x26)) (LN (LL s13_B s13_W s13_I3 s13_C4x27) (LL s13_B s13_W s13_I3 s13_C4x28))) (LN (LN (LL s13_B s13_W s13_I3 s13_C4x29) (LL s13_B s13_W s13_I3 s13_C4x30)) (LN (LL s13_B s13_W s13_I3 s13_C4x31) (LL s13_B s13_W s13_I3 s13_C4x32)))) (LN (LN (LL s13_B s13_W s13_I3 s13_C4x33) (LL s13_B s13_W s13_I3 s13_C4x34)) (LN (LL s13_B s13_W s13_I3 s13_C4x35) (LL s13_B s13_W s13_I3 s13_C4x36)))))
noncomputable def s13_G5x0:=[([w3,w71,w8,w2,w0],[4,3,12,2,7,5,11,9,63,16,28,109,0]),([w36,w27,w3,w8,w2,w0],[3,1,2,4,9,8,11,19,18,7,5,29,64,63,68]),([w32,w4,w1,w2,w156,w0],[12,8,6,4,5,1,24,25,11,23,7,17,3,69,80]),([w103,w32,w4,w1,w2,w0],[3,2,4,23,5,1,8,13,14,12,6,62,0]),([w200,w4,w3,w1,w2,w0],[8,9,1,21,14,4,6,12,13,71,74]),([w16,w3,w1,w2,w5,w6],[4,3,6,9,2,1,39,62,11,68,0])]
noncomputable def s13_G5x1:=[([w52,w1,w8,w2,w0,w5],[3,5,4,6,2,7,1,11,63,64,62,0]),([w21,w1,w8,w2,w0,w5],[3,5,1,2,6,7,11,4,62,63,64,0]),([w3,w15,w8,w2,w0],[64,7,2,3,9,5,68,12,16,28,63,18,67,0]),([w4,w3,w15,w8,w2,w0],[3,12,2,5,13,68,64,63,14]),([w4,w3,w84,w8,w2,w0],[1,5,3,8,2,4,14,6,9,7,63,62,67,64]),([w4,w3,w1,w260,w2,w0],[10,3,12,1,19,13,2,68,64,74,76]),([w35,w3,w1,w8,w2,w0],[6,1,3,8,2,5,4,19,67,10,62,0]),([w30,w45,w3,w1,w2,w0],[12,5,1,14,6,4,25,68,3,59,7,2,66,76]),([w44,w21,w1,w2,w0,w5],[15,7,9,1,16,10,11,2,5,3,45,12,62,66,65,0]),([w28,w3,w1,w2,w0,w5],[3,7,15,16,5,63,62,6,2,18,67,66,65]),([w4,w7,w23,w2,w0,w6],[9,4,1,6,8,20,7,17,3,50,12,81,65])]
noncomputable def s13_G5x2:=[([w64,w1,w8,w2,w0],[68,2,9,12,52,5,11,1,7,67,4,64,0]),([w18,w1,w8,w2,w0],[68,2,7,1,3,27,5,4,11,26,13,63,64,65,0]),([w36,w32,w4,w1,w2,w0],[23,3,2,4,1,5,8,14,6,7,68,63,62,0]),([w4,w3,w1,w94,w2,w9],[1,3,6,5,4,19,25,26,11,7,8,9,10,62,66,0]),([w4,w63,w1,w2,w0,w9],[3,1,6,5,14,4,2,7,8,9,10,12,73,69,0]),([w30,w21,w1,w2,w0,w5],[10,7,1,9,21,11,25,83,62,2,63,69,0]),([w24,w21,w1,w2,w0,w5],[3,5,11,1,4,2,9,10,6,18,16,12,87,68,0]),([w80,w4,w243,w1,w2,w0],[16,8,2,3,13,6,69])]
noncomputable def s13_G5x3:=[([w4,w52,w1,w2,w0,w9],[3,1,6,5,4,2,8,13,11,9,14,10,12,80,69,0]),([w4,w3,w151,w8,w2,w0],[3,13,5,6,12,68,25,14,64,63,67]),([w16,w4,w3,w72,w2,w0],[6,1,2,4,25,9,13,14,10,8,12,62]),([w11,w1,w2,w0,w43,w5],[2,6,11,3,70,62,63,64,77]),([w4,w21,w1,w2,w0,w9],[3,1,6,5,14,4,2,7,8,9,10,12,68,89,69]),([w4,w3,w40,w2,w0,w6],[1,3,6,14,4,2,5,8,64,7,12,63,62,67]),([w134,w1,w54,w2,w0],[68,2,7,3,10,5,27,13,12,62,1,65,66]),([w134,w4,w1,w54,w2,w0],[10,3,2,12,5,62,1,7,19,63]),([w4,w53,w1,w23,w2,w0],[4,9,10,12,1,6,8,81,7,3,65]),([w16,w4,w3,w1,w23,w6],[9,1,6,4,14,66,12,26,72,64,0]),([w4,w3,w1,w264,w2,w0],[5,3,12,1,2,17,8,6,68,7,64])]
noncomputable def s13_G5x4:=[([w13,w3,w1,w2,w5],[1,11,3,15,12,5,6,4,2,26,63,37,67,0]),([w3,w1,w54,w8,w2,w0],[1,2,3,12,7,5,68,11,10,64,63]),([w3,w1,w8,w12,w0],[90,12,2,7,1,3,5,9,11,4,67,0]),([w4,w45,w3,w1,w2,w0],[5,14,3,13,1,2,12,68,6,64]),([w4,w3,w1,w95,w2,w0],[1,24,8,6,5,14,4,2,9,7,10,12,76,75,73,74]),([w18,w19,w1,w2,w0,w5],[3,1,5,4,19,23,24,7,2,34,27,63,62,64,0]),([w14,w19,w3,w1,w0,w5],[4,24,5,1,2,16,19,7,67,6,27,33,66,0]),([w99,w4,w3,w1,w2,w0],[9,1,5,14,4,3,2,6,8,12,0]),([w177,w4,w3,w1,w2,w0],[9,1,8,2,3,13,4,6,5,10,17,71,72,75,73]),([w29,w34,w3,w1,w0],[70,5,4,24,13,2,9,11,25,10,7,69,67]),([w161,w4,w3,w1,w2,w0],[9,1,21,14,4,6,3,2,8,15,12]),([w16,w4,w3,w1,w2,w55],[9,1,2,3,4,14,8,59,66,11,29,67,64,0]),([w176,w4,w3,w1,w2,w0],[9,1,2,3,8,5,4,17,16,14,7,29,72,75,73,76]),([w7,w47,w1,w2,w0,w5],[1,38,6,15,3,10,66,11,5,2,7,65,50,12,64,0]),([w14,w21,w1,w0,w5],[10,11,1,37,2,15,7,87,16,6,9,27,8,83,79,110,0]),([w16,w4,w3,w1,w12,w0],[9,1,2,3,4,14,12,20,11,15,91,67,0]),([w17,w3,w1,w23,w0,w6],[1,9,6,4,11,3,82,7,12,95,66]),([w107,w4,w3,w1,w2,w6],[9,1,6,2,68,20,62,30,66,0]),([w16,w4,w3,w1,w23,w0],[6,1,4,9,66,12,14,8,82,64,0]),([w4,w219,w3,w1,w2,w0],[1,10,4,3,8,5,13,2,9,17,76,74])]
noncomputable def s13_G5x5:=[([w13,w68,w4,w3,w1,w2],[2,4,3,1,5,14,6,8,9,72,0]),([w29,w21,w1,w2,w0,w5],[5,11,1,7,13,9,3,66,2,16,10,63,69])]
noncomputable def s13_G5x6:=[([w4,w3,w1,w2,w61,w6],[1,6,3,8,19,13,4,2,11,72,10,63,67,0]),([w26,w3,w1,w2,w0,w22],[1,2,9,18,14,3,8,68,5,16,64,71,0]),([w17,w3,w1,w2,w0,w22],[5,11,2,4,1,3,6,12,0]),([w29,w45,w3,w1,w2,w0],[5,14,13,1,4,12,16,2,69,65]),([w21,w1,w12,w0,w5],[10,11,3,1,15,7,2,79,5,9,66,87,12,70,89,0]),([w67,w21,w1,w2,w0,w5],[10,11,2,21,1,3,83,9,40,12,79,69,0]),([w18,w1,w2,w0,w75,w5],[5,3,10,63,11,62,70,83]),([w14,w4,w7,w1,w0,w5],[1,10,2,3,4,5,13,7,16,17,22,8,65,69,0]),([w4,w21,w1,w12,w0,w5],[10,1,5,13,14,66,89,9,63,62,65,69]),([w4,w7,w47,w2,w0,w6],[6,4,1,9,8,20,7,17,2,5,65,69,64])]
noncomputable def s13_G5x7:=[([w169,w4,w3,w1,w2,w0],[1,2,3,8,9,5,4,17,13,16,14,75,73,76,72]),([w16,w4,w3,w73,w2,w0],[9,1,2,3,4,13,12,5,10,8,64,71,66,68]),([w213,w4,w3,w1,w2,w0],[12,9,1,5,14,4,13,6,64,76]),([w24,w17,w3,w1,w2,w5],[1,3,11,5,4,12,2,10,8,26,29,62,63,67,66,64,0]),([w24,w4,w3,w1,w12,w0],[1,9,5,14,4,2,3,10,20,7,12,65,79,0]),([w17,w3,w60,w2,w0,w6],[2,1,4,3,5,11,6,9,30,66,10,12,63,67])]
noncomputable def s13_G5x8:=[([w31,w3,w1,w2,w0,w9],[4,2,5,14,1,3,6,9,8,7,23,18,16,41,75]),([w30,w7,w1,w2,w0,w5],[10,1,7,21,13,5,69,65,63,62,66,0]),([w24,w7,w1,w2,w0,w5],[3,4,5,1,2,9,10,6,11,7,15,18,16,12,62,81,0]),([w3,w1,w2,w0,w5,w284],[10,1,3,11,4,2,6,70,67,62,66]),([w3,w1,w2,w0,w5,w278],[10,1,3,11,4,2,16,67,27,62,63,66]),([w17,w16,w11,w1,w2,w0],[3,2,6,9,1,62,15,8,11]),([w4,w53,w1,w2,w0,w9],[3,1,6,5,14,4,2,7,8,9,10,12,63,69,0])]
noncomputable def s13_G5x9:=[([w4,w3,w1,w2,w75,w6],[23,2,8,14,13,68,62,11,3,20,71,65]),([w19,w3,w1,w2,w0,w5],[3,4,5,1,9,19,24,7,2,63,6,18,16,62,0]),([w4,w7,w1,w2,w0,w9],[3,6,8,2,1,4,13,5,9,14,10,12,65,69,0]),([w41,w4,w3,w1,w8,w0],[2,1,3,8,4,5,6,19,11,16,7,14,69,66,0]),([w19,w3,w1,w12,w0,w5],[4,24,5,1,9,19,2,7,23,18,16,67,66,0]),([w20,w1,w2,w0],[10,1,3,62,5,15,7,88,2,73,74,0]),([w159,w3,w1,w2,w0,w5],[5,1,2,11,4,9,3,63,10,18,16,62,67,66]),([w18,w1,w2,w0,w5,w9],[2,11,5,1,4,3,6,10,20,70,83,68,0]),([w180,w3,w1,w2,w0,w5],[10,1,3,11,4,67,6,21,15,66,70]),([w4,w7,w23,w0,w6],[9,82,6,1,4,3,22,8,2,10,17,81,12,0]),([w98,w4,w7,w2,w0,w6],[9,2,4,1,16,6,3,7,28,45,12,77,82,69,65,0])]
noncomputable def s13_G5x10:=[([w3,w1,w2,w0,w61,w5],[10,4,2,11,1,3,6,63,67]),([w36,w11,w19,w4,w2,w0],[3,2,4,1,8,22,19,24,14,6,63,64,0]),([w29,w4,w7,w2,w0,w6],[4,1,38,5,20,3,9,16,2,65,42,17,12,63]),([w44,w7,w1,w2,w0,w5],[15,7,16,2,6,1,77,5,3,10,45,12,65,0]),([w3,w15,w2,w0,w5,w9],[1,2,5,11,4,10,3,17,6,21,28,64,0]),([w17,w14,w3,w1,w5],[86,10,11,4,7,15,2,8,3,66,67,0]),([w78,w4,w3,w1,w0,w43],[9,17,2,8,14,65,6,92,63,0]),([w38,w4,w1,w2,w0,w6],[6,2,9,4,8,3,1,62,7,68,65,77]),([w38,w4,w1,w23,w0,w6],[9,6,4,2,3,1,14,8,82,7,30,26,77])]
noncomputable def s13_G5x11:=[([w3,w122,w1,w2,w0,w5],[1,3,5,15,7,16,24,63,6,18,62,65]),([w166,w4,w3,w1,w0,w56],[9,10,1,14,4,2,67,11,7,94,69,86]),([w19,w3,w1,w2,w0,w61],[4,2,1,18,6,3,19,67,15,64,0]),([w10,w11,w1,w2,w0,w5],[2,3,15,6,7,4,11,10,1,17,34,8,64,0]),([w28,w1,w2,w0,w5],[3,15,7,16,1,5,2,70,66,63,62,18,65,0]),([w10,w3,w2,w0,w5,w9],[1,2,11,5,4,6,10,3,17,21,8,18,72,0]),([w14,w3,w1,w0,w5,w9],[4,5,11,1,2,3,6,10,8,16,84,0]),([w10,w70,w1,w2,w0,w5],[2,3,7,1,15,6,10,11,17,4,18,8,62,68,0]),([w4,w28,w1,w2,w0,w5],[2,4,5,1,3,63,13,9,22,62,64,65,0]),([w10,w4,w70,w1,w2,w0],[3,2,6,8,13,1,10,32,14,4,18,17,75,0]),([w39,w4,w1,w2,w0,w6],[9,3,6,8,4,2,1,62,7,77,64,0])]
noncomputable def s13_G5x12:=[([w19,w3,w1,w2,w0,w9],[4,3,8,1,24,5,19,16,11,6,7,18,2,12,72,63,67]),([w7,w1,w8,w2,w0,w5],[3,7,6,2,13,4,63,64,1,62,0]),([w19,w34,w3,w1,w2,w0],[1,8,16,4,5,19,67,6,74,7,18,72,63]),([w48,w91,w4,w3,w1,w0],[9,24,8,25,13,65,2,5,67]),([w7,w1,w12,w0,w5],[91,10,5,4,15,7,1,3,2,9,11,81,12,70,80,0]),([w67,w7,w1,w2,w0,w5],[10,1,3,21,9,7,15,11,5,40,12,79,69,66,0]),([w3,w1,w2,w0,w5,w157],[5,1,2,17,4,6,11,3,63,70,62,66]),([w21,w47,w1,w2,w0,w5],[4,38,6,9,7,10,11,3,67,5,2,50,12,65]),([w3,w1,w12,w2,w0,w9],[1,5,11,4,7,15,9,10,3,16,12,66,65]),([w4,w7,w1,w12,w0,w5],[4,10,5,1,13,22,7,9,17,63,62,80,79,69,0]),([w14,w18,w4,w1,w0],[83,14,1,86,2,5,22,27,13,68,0]),([w24,w14,w4,w3,w1,w0],[1,3,2,4,14,5,7,6,10,8,16,69,86,0]),([w11,w4,w1,w2,w0,w6],[6,2,9,3,8,64,62,7,65,69]),([w44,w4,w7,w2,w0,w6],[9,8,2,16,4,1,6,62,7,20,77,64,69,65,0]),([w31,w4,w7,w1,w2,w0],[2,13,3,1,4,8,5,6,9,18,14,63,62]),([w11,w4,w1,w23,w0,w6],[9,6,8,4,1,14,82,7,30,12,64,62,69])]
noncomputable def s13_G5x13:=[([w102,w30,w3,w1,w8,w0],[4,7,12,3,6,2,5,11,24,1,52,51,67,69]),([w3,w1,w2,w0,w5,w9],[1,2,5,11,4,6,3,10,8,62,63,67,94,64,0]),([w10,w4,w3,w2,w0,w9],[4,3,6,5,14,1,2,10,7,8,18,17,21,29,75]),([w16,w26,w4,w7,w2,w0],[2,6,25,4,1,13,12,5,64,8,19,3]),([w19,w3,w15,w2,w0,w5],[4,10,2,5,1,3,9,63,21,7,18,16,12,68,0]),([w42,w1,w2,w0,w5,w9],[2,1,11,5,4,6,3,17,8,62,70,68,0]),([w3,w1,w12,w0,w5,w9],[1,5,11,4,2,3,10,6,20,9,79,70,0]),([w3,w1,w37,w0,w5,w9],[1,2,5,11,4,6,3,10,8,9,70,66,0]),([w14,w4,w21,w1,w0,w5],[10,14,2,1,3,5,13,66,7,16,89,86,0]),([w31,w3,w1,w2,w0,w5],[5,1,2,14,4,9,3,7,6,23,18,16,8,62,0]),([w31,w4,w53,w1,w2,w0],[1,2,3,4,5,14,13,8,6])]
noncomputable def s13_G5x14:=[([w14,w4,w3,w1,w8,w0],[2,4,3,8,1,5,6,19,16,7,86,69,105,0]),([w4,w7,w1,w2,w0,w61],[6,2,3,4,1,10,13,63,18,5,62,0]),([w11,w4,w1,w2,w0,w22],[9,2,3,4,1,14,8,64,5,11,6,62,0]),([w29,w7,w1,w2,w0,w5],[4,5,1,10,7,13,2,16,69,63,65,0]),([w30,w4,w7,w2,w0,w6],[1,8,21,20,4,5,9,2,16,3,40,7,17,12,62,65,0]),([w14,w7,w1,w0,w5],[81,1,16,3,2,6,7,15,10,5,84,11,8,79,77,0]),([w41,w3,w1,w0,w5,w9],[4,2,5,11,1,6,3,21,8,16,67,87,0]),([w20,w4,w1,w2,w0],[10,1,3,13,20,5,2,62,88,73,74,0])]
noncomputable def s13_G5x15:=[([w4,w3,w93,w2,w0,w6],[1,23,2,14,4,3,5,68,11,7,28,62,71,65]),([w4,w3,w122,w2,w0,w6],[9,2,1,8,24,5,68,11,7,4,10,62,71,65]),([w36,w11,w4,w8,w2,w0],[3,2,8,6,19,1,4,63,10,7,64,62,0]),([w19,w3,w1,w2,w22,w5],[4,3,8,9,1,24,5,19,2,11,72,68]),([w18,w28,w1,w2,w0,w5],[3,15,7,27,5,63,1,70,64,83,62,0]),([w17,w7,w60,w1,w2,w0],[2,4,1,24,5,8,12,63,6,15,3]),([w38,w4,w123,w2,w0,w6],[6,3,9,68,62,1,7,28,65,77])]
noncomputable def s13_G5x16:=[([w4,w3,w247,w1,w2,w0],[9,5,14,2,8,1,3,68,6,7,75]),([w17,w13,w3,w1,w2,w0],[1,11,5,4,3,2,8,64,0]),([w110,w3,w1,w8,w2,w0],[12,1,8,67,4,5,19,69,23,64]),([w31,w3,w1,w8,w2,w0],[6,1,2,3,8,5,9,4,19,64,23,18,41]),([w34,w3,w1,w8,w2,w0],[6,1,7,5,11,8,4,67,64,62,74,63,70,0]),([w16,w3,w1,w12,w0,w5],[1,2,3,4,9,11,66,7,23,12,67,91,0]),([w17,w16,w3,w1,w2,w5],[4,3,11,1,2,12,15,7,62,35,8,26,29,71,66,0]),([w17,w10,w3,w1,w2,w0],[1,3,2,4,10,6,8,18,7,63,62,5,17,29]),([w3,w1,w40,w2,w0,w5],[4,3,5,6,7,2,63,62,1,35,67,64,0]),([w24,w10,w4,w3,w2,w0],[1,2,5,3,4,13,29,17,21,6,8,68,0]),([w4,w53,w1,w23,w0],[82,9,4,6,22,12,19,10,2,8,67,81,78,65]),([w98,w4,w53,w1,w2,w0],[16,4,10,12,9,1,8,5,13,11,7,2,3,77,82]),([w34,w3,w1,w95,w2,w0],[1,2,7,6,5,8,11,24,70,4,10,64,62,74,0])]
noncomputable def s13_G5x17:=[([w13,w27,w3,w1,w2,w0],[2,4,3,1,11,6,12,8,5,29,71,64,0]),([w10,w27,w3,w1,w2,w0],[3,1,2,8,4,15,11,18,7,6,10,17,72,64,63]),([w29,w3,w1,w2,w0,w9],[1,11,5,4,7,3,2,15,6,16,10,8,12,69,65]),([w32,w1,w2,w0,w5],[70,5,4,3,13,6,11,2,17,7,63,1,62,68,0]),([w3,w1,w2,w22,w5],[5,1,3,8,7,11,9,4,2,37,62,68,63,66,0]),([w4,w3,w1,w2,w22,w5],[1,14,3,13,5,4,8,2,20,72,9,64]),([w64,w1,w2,w0,w5],[83,11,10,2,1,25,63,13,7,62,67,68,0]),([w4,w121,w1,w2,w0],[64,8,2,3,4,9,1,5,63,65,7,0]),([w11,w119,w1,w2,w5],[2,3,6,11,70,17,62,1,4,7,15,63,64,77,0]),([w18,w1,w2,w0,w5],[70,5,3,15,10,83,1,7,27,63,62,0]),([w18,w1,w12,w0,w5],[10,5,15,7,1,2,3,70,11,23,83,9,26,100,79,0]),([w58,w1,w2,w0,w5],[70,5,1,3,15,16,11,17,2,7,63,62,0]),([w4,w7,w1,w12,w0],[91,80,4,5,12,20,9,2,65,63,79,64,0]),([w11,w4,w1,w84,w2,w0],[9,8,6,3,13,2,62,65,69]),([w4,w7,w1,w23,w0],[82,80,8,9,6,4,12,7,1,65,69])]
noncomputable def s13_G5x18:=[([w3,w46,w1,w2,w0,w9],[3,5,4,6,11,44,2,23,1,7,8,10,27,12,75,0]),([w51,w3,w1,w2,w0,w9],[3,11,5,7,1,2,4,15,6,9,43,8,10,12,65,69]),([w4,w3,w1,w2,w0,w9],[1,3,6,5,14,4,2,7,8,9,10,12,75,73,76,74]),([w42,w4,w1,w2,w0,w9],[3,1,14,5,4,2,7,8,6,23,17,26,75,65,0]),([w4,w3,w1,w37,w0,w9],[1,6,5,14,4,3,2,7,8,9,10,12,65,74,0]),([w19,w7,w1,w2,w0,w5],[3,4,22,9,24,1,15,63,7,6,5,18,16,62,0]),([w3,w1,w2,w43,w5],[70,31,6,11,3,62,63,2,64,66,0]),([w118,w1,w2,w0,w5],[77,9,1,10,2,11,43,63,6,15,7,62,67,0]),([w3,w1,w12,w0,w9],[1,5,11,3,15,7,4,2,9,37,65,10,16,12,0]),([w67,w3,w1,w2,w0,w9],[1,5,2,6,11,4,9,3,8,10,12,66,65,0]),([w24,w115,w1,w2,w0,w5],[3,1,5,11,4,9,2,10,6,18,16,12,63,87,68,0]),([w18,w4,w1,w12,w0,w5],[10,5,1,13,100,66,23,14,86,62,89]),([w16,w10,w4,w3,w2,w0],[6,4,2,3,1,13,29,5,10,18,8,64,72,68]),([w4,w3,w1,w12,w0,w9],[1,14,5,4,3,2,7,20,13,9,10,12,79,65,0]),([w4,w3,w1,w23,w0,w9],[1,6,19,4,3,2,8,11,7,9,30,10,12,82,65,0]),([w25,w4,w3,w1,w0,w158],[9,2,8,1,6,14,4,7,45,30,5,13,64,63,82,77])]
noncomputable def s13_G5x19:=[([w87,w3,w1,w2,w5],[70,5,8,10,1,15,3,4,7,2,23,108,0]),([w29,w7,w1,w8,w2,w0],[13,7,3,24,4,1,5,12,63,16,2]),([w69,w3,w8,w2,w0],[64,7,2,3,9,5,11,68,12,67,0]),([w24,w3,w1,w2,w0,w5],[1,2,5,11,4,9,3,10,6,18,16,12,62,63,67,94,68,0]),([w3,w1,w8,w12,w0,w5],[1,5,2,3,7,11,4,9,15,6,67,79,70,90,111,0]),([w14,w3,w1,w8,w0,w5],[4,5,3,2,6,7,1,11,67,15,16,84,105,0]),([w13,w4,w3,w1,w2,w5],[13,1,14,3,5,4,12,2,72,6,26,29,0]),([w3,w1,w8,w2,w0,w5],[4,2,5,6,3,7,63,62,1,11,64,67,0]),([w10,w19,w3,w2,w0,w5],[1,2,10,5,4,18,3,33,11,63,21,7,6,8,64,0]),([w17,w3,w1,w2,w5,w9],[1,3,11,5,4,8,2,20,6,28,10,12,62,63,67,66,0]),([w24,w3,w1,w50,w0,w5],[1,2,5,11,4,9,3,10,18,16,12,70,66,68,0]),([w24,w3,w1,w12,w0,w5],[1,5,11,4,9,2,3,10,23,18,16,12,70,79,0]),([w45,w3,w1,w2,w0,w5],[5,1,2,14,6,4,3,7,68,12,62,0]),([w4,w7,w1,w40,w2,w0],[2,6,8,3,12,4,1,63,5,7,64]),([w86,w25,w4,w3,w1,w0],[1,2,3,4,19,21,6,9,5,13,7,8,69,0])]
noncomputable def s13_G5x20:=[([w198,w3,w1,w8,w2,w0],[3,12,7,5,63,16,64,2,8,67]),([w3,w15,w8,w2,w0,w5],[1,2,10,3,7,5,4,17,14,6,12,63,64,68,0]),([w4,w7,w8,w2,w0,w6],[3,8,2,5,1,4,80,7,28,14,64,62,0]),([w19,w3,w1,w40,w2,w0],[4,8,12,2,1,3,63,6,5,67,64]),([w11,w33,w1,w2,w0,w5],[2,3,11,17,63,6,1,10,70,0]),([w21,w1,w2,w0,w5,w9],[2,5,11,1,4,6,3,10,8,87,64,0]),([w3,w1,w2,w0,w97,w9],[2,5,1,11,6,4,27,3,10,8,26,62,65,0]),([w18,w1,w2,w0,w9],[37,2,11,5,1,7,15,4,27,10,65,26,64,0]),([w24,w18,w1,w2,w0,w5],[3,11,5,1,4,2,23,10,34,27,26,83,70,64,0]),([w3,w1,w255,w2,w0,w5],[10,1,2,11,15,67,4,16,27,21,62,63,66]),([w16,w3,w15,w2,w0,w5],[1,2,10,3,4,11,9,62,7,6,16,12,68,0]),([w24,w58,w1,w2,w0,w5],[3,1,5,11,4,9,2,17,18,16,12,62,70,68,0]),([w24,w3,w1,w2,w22,w5],[1,3,5,11,9,4,2,8,18,16,7,12,72,68,0]),([w4,w28,w1,w2,w0],[64,20,2,3,4,9,1,5,63,65,7,0]),([w194,w34,w3,w1,w2,w0],[8,1,7,5,9,11,16,4,6,70,10,18,74,62,68])]
noncomputable def s13_G5x21:=[([w25,w27,w4,w3,w1,w0],[2,4,8,1,22,14,21,9,71,6,5,11]),([w10,w3,w8,w2,w0,w5],[1,10,2,5,3,4,6,7,63,17,18,8,64,0]),([w25,w26,w4,w3,w1,w0],[25,1,13,8,2,4,14,6,9,5,47,21,71,69,0]),([w4,w83,w1,w2,w0],[80,8,9,12,5,69,1,7,65,72,0]),([w17,w21,w1,w2,w5],[89,5,3,7,15,11,10,8,62,12,1,2,63,66,0]),([w63,w1,w2,w0,w5,w9],[2,1,5,11,4,6,3,10,8,63,87,64,0]),([w24,w3,w1,w126,w0,w5],[1,2,5,11,4,9,3,21,6,18,16,12,87,67,68,0]),([w24,w10,w3,w2,w0,w5],[1,2,11,5,4,17,21,18,3,33,6,29,64,0]),([w4,w3,w1,w259,w2,w0],[5,14,3,13,1,2,12,68,6,64])]
noncomputable def s13_G5x22:=[([w4,w3,w1,w253,w2,w0],[1,2,23,8,3,4,5,17,68,78,7,64]),([w30,w7,w1,w8,w2,w0],[8,12,6,25,4,1,5,63,64,2,65,69,0]),([w30,w3,w1,w2,w0,w9],[1,6,5,8,7,11,4,69,65,3,10,12,0]),([w32,w1,w8,w2,w0,w5],[3,2,6,7,5,4,11,68,1,39,63,62,90,0]),([w18,w1,w8,w2,w0,w5],[3,1,5,2,7,4,11,62,63,68,64,90,0]),([w10,w4,w3,w8,w2,w0],[5,1,3,2,8,4,10,6,63,18,7,17,29]),([w139,w4,w3,w8,w2,w0],[2,12,3,5,11,6,68,13,10,8,63,64]),([w13,w4,w3,w1,w2,w9],[4,3,8,6,2,1,13,5,14,12,41,26,29,75,0]),([w10,w19,w4,w3,w2,w0],[4,8,2,1,13,3,5,14,63,6,10,21]),([w7,w1,w12,w2,w0,w5],[4,10,1,5,7,15,9,11,3,58,12,81,0]),([w16,w18,w1,w2,w0,w5],[3,4,2,1,23,11,62,7,27,26,63,0]),([w3,w15,w2,w0,w9],[1,3,5,11,28,7,9,4,2,16,37,68,18,12,0]),([w24,w3,w1,w2,w0,w9],[1,3,5,11,4,6,2,9,8,18,16,12,72,68,0]),([w13,w3,w1,w2,w5,w9],[1,3,11,5,6,4,2,8,7,12,72,0]),([w4,w3,w15,w2,w0,w9],[1,3,2,4,5,14,7,28,10,9,21,12,68,0]),([w17,w16,w3,w40,w2,w0],[1,3,2,4,11,5,35,10,8,62,71,64]),([w11,w39,w4,w1,w2,w0],[6,2,8,9,3,62,64,7,65,69]),([w4,w242,w1,w2,w0],[77,9,8,10,13,16,65,6,4,19,71,69]),([w35,w3,w1,w2,w0,w9],[1,24,8,4,5,6,19,2,11,7,10,71,62,66,0])]
noncomputable def s13_G5x23:=[([w57,w3,w1,w8,w2,w0],[2,12,7,3,1,5,68,11,64,67]),([w32,w4,w1,w2,w0,w9],[3,2,1,14,5,4,7,8,6,23,17,12,62,65,0]),([w111,w3,w1,w8,w2,w0],[6,1,8,5,23,19,4,67,69,41,64]),([w3,w1,w2,w55,w5],[70,10,8,11,1,15,66,9,7,4,0]),([w3,w1,w125,w0,w5],[10,2,11,79,3,7,63,15,5,68,66,67,0]),([w14,w18,w1,w0,w5],[10,11,1,3,15,7,2,5,27,66,70,84,36,86,0]),([w18,w3,w1,w2,w0,w9],[37,11,5,7,15,3,27,1,10,26,62,64,65]),([w3,w1,w23,w0,w5],[82,1,9,6,3,11,70,10,7,67,63,66,0]),([w16,w10,w3,w2,w0,w5],[1,2,3,4,6,11,5,10,7,18,62,29,64,0]),([w24,w3,w15,w2,w0,w5],[1,2,5,11,4,17,21,3,9,18,16,12,72,68,0]),([w42,w1,w2,w0,w5],[70,5,1,3,15,6,11,17,2,7,63,62,68,0]),([w3,w1,w37,w0,w5],[70,5,1,2,15,6,10,11,4,9,7,3,67,66,0]),([w3,w1,w50,w0,w5],[70,5,1,3,15,10,11,4,7,66,64,67,0]),([w24,w14,w3,w1,w0,w5],[1,5,11,4,2,3,16,10,6,9,27,33,84,0]),([w117,w1,w2,w0,w5],[83,11,10,2,1,3,63,27,15,7,62,67,0]),([w3,w1,w12,w0,w5],[70,5,1,15,10,11,2,9,3,7,66,79,67,63,0]),([w18,w4,w1,w2,w0,w9],[3,1,14,5,4,2,7,20,13,23,10,26,64,65,83]),([w182,w4,w1,w84,w2,w0],[9,8,6,3,13,25,2,4,62]),([w4,w238,w1,w2,w0],[80,13,77,9,8,16,6]),([w4,w45,w7,w1,w2,w0],[3,13,2,4,1,5,12,64,6,14,22,63]),([w11,w4,w1,w92,w2,w0],[9,8,6,20,14,69,1,7,65,62,64]),([w25,w82,w4,w3,w1,w0],[2,4,3,1,14,22,8,19,21,6]),([w181,w4,w1,w92,w2,w0],[9,8,6,4,14,1,69,20,7,65,62,68])]
noncomputable def s13_G5x24:=[([w165,w4,w3,w1,w0,w75],[1,23,5,14,2,13,65,10,49,113,94,69]),([w30,w52,w1,w8,w2,w0],[8,12,4,6,5,1,11,9,63,69,64,0]),([w13,w36,w4,w3,w1,w2],[3,6,4,2,5,1,29,12,13,26,14,72,64,0]),([w4,w59,w1,w2,w0,w6],[1,6,2,32,8,3,68,62,7,10,67,0]),([w19,w35,w3,w1,w2,w0],[1,3,8,4,24,15,5,6,10,18,19,2,71]),([w19,w4,w3,w84,w2,w0],[1,3,13,4,8,5,2,6,10,14,9,63,66,67]),([w20,w1,w2,w0,w5],[10,3,5,15,7,1,2,62,88,20,63,66,0]),([w17,w7,w1,w2,w5],[80,8,4,5,3,62,10,2,12,7,15,20,63,0]),([w88,w34,w1,w2,w0],[70,5,8,1,10,69,13,11,62,68,0]),([w88,w4,w34,w1,w2,w0],[10,8,5,13,1,69,70])]
noncomputable def s13_G5x25:=[([w204,w4,w3,w1,w2,w0],[9,5,14,2,22,8,1,3,6,68,72,75]),([w3,w1,w94,w8,w2,w5],[1,25,5,12,11,6,3,4,39,26,10,8,62,0]),([w7,w1,w2,w0,w5,w9],[3,1,5,4,6,2,11,7,15,10,8,81,64,0]),([w3,w1,w124,w2,w0,w5],[1,3,5,6,7,39,63,4,2,68,62,67,66,65]),([w4,w21,w1,w12,w0],[89,5,14,9,2,22,1,12,63,79,66,64,0]),([w133,w4,w57,w1,w2,w0],[21,3,2,12,5,13,1,69,8])]
noncomputable def s13_G5x26:=[([w4,w3,w1,w2,w0,w282],[1,6,2,23,8,5,14,4,7,10,3,68,75,76,74]),([w13,w3,w1,w8,w2,w5],[1,2,12,6,3,4,11,5,26,14,72,0]),([w31,w4,w3,w1,w2,w0],[1,5,14,4,2,3,13,8,6]),([w41,w4,w3,w1,w0,w9],[1,3,2,4,5,14,6,7,8,16,21,76,69,0]),([w13,w103,w4,w3,w1,w2],[4,3,2,6,1,5,19,9,26,12,14,11,72,0]),([w19,w142,w3,w1,w2,w5],[1,3,19,9,5,4,7,15,10,12,18,16,66,63,67,68,0]),([w19,w21,w1,w2,w0,w5],[3,1,5,4,19,9,24,7,2,63,6,18,16,62,0]),([w11,w15,w1,w2,w0,w5],[3,2,1,15,7,9,10,4,11,6,17,16,12,63,62,0]),([w25,w4,w7,w1,w0,w6],[9,2,3,1,4,6,8,7,14,48,5,13,65,77,0]),([w4,w146,w1,w2,w0,w6],[1,6,2,32,8,3,68,62,7,10,67,0]),([w31,w4,w3,w1,w23,w0],[4,8,19,1,2,3,22,6,9,18,30,67,66,0]),([w25,w38,w4,w1,w0],[77,1,14,9,2,6,8,22,4,19,63,92,53,65])]
noncomputable def s13_G5x27:=[([w14,w3,w46,w1,w0,w5],[11,10,3,4,7,27,44,62,1,40,15,8,84,65,0]),([w3,w1,w8,w2,w0,w75],[1,3,5,13,6,2,63,62,11,64,96,0]),([w14,w51,w3,w1,w0,w5],[10,11,7,13,1,5,62,63,4,16,27,8,65,69]),([w102,w32,w4,w1,w2,w0],[12,4,6,5,1,19,20,3,2,11,51,7,8,65,68]),([w68,w4,w3,w1,w2,w22],[2,1,3,5,14,4,9,12,6,72,0]),([w19,w4,w7,w2,w0,w6],[24,1,4,2,8,22,5,6,10,80,64,0]),([w38,w1,w2,w0,w5,w6],[2,1,6,9,3,62,11,8,39,77,70]),([w10,w3,w15,w1,w2,w0],[3,15,7,1,2,9,6,10,17,4,18,68,72,0]),([w133,w57,w1,w2,w0],[83,11,68,2,3,5,21,12,7,1,69]),([w25,w4,w53,w1,w0,w6],[9,2,1,3,4,6,8,14,7,81,13,82,77])]
noncomputable def s13_G5x28:=[([w14,w18,w3,w1,w0,w5],[10,11,15,7,84,5,63,1,27,36,65]),([w17,w3,w15,w1,w2,w0],[2,1,3,10,4,9,12,7,62,63,17,5,28,0]),([w14,w18,w4,w1,w0,w5],[10,2,1,3,5,13,86,27,14,66,65,69]),([w25,w11,w4,w1,w0],[77,2,9,6,13,8,1,14,4,19,69,63,64]),([w27,w7,w8,w2,w0],[2,12,3,4,1,5,28,64,9,16,18,7,63,99,0]),([w13,w11,w4,w1,w2,w0],[6,3,2,4,1,19,12,8,5,11,62,64,63,0]),([w10,w11,w4,w1,w2,w0],[6,3,2,8,13,14,1,4,10,17,34,63,62,0]),([w4,w7,w2,w0,w6,w9],[3,6,1,4,2,5,7,28,9,13,81,63,0]),([w78,w11,w4,w1,w0],[77,2,9,6,8,13,1,19,4,17,63,69,64])]
noncomputable def s13_G5x29:=[([w3,w1,w93,w2,w0,w5],[1,3,5,2,6,7,39,63,4,64,62,65]),([w14,w19,w4,w3,w1,w0],[24,1,8,4,13,2,5,19,6,67]),([w18,w1,w124,w2,w0,w5],[3,7,5,15,37,27,39,63,6,2,62,65,0]),([w62,w15,w1,w2,w0,w5],[3,2,15,7,9,1,4,11,10,16,12,62,0]),([w14,w4,w3,w1,w0,w9],[1,3,2,4,5,14,6,7,8,16,10,69,86,0]),([w197,w4,w3,w1,w2,w0],[1,5,14,4,2,8,9,6,16,15,25,64,72,74])]
noncomputable def s13_G5x30:=[([w29,w52,w1,w8,w2,w0],[13,4,5,11,12,1,9,16,2,63,69]),([w11,w1,w2,w0,w5,w6],[2,6,9,3,62,1,11,8,15,70,77]),([w21,w1,w12,w2,w0,w5],[10,1,5,15,7,66,11,3,60,9,12,87,65]),([w14,w3,w1,w0,w5,w97],[10,11,4,1,40,27,36,62,63,79,83,69,0]),([w20,w4,w1,w2,w0,w5],[10,3,5,1,2,22,62,13,66,78,0]),([w4,w144,w1,w40,w2,w0],[2,6,8,3,4,12,1,63,5,7,64]),([w31,w4,w7,w2,w0,w6],[2,1,4,3,8,22,5,6,9,18,13,63,0]),([w25,w38,w4,w3,w1,w0],[2,9,8,14,20,6,23,63,92,1,7,30,65])]
noncomputable def s13_G5x31:=[([w49,w4,w1,w2,w0,w5],[3,2,4,14,1,62,19,63,64,69,78,0]),([w80,w11,w4,w1,w2,w0],[16,8,3,2,13,6,69]),([w4,w53,w1,w23,w0,w6],[9,4,6,1,8,14,82,7,12,64,65,69]),([w4,w114,w1,w2,w0],[78,19,2,1,21,3,6,8,64,90,7,74,72,75,0]),([w16,w30,w4,w7,w2,w0],[1,4,21,12,5,13,2,8,16,3,9,40,62,65,0]),([w18,w1,w2,w0,w5,w6],[2,1,11,23,3,83,20,15,63,62,70,0]),([w11,w4,w1,w12,w0,w5],[4,17,1,19,2,3,10,7,13,9,93,65,69,0]),([w17,w7,w1,w40,w2,w0],[2,3,8,4,1,12,63,5,7,64]),([w17,w11,w1,w2,w0,w6],[2,3,6,9,62,1,7,11,12,93,77]),([w16,w4,w7,w2,w6],[9,3,6,4,1,22,8,12,13,2,62,35,0]),([w4,w7,w1,w23,w0,w6],[9,6,8,4,1,7,14,64,62,48,10,12,69,0])]
noncomputable def s13_G5x32:=[([w14,w11,w1,w0,w5],[77,1,11,16,6,2,3,17,15,7,10,8,70,84,86,0]),([w3,w15,w2,w0,w5,w6],[1,2,11,10,4,3,9,62,17,6,5,16,21,28,15,68,0]),([w39,w4,w1,w2,w0],[77,9,6,8,3,22,17,4,2,62,35,71,76,64,0]),([w16,w4,w45,w7,w2,w0],[1,4,2,3,13,12,64,6,22,63]),([w11,w35,w1,w2,w0],[6,3,8,2,15,1,4,17,19,24,62,31,63,20,65]),([w11,w111,w4,w1,w2,w0],[13,2,3,8,1,4,14,19,69]),([w11,w4,w34,w1,w2,w0],[8,4,17,1,19,70,69,62,0]),([w38,w4,w1,w2,w0,w9],[3,1,14,4,2,8,19,5,7,6,9,30,17,26,78,65,77]),([w25,w4,w3,w1,w0,w9],[1,3,2,4,5,14,6,7,8,9,21,67,69,0]),([w4,w3,w23,w127,w0,w6],[9,1,6,4,8,14,20,82,7,12,66,65])]
noncomputable def s13_G5x33:=[([w17,w7,w1,w8,w2,w0],[2,3,12,4,1,8,5,63,9,7]),([w13,w4,w7,w1,w2,w0],[6,3,2,1,4,5,12,8,14,62,64,63,0]),([w4,w7,w1,w2,w0,w22],[9,2,3,4,1,5,8,64,18,6,14,62,0]),([w19,w196,w3,w1,w2,w0],[4,8,12,2,1,3,5,63,6,67,64]),([w3,w1,w265,w2,w0,w5],[10,1,2,11,3,63,9,4,16,62]),([w33,w1,w2,w0,w5],[10,2,11,3,1,7,6,15,63,21,62,66,70,0]),([w3,w33,w1,w2,w0,w5],[10,3,11,15,63,2,6,62,70]),([w10,w3,w2,w0,w5,w6],[1,2,11,10,4,6,3,62,17,21,8,15,18,64,0]),([w10,w3,w1,w12,w2,w0],[1,7,15,9,10,4,6,21,5,66,17,33,3,65]),([w10,w4,w7,w1,w2,w0],[6,3,8,2,13,1,4,5,10,18,17,63,62,0]),([w4,w33,w1,w2,w0,w5],[19,2,10,3,1,63,13,6,72,0]),([w16,w44,w4,w7,w2,w0],[6,13,4,1,12,16,9,5,64,8,69,65,77]),([w38,w31,w4,w1,w2,w0],[4,14,1,3,2,22,19,8,5,6,30]),([w25,w31,w4,w3,w1,w0],[3,1,2,4,5,14,8,13,6]),([w16,w25,w4,w3,w1,w6],[9,1,6,2,3,4,66,12,14,13,53,0])]
noncomputable def s13_G5x34:=[([w4,w7,w1,w2,w0,w56],[2,9,4,22,3,1,64,63,62,65,69,0]),([w4,w231,w1,w2,w0,w56],[2,9,14,10,4,1,3,63,11,7,62,89,69]),([w11,w4,w1,w2,w0,w9],[3,2,6,8,13,1,4,5,11,19,9,17,12,65,69,0]),([w25,w19,w4,w3,w1,w0],[24,1,8,4,13,2,5,19,6,14,9,47]),([w4,w33,w1,w2,w0],[6,2,3,10,1,13,8,14,63,21,18,70,75,74,72,0]),([w17,w38,w1,w2,w0,w6],[2,4,6,9,3,1,62,7,11,26,95,77])]
noncomputable def s13_G5x35:=[([w77,w11,w4,w8,w2,w0],[20,4,1,3,6,12,25,11,17,2,21,7,8,63,64]),([w3,w1,w12,w0,w5,w6],[1,2,11,23,4,3,91,20,15,70,66,67,0]),([w3,w1,w23,w0,w5,w6],[1,23,6,3,66,11,4,8,82,70,0]),([w10,w113,w1,w2,w0,w5],[2,15,7,1,3,6,10,5,17,4,18,8,63,64,0]),([w10,w4,w3,w2,w0,w6],[6,14,4,3,1,2,10,8,62,7,18,17,21,13]),([w11,w110,w4,w1,w2,w0],[8,12,9,4,1,19,69,63,47,13,65]),([w11,w31,w4,w1,w2,w0],[2,3,13,8,9,4,1,19,14,5,6])]
noncomputable def s13_G5x36:=[([w4,w7,w1,w2,w0,w76],[9,4,5,1,10,38,65,62,63,42,13,0]),([w4,w232,w1,w2,w0,w76],[5,9,3,14,1,13,10,63,42,66,65,62]),([w16,w29,w4,w7,w2,w0],[4,1,5,13,12,3,9,65,8,16,2,42,63]),([w4,w7,w1,w2,w0,w55],[9,2,3,4,1,5,21,8,65,69,62,0]),([w4,w7,w1,w2,w0,w129],[6,24,4,38,9,64,65,8,62,67,77]),([w4,w7,w1,w2,w0,w96],[9,2,3,4,1,10,16,13,6,80,65,69,62,0]),([w16,w141,w4,w7,w2,w0],[2,49,4,25,6,13,12,5,64,8,1,3]),([w11,w4,w57,w1,w2,w0],[3,2,12,4,31,13,1,64,11,8,78,69,63]),([w11,w1,w54,w2,w0],[64,6,2,7,3,1,62,11,31,12,13,65,66,0]),([w4,w234,w1,w2,w0,w129],[10,16,24,14,4,38,6,65,8,67,64,62])]
noncomputable def s13_G5x37:=[([w11,w1,w8,w2,w0,w5],[2,3,6,13,4,11,64,5,1,7,63,62,90,0]),([w179,w4,w3,w1,w0],[2,16,13,65,8,6,3,69,66,67]),([w4,w3,w47,w1,w92,w0],[1,9,8,13,6,4,69,14,65])]
noncomputable def s13_G5x38:=[([w80,w4,w3,w8,w2,w0],[5,1,3,2,8,4,17,6,63,9,7,29,67,69]),([w10,w18,w1,w2,w0],[1,2,37,7,15,27,10,4,21,62,5,18,65,63,0]),([w17,w144,w1,w40,w2,w0],[2,3,4,1,5,8,12,63,7,64]),([w107,w4,w3,w1,w2],[68,6,24,13,9,30,29,2,62,71,76]),([w25,w38,w4,w1,w0,w6],[9,2,4,3,6,1,14,8,7,30,31,53,81,65]),([w3,w1,w256,w2,w0,w5],[10,4,2,14,7,13,9,63,3,16,62,67,66]),([w10,w18,w1,w2,w0,w5],[2,1,3,7,15,10,5,4,6,34,20,63,62,68,0]),([w3,w1,w252,w2,w0,w5],[1,21,9,7,15,6,4,67,31,66,62,63,65]),([w3,w149,w1,w2,w0,w5],[1,3,21,7,15,16,67,31,4,6,66,62,63,65,0]),([w16,w4,w7,w152,w2,w0],[6,1,4,12,13,16,2,64,20,9,69,77])]
noncomputable def s13_G5x39:=[([w17,w52,w1,w8,w2,w0],[2,3,4,5,1,11,8,12,9,7,63]),([w24,w13,w3,w1,w2,w0],[1,3,5,11,4,2,6,7,72,0]),([w80,w19,w4,w3,w2,w0],[1,8,2,4,13,3,5,14,63,6,10,69]),([w3,w1,w73,w2,w0,w5],[4,5,9,7,6,13,67,63,66,62,0]),([w202,w4,w3,w1,w2,w0],[9,1,5,14,4,8,16,20,6,76,74,7,64]),([w14,w3,w1,w74,w0,w5],[3,15,7,27,2,6,1,16,11,45,4,10,8,65,77]),([w18,w15,w1,w2,w0,w5],[3,1,2,7,15,10,23,4,5,27,26,63,62,64,0]),([w24,w10,w3,w1,w2,w0],[1,3,2,15,7,6,10,8,5,9,18,34,4,68,0]),([w16,w4,w3,w40,w2,w0],[1,3,2,4,12,35,5,10,8,64,71,72,68]),([w4,w3,w65,w1,w23,w6],[9,1,6,8,48,20,66,32,7,30,12,26,14,68,62,0])]
noncomputable def s13_G5x40:=[([w112,w3,w1,w8,w2,w0],[8,1,12,2,3,63,6,64,67,0]),([w32,w4,w1,w94,w2,w0],[4,23,5,1,19,3,2,25,6,39,12,8,68,63]),([w13,w48,w4,w3,w1,w2],[6,1,14,5,4,2,20,9,12,3,67,74,0]),([w3,w15,w1,w2,w0,w9],[1,3,2,7,15,9,6,4,5,10,16,12,68,0]),([w3,w60,w1,w2,w0,w5],[4,3,5,1,16,15,67,66,6,30,18,63,0])]
noncomputable def s13_G5x41:=[([w27,w3,w1,w2,w0,w9],[1,3,2,4,8,11,16,5,7,6,28,10,12,63,67,0]),([w17,w3,w1,w2,w0,w9],[1,3,11,5,4,2,7,10,12,64,62,63,67,97]),([w36,w4,w3,w1,w2,w61],[6,3,4,2,1,10,15,14,12,18,17,5,78,72,63,64]),([w199,w4,w3,w1,w2,w0],[9,1,5,14,4,2,8,6,16,15,20,72,64,74]),([w86,w31,w3,w1,w2,w0],[1,2,6,8,18,14,4,3,9,32,5,16,13,12,0])]
noncomputable def s13_G5x42:=[([w4,w217,w3,w1,w2,w0],[19,9,2,10,22,8,68,3,64,71,72,76,74]),([w13,w4,w52,w1,w2,w0],[3,1,2,4,5,6,19,8,11,12,62,64,0]),([w4,w3,w1,w263,w2,w0],[9,1,5,13,17,12,6,4,8,76,72,64,73]),([w24,w17,w3,w1,w2,w0],[2,4,5,11,1,3,6,10,8,7,62,63,67,66]),([w3,w1,w72,w2,w0,w5],[1,21,9,7,13,6,4,67,31,66,62,63,65]),([w10,w4,w21,w1,w2,w0],[2,1,3,6,8,13,4,10,5,18,63,62,0]),([w78,w11,w4,w1,w0,w43],[6,2,9,8,17,14,65,63,92,66,0]),([w25,w11,w4,w1,w0,w6],[9,2,3,6,8,4,1,7,30,14,31,13,81,65]),([w4,w3,w1,w257,w2,w0],[9,1,8,2,6,21,14,4,7,10,12,3,71,75,73,74])]
noncomputable def s13_G5x43:=[([w87,w3,w1,w8,w2,w0],[3,4,2,5,11,1,23,103,8,12,63]),([w26,w31,w3,w1,w2,w0],[1,13,2,8,3,4,18,14,9,32,5,16,0]),([w4,w218,w3,w1,w2,w0],[16,1,5,8,17,4,9,13,20,76,72]),([w3,w15,w1,w12,w0,w5],[1,2,3,7,15,10,9,17,4,23,5,16,12,79,70,0]),([w3,w15,w1,w2,w0,w5],[1,2,3,7,15,9,10,17,4,5,6,16,12,62,63,68,0]),([w10,w3,w1,w12,w0],[1,2,37,7,15,9,10,4,17,65,5,66,67,0]),([w67,w10,w3,w1,w2,w0],[1,10,7,15,21,9,4,16,6,8,5,17,66,65,0]),([w17,w31,w3,w1,w2,w0],[1,5,14,4,2,3,8,6,13,12,62]),([w104,w34,w3,w1,w2,w0],[1,2,7,13,6,25,10,5,18,24,8,17,4,64,62,70,0])]
noncomputable def s13_G5x44:=[([w3,w71,w1,w2,w0,w5],[3,4,10,2,9,15,7,63,6,16,104,0]),([w13,w19,w3,w1,w2,w0],[2,4,1,3,6,5,19,8,11,24,12,64,71,0]),([w13,w3,w1,w2,w0,w5],[2,5,1,11,4,3,6,7,12,62,64,0]),([w10,w19,w3,w1,w2,w0],[3,4,8,24,15,1,5,2,10,18,34,64,63,0]),([w3,w150,w1,w2,w0,w5],[1,2,10,7,15,16,3,63,6,62,65,0]),([w10,w3,w1,w2,w0,w5],[1,2,3,7,15,6,10,5,17,4,18,8,62,63,64,0]),([w10,w3,w1,w12,w0,w5],[1,2,3,7,15,10,5,9,17,4,18,6,20,70,79,0]),([w4,w3,w15,w1,w12,w0],[9,1,2,3,12,22,10,4,17,5,66,67,79,65,0]),([w14,w10,w4,w3,w1,w0],[3,1,2,6,8,13,4,10,5,33,17,86,66,69]),([w82,w3,w1,w2,w0,w9],[1,3,2,4,14,8,6,16,5,7,15,10,12,63,67,0])]
noncomputable def s13_G5x45:=[([w11,w4,w45,w1,w2,w0],[3,2,13,4,1,14,12,64,5,6,22,63]),([w11,w4,w35,w1,w2,w0],[3,8,2,1,4,17,19,62,15,65,69,63]),([w11,w34,w1,w2,w0],[70,8,6,17,11,1,69,13,62,64,0]),([w36,w4,w59,w1,w2,w0],[32,3,1,2,6,8,68,14,7,78,62,0]),([w26,w3,w1,w54,w2,w0],[3,13,1,7,25,10,12,68,5,17,2,64,71]),([w11,w19,w4,w2,w66,w0],[8,12,9,4,1,16,2,6,17,15,65,69,80,64]),([w39,w4,w2,w0,w6],[77,9,6,3,1,8,22,17,4,62,2,35,0]),([w25,w4,w7,w0,w6],[9,81,1,3,2,6,4,22,8,21,5,92,31,13,82,77,0])]
noncomputable def s13_G5x46:=[([w27,w7,w1,w2,w0,w5],[2,4,3,1,10,22,15,9,5,6,16,63,0]),([w25,w4,w3,w1,w8,w0],[2,1,8,4,5,6,19,67,11,9,7,14,64,69,107,0]),([w26,w7,w1,w2,w0,w5],[25,7,13,6,2,4,5,9,1,10,63,64,80,0]),([w17,w19,w7,w1,w2,w0],[2,4,1,24,5,8,12,63,6,15,3]),([w11,w1,w2,w0,w5],[70,31,11,3,1,6,2,62,7,15,63,64,77,0]),([w11,w1,w12,w0,w5],[70,17,11,4,2,3,7,1,15,9,10,12,77,93,79,0]),([w70,w1,w2,w0,w5],[70,21,11,1,3,6,2,15,7,62,63,68,0]),([w14,w27,w3,w1,w0,w5],[4,2,10,11,1,22,67,5,6,16,27]),([w14,w26,w3,w1,w0,w5],[1,25,2,10,14,4,15,67,5,16,6,13,84,86,0]),([w49,w1,w2,w0,w5],[3,2,6,9,7,1,11,15,62,87,12,63,0])]
noncomputable def s13_G5x47:=[([w27,w4,w7,w2,w0,w6],[2,4,1,3,22,9,10,6,64,5,28,17,21,0]),([w3,w1,w261,w8,w2,w0],[4,2,8,12,5,1,11,9,63,6,3,67]),([w26,w4,w7,w2,w0,w6],[3,8,6,10,25,1,4,19,5,7,18,17,2,21,64,62,0]),([w11,w1,w2,w43,w5],[70,6,2,17,11,3,15,7,62,1,64,63,0]),([w16,w11,w1,w2,w0,w5],[3,2,6,9,1,62,7,11,12]),([w21,w15,w1,w2,w0,w5],[3,1,2,7,15,10,9,4,5,6,16,12,62,63,68,0]),([w3,w60,w1,w40,w2,w0],[4,8,12,2,1,3,63,5,6,64,67]),([w48,w29,w3,w1,w8,w0],[4,5,11,1,9,13,67,25,24,3,16,65,0]),([w59,w1,w2,w0,w5],[1,2,10,11,6,13,3,63,7,67,62,64,0]),([w10,w7,w1,w2,w0,w5],[2,15,7,3,6,4,5,17,1,10,18,8,64,0]),([w62,w1,w2,w0,w5],[3,2,10,15,11,70,16,7,5,63,6,66,67,0]),([w14,w10,w3,w1,w0,w5],[1,3,2,15,7,10,6,4,5,16,17,33,8,84,0])]
noncomputable def s13_G5x48:=[([w175,w4,w3,w1,w2,w0],[1,6,8,2,3,68,5,7,10,17,72,71]),([w11,w4,w8,w2,w66,w0],[12,8,6,24,19,4,1,21,2,63,7,64,80,65,69]),([w11,w19,w1,w2,w0,w5],[3,4,15,9,24,1,22,5,7,6,19,34,16,63,62,0]),([w11,w1,w2,w0,w5,w157],[2,11,17,3,4,1,6,63,5,70,77,0]),([w24,w11,w1,w2,w0,w5],[3,4,2,15,9,11,17,6,5,1,7,34,16,12,70,62,77,0]),([w17,w3,w15,w1,w2,w5],[1,2,7,15,3,12,10,4,17,26,5,8,28,64,62,63,0]),([w10,w4,w113,w1,w2,w0],[2,6,8,3,1,13,4,10,5,18,17,64,62,73]),([w82,w4,w7,w2,w0,w6],[3,4,1,2,22,8,10,6,5,9,17,21,12,0]),([w86,w4,w7,w2,w0,w6],[3,6,1,4,2,10,9,5,7,28,18,17,21,12,81,0])]
noncomputable def s13_G5x49:=[([w11,w1,w2,w0,w5,w9],[2,3,1,6,11,4,5,15,7,17,8,70,77,64,0]),([w38,w1,w2,w0,w5],[77,1,11,70,6,31,39,7,62,63,64,0]),([w14,w4,w3,w15,w1,w0],[3,1,2,16,22,13,4,10,17,5,86,66,69,0]),([w11,w148,w1,w2,w0],[6,2,7,3,4,17,11,44,63,15,24,31,62,64,65,0]),([w11,w57,w1,w2,w0],[77,64,2,6,3,7,1,12,11,31,69,0])]
noncomputable def s13_G5x50:=[([w4,w3,w1,w2,w0,w280],[5,14,9,2,1,3,8,68,7,6,64,71]),([w4,w3,w1,w2,w0,w22],[5,14,9,2,1,3,8,68,6,64,72,0]),([w27,w35,w3,w1,w2,w0],[4,3,22,1,2,8,10,16,6,5,11,17,15,67]),([w16,w4,w7,w8,w2,w0],[2,3,4,1,12,13,5,10,8,14,63,64]),([w26,w35,w3,w1,w2,w0],[1,3,8,13,6,10,4,25,2,9,5,17,67,62,0]),([w4,w7,w1,w72,w2,w0],[9,12,2,6,25,8,4,1,7,65]),([w17,w45,w3,w1,w2,w0],[5,14,3,1,4,2,8,9,13,12,62])]
noncomputable def s13_G5x51:=[([w13,w3,w46,w1,w2,w0],[2,5,3,4,11,44,6,9,7,1,26,12,103,0]),([w10,w3,w46,w1,w2,w0],[3,7,2,4,6,13,10,17,5,1,44,8,73,64]),([w106,w4,w3,w2,w0,w6],[6,14,3,23,8,21,68,7,2,62,65]),([w13,w51,w3,w1,w2,w0],[11,5,3,2,1,6,12,7,4,43,26,73,64,0]),([w10,w51,w3,w1,w2,w0],[3,7,13,2,1,6,10,5,4,18,17,43,73,62]),([w3,w1,w8,w2,w0,w76],[4,3,5,9,11,6,1,13,63,42,16,67,64,0]),([w3,w1,w8,w2,w0,w55],[1,2,3,5,11,9,4,8,67,97,65,0]),([w13,w4,w3,w1,w2,w0],[1,6,5,14,4,3,2,8,12,72,64,0]),([w10,w4,w3,w1,w2,w0],[1,6,3,2,8,13,4,10,5,18,17,71,72,75,73]),([w13,w4,w3,w1,w2,w85],[6,4,5,14,1,12,3,9,67,25,41,26,29,2,74]),([w4,w3,w1,w258,w2,w0],[1,6,5,14,4,3,2,13,12,72,64]),([w4,w3,w73,w2,w0,w6],[9,1,2,14,3,5,4,62,11,7,28,12,65,71]),([w4,w226,w1,w72,w2,w0],[9,12,2,4,6,25,8,1,65,7]),([w3,w1,w12,w0,w76,w5],[10,1,11,4,5,70,66,9,79,67]),([w10,w4,w3,w1,w12,w0],[1,3,2,20,13,4,10,5,18,17,67,66,65,79,0]),([w17,w16,w3,w60,w2,w0],[2,1,4,3,11,5,66,6,9,15,8,71]),([w4,w3,w60,w2,w0,w6],[9,2,1,4,30,8,5,3,14,11,10,68,67,66])]
noncomputable def s13_G5x52:=[([w3,w1,w2,w0,w56,w5],[10,1,2,11,4,3,9,63,16,62,106,94]),([w27,w21,w1,w2,w0,w5],[2,4,11,3,10,63,5,7,6,9,16,62,67]),([w173,w4,w3,w1,w2,w0],[12,5,14,6,3,1,2,13,68,64]),([w26,w21,w1,w2,w0,w5],[25,1,14,2,10,4,15,5,63,9,6,62,89,0]),([w3,w1,w2,w0,w22,w9],[1,2,5,11,4,3,9,18,16,7,68,72,0]),([w4,w3,w1,w2,w0,w285],[9,1,2,5,14,4,6,8,7,10,3,12,75,73,76,74]),([w4,w3,w1,w2,w0,w274],[5,14,9,8,20,68,16,64,7,6,76,74,71]),([w4,w3,w1,w2,w0,w283],[9,1,2,6,8,21,14,4,7,10,3,12,75,73,71,74]),([w4,w3,w1,w2,w0,w277],[14,9,2,21,20,68,3,64,11,7,66,71,76]),([w17,w10,w3,w1,w2,w5],[1,2,7,15,3,8,10,20,4,6,5,12,17,29,63,62]),([w4,w3,w1,w12,w0,w6],[9,1,2,3,14,20,91,32,11,7,12,67,66,68,65,0]),([w4,w3,w1,w2,w96,w6],[9,1,66,6,14,16,32,68,13,65,62,0]),([w42,w4,w1,w2,w0,w6],[4,6,2,23,8,3,68,62,7,5,65,0]),([w4,w3,w1,w37,w0,w6],[9,1,2,6,8,14,4,3,7,30,10,12,65,74,0]),([w4,w3,w1,w153,w0,w6],[9,1,2,6,8,14,4,3,7,30,10,12,65,78,74,0]),([w4,w3,w1,w267,w0,w6],[9,1,6,8,82,68,7,14,64,74]),([w4,w3,w1,w23,w0,w6],[9,1,6,8,14,82,32,7,68,12,66,65]),([w4,w235,w1,w2,w0,w6],[9,1,2,6,8,68,7,62,10,3,76,77]),([w140,w34,w3,w1,w2,w0],[1,7,2,13,9,25,10,6,5,16,12,17,4,62,70,68,0])]
noncomputable def s13_G5x53:=[([w3,w1,w8,w2,w0,w56],[1,2,11,9,7,6,3,63,64,96,0]),([w203,w3,w1,w2,w0,w5],[10,3,4,11,2,1,63,6,67]),([w13,w29,w3,w1,w2,w0],[4,11,5,1,6,3,9,12,16,7,2,69,0]),([w91,w3,w1,w2,w0,w5],[4,3,7,15,16,5,63,67,6,33,66,62]),([w10,w29,w3,w1,w2,w0],[1,7,13,10,4,6,21,65,66,5,33,2,17,69]),([w69,w3,w1,w2,w0,w5],[1,3,7,15,16,21,67,6,31,4,66,62,63,65,0]),([w178,w3,w1,w2,w0,w5],[1,2,15,6,7,3,63,10,68,62,65]),([w17,w3,w1,w2,w5,w6],[4,11,7,20,66,1,67,62,30,28,12,63,0]),([w14,w3,w15,w1,w0,w5],[4,2,3,7,15,10,16,1,9,17,27,5,6,84,0]),([w101,w3,w1,w12,w0,w5],[4,7,15,9,1,5,70,2,16,67,66,0]),([w101,w3,w1,w2,w0,w5],[1,3,7,15,16,5,4,70,6,33,66,67]),([w14,w11,w4,w1,w0],[77,1,19,2,16,6,13,8,4,17,63,69,64])]
noncomputable def s13_G5x54:=[([w3,w1,w8,w2,w0,w22],[1,2,3,5,11,9,8,6,68,18,72,0]),([w4,w64,w1,w2,w0,w6],[9,2,1,14,8,68,11,27,7,10,25,67,62,69,0]),([w14,w11,w3,w1,w0,w5],[2,7,16,3,6,15,27,1,10,11,8,63,84,66,65,0]),([w14,w11,w4,w1,w0,w5],[1,19,17,4,3,2,86,10,13,16,65,0]),([w4,w114,w1,w8,w2,w0],[2,12,3,4,1,8,63,19,7,6,64]),([w11,w4,w65,w8,w2,w0],[3,2,4,1,12,13,11,24,10,14,8,64,63]),([w4,w216,w3,w1,w2,w0],[9,1,14,2,8,21,4,11,16,7,25,71,74,64,73,76]),([w10,w21,w1,w2,w0,w5],[2,15,7,1,3,10,6,5,4,18,8,62,64,0]),([w17,w3,w40,w2,w0,w6],[1,3,2,5,4,11,62,7,63,12,64,67]),([w17,w16,w3,w1,w2,w6],[6,4,9,3,1,2,26,62,11,66]),([w11,w4,w1,w54,w2,w0],[3,2,12,4,17,19,1,62,7,63,78])]
noncomputable def s13_G5x55:=[([w106,w3,w1,w2,w0,w5],[1,3,7,13,6,23,25,10,63,2,104]),([w4,w3,w1,w2,w0,w281],[1,10,9,2,14,3,4,11,7,20,64,62,71,73,76,74]),([w112,w3,w1,w2,w0],[64,8,2,25,63,12,18,67,11,72,0]),([w13,w32,w4,w1,w2,w0],[4,2,3,14,5,1,6,8,12,63,68,0]),([w13,w4,w3,w1,w2,w6],[8,3,1,6,2,12,4,19,64,11,41,26,5,0]),([w4,w7,w1,w73,w2,w0],[2,9,8,12,4,1,63,5,7,64,65]),([w4,w228,w1,w73,w2,w0],[2,9,8,4,12,5,1,63,7,64,65]),([w4,w3,w72,w2,w0,w6],[9,1,14,2,6,8,4,21,25,7,62,12,65]),([w7,w15,w1,w2,w0,w5],[3,1,2,7,15,9,17,4,5,6,10,16,12,62,63,0]),([w10,w3,w1,w2,w0,w97],[3,10,1,2,7,15,17,5,4,6,8,62,73,64,0]),([w10,w18,w3,w1,w2,w0],[3,15,7,10,6,2,37,17,73,62,5,1,18]),([w3,w1,w12,w128,w0,w5],[1,7,5,9,15,70,4,3,6,66,79,67,0]),([w3,w1,w2,w128,w0,w5],[1,5,9,7,6,15,70,4,66,62,67,0]),([w10,w18,w4,w1,w2,w0],[3,1,2,20,13,4,10,62,63,5,34,0]),([w4,w3,w15,w2,w0,w6],[9,2,1,3,14,10,68,7,28,62,5,21,64,0]),([w104,w4,w3,w1,w2,w0],[1,6,24,8,25,13,4,10,5,18,2,17,71,72,75,73])]
noncomputable def s13_G5x56:=[([w4,w3,w71,w2,w0,w6],[23,2,4,3,20,21,49,64,6,7,1,5,62,65,0]),([w13,w30,w3,w1,w2,w0],[1,5,11,6,4,25,2,16,7,3,12,97,0]),([w32,w4,w1,w2,w0,w6],[4,6,2,23,3,8,68,62,7,5,65,0]),([w3,w1,w2,w0,w22,w5],[5,1,2,11,4,3,9,18,16,7,8,6,68,72]),([w91,w4,w3,w2,w0,w6],[1,9,4,14,8,5,16,20,66,11,10,7,65,64,71]),([w69,w4,w3,w2,w0,w6],[1,9,2,14,3,21,68,10,7,28,66,64,62,67,0]),([w10,w30,w3,w1,w2,w0],[1,8,6,10,7,21,13,4,65,16,69,5,3,17,0]),([w143,w15,w1,w2,w0,w5],[3,7,15,2,9,1,4,5,6,10,16,12,63,0]),([w18,w4,w1,w2,w0,w6],[1,23,2,3,14,20,83,11,7,68,64,63,65,0]),([w10,w35,w3,w1,w2,w0],[1,2,15,8,3,4,10,6,5,18,24,17,71,62,0]),([w4,w118,w1,w2,w0,w6],[9,1,2,6,8,68,7,62,10,20,76,69])]
noncomputable def s13_D5:=(BN (BN (BN (BN (BN (BN (BL s13_G5x0) (BL s13_G5x1)) (BN (BL s13_G5x2) (BL s13_G5x3))) (BN (BN (BL s13_G5x4) (BL s13_G5x5)) (BN (BL s13_G5x6) (BL s13_G5x7)))) (BN (BN (BN (BL s13_G5x8) (BL s13_G5x9)) (BN (BL s13_G5x10) (BL s13_G5x11))) (BN (BN (BL s13_G5x12) (BL s13_G5x13)) (BN (BL s13_G5x14) (BL s13_G5x15))))) (BN (BN (BN (BN (BL s13_G5x16) (BL s13_G5x17)) (BN (BL s13_G5x18) (BL s13_G5x19))) (BN (BN (BL s13_G5x20) (BL s13_G5x21)) (BN (BL s13_G5x22) (BL s13_G5x23)))) (BN (BN (BN (BL s13_G5x24) (BL s13_G5x25)) (BN (BL s13_G5x26) (BL s13_G5x27))) (BN (BL s13_G5x28) (BN (BL s13_G5x29) (BL s13_G5x30)))))) (BN (BN (BN (BN (BL s13_G5x31) (BN (BL s13_G5x32) (BL s13_G5x33))) (BN (BN (BL s13_G5x34) (BL s13_G5x35)) (BN (BL s13_G5x36) (BL s13_G5x37)))) (BN (BN (BL s13_G5x38) (BN (BL s13_G5x39) (BL s13_G5x40))) (BN (BN (BL s13_G5x41) (BL s13_G5x42)) (BN (BL s13_G5x43) (BL s13_G5x44))))) (BN (BN (BN (BL s13_G5x45) (BL s13_G5x46)) (BN (BL s13_G5x47) (BN (BL s13_G5x48) (BL s13_G5x49)))) (BN (BN (BN (BL s13_G5x50) (BL s13_G5x51)) (BN (BL s13_G5x52) (BL s13_G5x53))) (BN (BL s13_G5x54) (BN (BL s13_G5x55) (BL s13_G5x56)))))))
set_option maxHeartbeats 0 in theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x1 : K true s13_T s13_t 4 s13_D4 s13_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x2 : K true s13_T s13_t 4 s13_D4 s13_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x3 : K true s13_T s13_t 4 s13_D4 s13_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x4 : K true s13_T s13_t 4 s13_D4 s13_G5x4 = true := rfl
theorem s13_C5x5 : K true s13_T s13_t 4 s13_D4 s13_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x6 : K true s13_T s13_t 4 s13_D4 s13_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x7 : K true s13_T s13_t 4 s13_D4 s13_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x8 : K true s13_T s13_t 4 s13_D4 s13_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x9 : K true s13_T s13_t 4 s13_D4 s13_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x10 : K true s13_T s13_t 4 s13_D4 s13_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x11 : K true s13_T s13_t 4 s13_D4 s13_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x12 : K true s13_T s13_t 4 s13_D4 s13_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x13 : K true s13_T s13_t 4 s13_D4 s13_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x14 : K true s13_T s13_t 4 s13_D4 s13_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x15 : K true s13_T s13_t 4 s13_D4 s13_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x16 : K true s13_T s13_t 4 s13_D4 s13_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x17 : K true s13_T s13_t 4 s13_D4 s13_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x18 : K true s13_T s13_t 4 s13_D4 s13_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x19 : K true s13_T s13_t 4 s13_D4 s13_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x20 : K true s13_T s13_t 4 s13_D4 s13_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x21 : K true s13_T s13_t 4 s13_D4 s13_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x22 : K true s13_T s13_t 4 s13_D4 s13_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x23 : K true s13_T s13_t 4 s13_D4 s13_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x24 : K true s13_T s13_t 4 s13_D4 s13_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x25 : K true s13_T s13_t 4 s13_D4 s13_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x26 : K true s13_T s13_t 4 s13_D4 s13_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x27 : K true s13_T s13_t 4 s13_D4 s13_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x28 : K true s13_T s13_t 4 s13_D4 s13_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x29 : K true s13_T s13_t 4 s13_D4 s13_G5x29 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x30 : K true s13_T s13_t 4 s13_D4 s13_G5x30 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x31 : K true s13_T s13_t 4 s13_D4 s13_G5x31 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x32 : K true s13_T s13_t 4 s13_D4 s13_G5x32 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x33 : K true s13_T s13_t 4 s13_D4 s13_G5x33 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x34 : K true s13_T s13_t 4 s13_D4 s13_G5x34 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x35 : K true s13_T s13_t 4 s13_D4 s13_G5x35 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x36 : K true s13_T s13_t 4 s13_D4 s13_G5x36 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x37 : K true s13_T s13_t 4 s13_D4 s13_G5x37 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x38 : K true s13_T s13_t 4 s13_D4 s13_G5x38 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x39 : K true s13_T s13_t 4 s13_D4 s13_G5x39 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x40 : K true s13_T s13_t 4 s13_D4 s13_G5x40 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x41 : K true s13_T s13_t 4 s13_D4 s13_G5x41 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x42 : K true s13_T s13_t 4 s13_D4 s13_G5x42 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x43 : K true s13_T s13_t 4 s13_D4 s13_G5x43 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x44 : K true s13_T s13_t 4 s13_D4 s13_G5x44 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x45 : K true s13_T s13_t 4 s13_D4 s13_G5x45 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x46 : K true s13_T s13_t 4 s13_D4 s13_G5x46 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x47 : K true s13_T s13_t 4 s13_D4 s13_G5x47 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x48 : K true s13_T s13_t 4 s13_D4 s13_G5x48 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x49 : K true s13_T s13_t 4 s13_D4 s13_G5x49 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x50 : K true s13_T s13_t 4 s13_D4 s13_G5x50 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x51 : K true s13_T s13_t 4 s13_D4 s13_G5x51 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x52 : K true s13_T s13_t 4 s13_D4 s13_G5x52 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x53 : K true s13_T s13_t 4 s13_D4 s13_G5x53 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x54 : K true s13_T s13_t 4 s13_D4 s13_G5x54 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x55 : K true s13_T s13_t 4 s13_D4 s13_G5x55 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x56 : K true s13_T s13_t 4 s13_D4 s13_G5x56 = true := rfl
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LN (LN (LN (LN (LN (LN (LL s13_B s13_W s13_I4 s13_C5x0) (LL s13_B s13_W s13_I4 s13_C5x1)) (LN (LL s13_B s13_W s13_I4 s13_C5x2) (LL s13_B s13_W s13_I4 s13_C5x3))) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x4) (LL s13_B s13_W s13_I4 s13_C5x5)) (LN (LL s13_B s13_W s13_I4 s13_C5x6) (LL s13_B s13_W s13_I4 s13_C5x7)))) (LN (LN (LN (LL s13_B s13_W s13_I4 s13_C5x8) (LL s13_B s13_W s13_I4 s13_C5x9)) (LN (LL s13_B s13_W s13_I4 s13_C5x10) (LL s13_B s13_W s13_I4 s13_C5x11))) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x12) (LL s13_B s13_W s13_I4 s13_C5x13)) (LN (LL s13_B s13_W s13_I4 s13_C5x14) (LL s13_B s13_W s13_I4 s13_C5x15))))) (LN (LN (LN (LN (LL s13_B s13_W s13_I4 s13_C5x16) (LL s13_B s13_W s13_I4 s13_C5x17)) (LN (LL s13_B s13_W s13_I4 s13_C5x18) (LL s13_B s13_W s13_I4 s13_C5x19))) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x20) (LL s13_B s13_W s13_I4 s13_C5x21)) (LN (LL s13_B s13_W s13_I4 s13_C5x22) (LL s13_B s13_W s13_I4 s13_C5x23)))) (LN (LN (LN (LL s13_B s13_W s13_I4 s13_C5x24) (LL s13_B s13_W s13_I4 s13_C5x25)) (LN (LL s13_B s13_W s13_I4 s13_C5x26) (LL s13_B s13_W s13_I4 s13_C5x27))) (LN (LL s13_B s13_W s13_I4 s13_C5x28) (LN (LL s13_B s13_W s13_I4 s13_C5x29) (LL s13_B s13_W s13_I4 s13_C5x30)))))) (LN (LN (LN (LN (LL s13_B s13_W s13_I4 s13_C5x31) (LN (LL s13_B s13_W s13_I4 s13_C5x32) (LL s13_B s13_W s13_I4 s13_C5x33))) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x34) (LL s13_B s13_W s13_I4 s13_C5x35)) (LN (LL s13_B s13_W s13_I4 s13_C5x36) (LL s13_B s13_W s13_I4 s13_C5x37)))) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x38) (LN (LL s13_B s13_W s13_I4 s13_C5x39) (LL s13_B s13_W s13_I4 s13_C5x40))) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x41) (LL s13_B s13_W s13_I4 s13_C5x42)) (LN (LL s13_B s13_W s13_I4 s13_C5x43) (LL s13_B s13_W s13_I4 s13_C5x44))))) (LN (LN (LN (LL s13_B s13_W s13_I4 s13_C5x45) (LL s13_B s13_W s13_I4 s13_C5x46)) (LN (LL s13_B s13_W s13_I4 s13_C5x47) (LN (LL s13_B s13_W s13_I4 s13_C5x48) (LL s13_B s13_W s13_I4 s13_C5x49)))) (LN (LN (LN (LL s13_B s13_W s13_I4 s13_C5x50) (LL s13_B s13_W s13_I4 s13_C5x51)) (LN (LL s13_B s13_W s13_I4 s13_C5x52) (LL s13_B s13_W s13_I4 s13_C5x53))) (LN (LL s13_B s13_W s13_I4 s13_C5x54) (LN (LL s13_B s13_W s13_I4 s13_C5x55) (LL s13_B s13_W s13_I4 s13_C5x56)))))))
noncomputable def s13_G6x0:=[([w32,w4,w1,w8,w2,w0],[63,2,8,3,12,5,4,1,19,6,85,68,90,7,0]),([w16,w44,w4,w3,w1,w2,w0],[6,1,13,16,12,66,14,9,68,8,65,64,69,0]),([w30,w3,w1,w8,w2,w0],[90,8,1,12,6,2,5,9,11,4,25,63,74,64,0]),([w16,w4,w3,w1,w8,w2,w0],[1,2,3,4,6,13,12,19,64,5,8,14,35,68,0]),([w36,w4,w3,w1,w8,w2,w0],[1,3,2,6,8,4,5,63,19,7,62,10,35,64,85,0]),([w4,w3,w1,w8,w2,w156,w0],[4,12,8,24,6,5,1,67,16,2,7,19,3,69,85,63,0]),([w26,w4,w3,w65,w1,w2,w0],[3,1,13,6,12,10,25,24,68,5,17,14,8,48,78,64,63,0]),([w16,w4,w45,w3,w1,w2,w0],[1,2,3,4,19,13,12,14,64,6,5,22,29,71,0]),([w210,w3,w1,w2,w0],[62,67,8,5,6,1,11,63,7,12,66,73,64,76]),([w164,w3,w1,w2,w0],[62,65,8,5,6,71,12,7,66,1,64])]
noncomputable def s13_G6x1:=[([w17,w3,w1,w2,w5],[63,5,2,67,8,4,12,10,7,15,3,72,0]),([w103,w4,w3,w1,w8,w2,w0],[1,3,2,8,4,5,6,19,12,11,9,7,10,62,63,85,0]),([w19,w4,w3,w1,w2,w0,w5],[4,2,13,5,63,67,62,64,9,19,66,0]),([w16,w30,w4,w3,w1,w2,w0],[1,9,14,12,66,13,65,64,8,3,32,11,71,69,68,0]),([w4,w3,w1,w12,w0],[67,5,4,65,2,12,9,20,14,71,7,1,66,64,0]),([w3,w1,w54,w2,w0],[62,11,66,1,9,7,10,3,12,6,2,64,73,0]),([w4,w3,w1,w54,w2,w0],[62,19,3,2,4,10,13,1,12,66,64,22,71,73,0]),([w16,w4,w3,w1,w2,w6],[64,6,2,1,9,12,13,22,8,19,66,3,68,14,0]),([w4,w3,w1,w23,w0],[67,4,8,65,6,10,12,3,9,14,7,1,72,66,0])]
noncomputable def s13_G6x2:=[([w3,w46,w1,w8,w2,w0],[112,3,12,2,8,5,6,4,11,23,85,27,71,64,96,0]),([w51,w3,w1,w8,w2,w0],[68,2,13,5,11,3,12,85,6,4,63,64,65,69,62,96,0]),([w4,w3,w1,w8,w2,w0],[63,2,8,3,12,4,5,6,19,67,85,64,7,72,0]),([w16,w29,w4,w3,w1,w2,w0],[1,9,14,13,12,66,65,64,8,2,32,11,71,69,68,0]),([w17,w3,w1,w2,w0,w6],[62,3,9,6,4,11,1,2,66,7,63,12,67,0]),([w16,w4,w3,w1,w2,w0],[64,66,19,2,3,6,68,13,12,62,8,14,73,71,0]),([w4,w45,w3,w1,w2,w0],[1,14,5,3,12,4,2,22,6,68,13,71,64,76,74,0]),([w16,w141,w4,w3,w1,w2,w0],[2,1,25,6,19,13,68,12,10,8,14,3,29,64,78,63,0]),([w35,w3,w1,w2,w0],[62,66,17,1,24,5,15,8,3,4,6,64,0]),([w4,w35,w3,w1,w2,w0],[62,3,17,5,4,1,13,2,8,24,66,71,0]),([w80,w4,w3,w1,w2,w0],[69,9,13,8,1,2,3,17,4,16,6,66,71,73,0]),([w4,w3,w249,w1,w2,w0],[68,6,2,8,62,19,3,9,13,74,14,73,71,0])]
noncomputable def s13_G6x3:=[([w32,w4,w1,w2,w0],[63,5,2,65,8,6,14,4,68,1,7,3,75,0]),([w18,w4,w1,w2,w0],[63,5,2,65,1,14,23,3,20,68,72,7,62,0]),([w221,w3,w1,w2,w0],[62,63,15,65,5,6,20,66,64]),([w4,w118,w1,w2,w0],[67,73,8,9,2,10,52,14,6,1,68,7,77,75,0]),([w4,w241,w1,w2,w0],[62,63,65,8,5,6,26,7,68,66]),([w131,w4,w3,w2,w0],[67,62,3,20,12,5,6,65,7,66,64])]
noncomputable def s13_G6x4:=[([w29,w3,w1,w8,w2,w0],[67,4,13,5,63,24,9,3,11,12,6,7,16,2,1,64,0]),([w4,w64,w1,w2,w0],[67,5,63,2,9,8,1,14,25,68,7,83,72,0]),([w21,w1,w2,w0,w5],[62,11,3,9,6,1,5,7,15,2,10,87,12,66,73,0]),([w4,w21,w1,w2,w0,w5],[62,14,3,5,1,2,10,22,13,63,87,66,64,89,69,0]),([w4,w3,w123,w2,w0],[62,63,65,8,5,6,68,7,12,66]),([w24,w4,w3,w1,w2,w0],[64,2,3,5,14,9,12,13,68,16,6,10,8,75,73,74,76,0]),([w4,w3,w1,w254,w2,w0],[69,63,12,2,8,6,16,66,67,4,7]),([w4,w3,w1,w40,w2,w0],[63,2,12,3,8,6,4,5,67,7,1,64,75,72,0])]
noncomputable def s13_G6x5:=[([w4,w3,w1,w2,w0,w6,w158],[6,2,9,1,8,68,62,7,14,3,65,66,64,0]),([w19,w4,w7,w1,w2,w0],[64,24,8,4,1,2,9,5,13,16,80,6,18,85,63,69,62,0]),([w38,w4,w1,w2,w0,w6],[9,3,6,1,8,14,22,4,2,62,68,19,77,30,65,63,0]),([w25,w4,w3,w1,w0,w6],[66,1,9,14,6,2,3,23,22,8,4,19,92,13,68,76,69,0]),([w19,w3,w1,w2,w0,w5],[4,3,15,9,5,1,19,22,24,63,16,62,2,6,18,67,66,68,0]),([w3,w1,w12,w2,w0,w5],[70,5,1,15,66,10,9,4,7,3,67,0]),([w4,w7,w2,w0,w6],[62,3,9,6,4,1,5,10,22,8,2,81,17,12,0]),([w77,w11,w4,w1,w2,w0],[77,64,20,1,13,6,65,2,4,31,63,69,0]),([w14,w4,w3,w1,w0],[69,66,1,2,3,17,5,13,8,4,16,6,67,0]),([w11,w4,w1,w2,w0,w85],[77,9,6,8,65,17,13,1,19,4,62,63,64,0])]
noncomputable def s13_G6x6:=[([w19,w68,w4,w3,w1,w2,w0],[3,13,5,2,63,32,64,62,6,9,19,67,66,0]),([w7,w1,w2,w0,w5],[62,3,10,5,1,6,9,7,15,2,81,11,12,66,0]),([w4,w7,w1,w2,w0,w5],[62,3,10,5,4,2,1,22,13,63,81,64,65,69,0]),([w11,w4,w1,w2,w0,w6],[9,2,6,3,8,22,1,4,14,62,19,64,77,30,65,63,0]),([w11,w4,w1,w2,w66,w0],[77,9,12,6,8,65,1,31,13,4,69,63,64,0]),([w3,w1,w2,w0,w5,w9],[1,3,5,11,15,7,6,4,2,37,62,10,66,8,63,67,64,0]),([w4,w3,w1,w2,w0,w5,w9],[1,3,14,5,4,2,7,13,6,10,8,62,63,67,66,64,0]),([w11,w4,w1,w2,w0,w43],[6,2,63,17,14,9,3,8,65,62,64,0]),([w4,w3,w1,w93,w2,w0],[68,6,8,2,4,3,5,65,71,7,1,75,72,0]),([w48,w11,w4,w1,w2,w0],[65,6,62,14,1,13,4,9,8,19,69,3,63,64,0])]
noncomputable def s13_G6x7:=[([w44,w3,w1,w2,w0,w5],[70,15,16,10,1,66,11,6,3,7,67,62,0]),([w16,w3,w1,w2,w0,w5],[62,3,6,9,4,2,1,11,66,7,12,67,68,0]),([w24,w4,w3,w1,w2,w0,w5],[1,3,14,5,4,2,10,7,13,9,12,64,62,63,67,66,68,0]),([w34,w3,w1,w2,w0],[62,11,74,1,9,7,10,6,2,13,25,67,73,0]),([w4,w34,w3,w1,w2,w0],[67,4,5,62,2,17,13,8,74,1,64,73,0]),([w4,w7,w1,w8,w2,w0],[3,13,2,6,4,12,1,5,63,8,85,64,80,69,62,0]),([w108,w3,w1,w2,w0,w5],[87,11,7,10,67,63,15,6,66,68,62]),([w18,w1,w2,w0,w5],[10,3,5,15,7,1,83,2,70,27,63,11,62,66,65,0]),([w17,w11,w1,w2,w0],[63,2,8,3,12,6,9,77,11,1,7,62,93,0]),([w130,w4,w7,w1,w2,w0],[81,80,16,20,12,65,6,69,4,7,62]),([w11,w4,w65,w1,w2,w0],[64,24,6,2,4,1,13,12,17,9,62,14,8,31,30,63,69,65,0]),([w4,w3,w251,w1,w2,w0],[64,66,63,8,65,6,69,7])]
noncomputable def s13_G6x8:=[([w4,w3,w1,w2,w0,w9],[1,3,6,14,5,8,4,2,13,20,46,9,75,73,10,76,74,12,0]),([w18,w3,w1,w2,w0,w5],[70,5,3,15,62,10,27,63,7,1,2,0]),([w14,w3,w1,w0,w5],[66,1,11,10,27,6,2,3,7,15,84,8,63,76,0]),([w18,w4,w1,w2,w0,w5],[63,5,2,13,10,22,1,3,83,14,70,62,68,72,65,0]),([w16,w4,w3,w1,w152,w2,w0],[6,1,4,14,12,16,13,66,9,64,20,68,0]),([w3,w1,w8,w2,w0,w5],[1,3,5,13,6,2,11,7,4,63,62,64,67,94,0]),([w4,w3,w1,w8,w2,w0,w5],[4,2,3,5,13,63,62,6,67,19,85,64,0]),([w29,w4,w7,w1,w2,w0],[69,63,5,13,4,1,65,8,9,2,64,62,0]),([w30,w3,w1,w2,w0,w5],[70,21,1,66,11,13,9,63,7,62,0]),([w24,w3,w1,w2,w0,w5],[1,3,5,11,15,7,9,4,2,16,37,62,10,66,6,68,18,12,63,67,0]),([w16,w4,w3,w1,w2,w0,w5],[4,3,2,1,14,62,19,71,22,68,12,66,0]),([w4,w3,w2,w127,w0],[67,62,8,5,65,6,12,66,9,7])]
noncomputable def s13_G6x9:=[([w4,w3,w122,w1,w2,w0],[64,65,8,5,71,2,9,6,7,3,73,75,74,72,0]),([w29,w3,w1,w2,w0,w5],[67,4,5,13,66,9,63,10,7,2,0]),([w162,w4,w3,w1,w2,w0],[64,63,2,23,62,65,11,15,14,3]),([w174,w4,w3,w1,w2,w0],[68,66,1,8,9,63,12,6,7,69,65]),([w3,w1,w2,w269,w0],[62,67,15,5,20,6,65,66,64]),([w4,w3,w1,w2,w0,w61],[63,2,10,3,6,13,14,4,1,67,18,72,0]),([w30,w4,w7,w1,w2,w0],[80,8,69,21,4,9,12,1,63,5,7,64,62,0]),([w82,w4,w3,w1,w2,w0,w6],[4,3,2,1,14,22,19,8,6,9,30,10,12,78,63,67,0]),([w86,w4,w3,w1,w2,w0,w6],[1,3,6,2,4,19,8,9,11,7,30,10,12,78,62,66,63,67,0])]
noncomputable def s13_G6x10:=[([w27,w4,w3,w1,w2,w0,w6],[4,2,3,1,22,9,14,8,6,19,64,11,10,63,67,0]),([w4,w3,w1,w8,w2,w0,w9],[1,3,2,8,4,5,6,19,11,7,14,12,85,63,72,67,0]),([w26,w4,w3,w1,w2,w0,w6],[1,3,8,6,14,25,4,2,62,19,47,7,78,48,10,64,63,67,0]),([w17,w4,w3,w1,w2,w0,w6],[4,3,2,1,14,62,19,63,22,12,66,67,0]),([w57,w3,w1,w2,w0],[69,7,11,66,1,21,3,2,12,6,64,73,67,0]),([w4,w57,w3,w1,w2,w0],[67,4,13,69,8,19,66,3,2,1,64,73,0])]
noncomputable def s13_G6x11:=[([w3,w46,w1,w2,w0,w5],[70,10,3,11,62,2,13,27,63,7,71,0]),([w51,w3,w1,w2,w0,w5],[70,5,2,13,62,10,3,7,63,4,64,69,0]),([w19,w3,w1,w8,w2,w0],[64,24,8,4,12,1,9,5,19,3,6,67,16,2,68,0]),([w3,w47,w1,w2,w0,w5],[70,4,10,11,6,1,38,66,2,15,67,64,0]),([w3,w1,w12,w0,w5],[10,1,11,3,15,7,70,4,9,2,66,5,79,67,63,65,0]),([w67,w3,w1,w2,w0,w5],[70,21,1,11,66,9,15,7,67,62,0]),([w4,w3,w1,w12,w0,w5],[67,4,5,13,17,22,2,3,1,14,66,70,79,63,65,0]),([w3,w1,w2,w0,w5],[62,11,66,1,3,9,10,6,2,7,15,71,73,0]),([w4,w3,w1,w2,w0,w5],[62,14,67,4,2,10,5,13,63,66,22,64,0]),([w44,w4,w7,w1,w2,w0],[80,13,16,4,69,6,8,1,10,65,64,62,0]),([w16,w4,w7,w1,w2,w0],[64,6,2,4,1,3,13,12,62,9,8,14,81,63,65,0]),([w4,w1,w2,w271,w0],[67,62,52,20,12,5,6,73,7,68,76,66])]
noncomputable def s13_G6x12:=[([w102,w4,w3,w1,w8,w2,w0],[4,12,1,5,6,19,20,3,67,2,16,7,8,69,0]),([w36,w19,w4,w3,w1,w2,w0],[3,1,2,4,9,8,5,22,24,64,19,6,10,18,63,0]),([w17,w3,w60,w1,w2,w0],[2,4,67,8,5,1,12,63,24,6,15,3,62,0]),([w110,w4,w3,w1,w2,w0],[67,4,13,69,8,9,1,19,66,0]),([w31,w4,w3,w1,w2,w0],[4,5,14,2,46,13,20,1,9,23,16,64,72,6,73,76,74,0]),([w19,w4,w3,w1,w8,w2,w0],[4,24,8,12,1,3,63,2,13,5,64]),([w68,w4,w3,w1,w8,w2,w0],[4,3,2,1,5,13,63,62,9,19,0]),([w19,w4,w3,w1,w2,w268,w0],[1,8,12,4,5,9,19,16,67,6,64,15,63]),([w3,w1,w2,w0,w5,w97],[70,10,3,11,4,62,27,1,2,7,15,63,66,0]),([w14,w4,w3,w1,w0,w5],[66,1,10,5,2,3,4,17,22,13,86,84,67,69,0]),([w4,w7,w47,w1,w2,w0],[80,8,6,64,4,1,69,65,7,2,10,62,0]),([w11,w4,w3,w1,w2,w0,w6],[6,2,8,68,9,62,1,7,14,3,65,69])]
noncomputable def s13_G6x13:=[([w4,w3,w250,w1,w2,w0],[68,66,8,6,63,67,69,9,15]),([w4,w3,w1,w74,w2,w0,w6],[6,2,9,8,68,62,3,7,14,64,65,69,0]),([w38,w4,w3,w1,w2,w0,w6],[6,3,8,9,14,68,62,1,7,2,65,0]),([w19,w4,w3,w1,w2,w0],[64,8,63,2,5,16,12,19,3,6,9,15,75,74,76,68,72,0]),([w4,w145,w3,w1,w2,w0],[64,66,20,63,6,65,62,7,3]),([w111,w4,w3,w1,w2,w0],[67,4,5,69,14,9,1,13,8,64,66,0]),([w4,w52,w1,w8,w2,w0],[3,13,2,4,6,5,12,1,19,63,85,8,64,11,80,69,62,0]),([w195,w4,w3,w1,w2,w0],[64,66,63,8,6,62,67,9,7,68]),([w4,w3,w1,w2,w0,w75],[62,14,65,5,13,2,10,71,68,73,74,0])]
noncomputable def s13_G6x14:=[([w16,w11,w4,w1,w2,w0],[64,6,2,3,4,1,12,13,19,9,77,8,14,35,63,62,65,0]),([w36,w11,w4,w1,w2,w0],[3,2,9,8,6,62,1,4,17,22,31,14,35,63,64,69,65,0]),([w4,w53,w1,w2,w0,w6],[62,3,9,6,4,14,1,2,22,8,19,81,64,78,73,69,0]),([w11,w3,w1,w2,w0,w5],[70,2,6,31,11,62,15,3,63,1,7,64,0]),([w11,w4,w1,w2,w0,w5],[63,2,19,17,4,3,1,13,22,77,70,62,64,65,0]),([w4,w7,w1,w2,w0,w6],[9,3,62,6,4,1,2,22,8,81,14,64,63,65,69,0]),([w208,w3,w1,w2,w0],[62,67,8,5,6,1,12,73,7,76,66,64])]
noncomputable def s13_G6x15:=[([w11,w19,w4,w1,w2,w0],[64,24,8,2,4,1,16,19,63,12,5,6,9,15,69,65,62,0]),([w11,w68,w4,w1,w2,w0],[63,2,3,62,14,1,6,9,13,31,22,4,64,69,65,0]),([w4,w3,w47,w1,w66,w0],[64,66,4,8,67,6,12,65,9,7,69,0]),([w184,w4,w1,w2,w0],[69,63,5,12,66,65,8,6,7,75,68]),([w38,w4,w1,w2,w0],[63,2,8,65,6,26,4,3,9,62,14,1,7,68,0]),([w25,w4,w3,w1,w0],[69,14,66,1,2,3,5,13,8,4,9,6,0])]
noncomputable def s13_G6x16:=[([w4,w3,w1,w23,w2,w0,w6],[9,1,6,8,14,4,20,66,7,3,12,65,0]),([w11,w4,w1,w2,w0],[63,2,8,65,6,12,3,62,9,14,1,7,64,0]),([w16,w4,w7,w2,w0],[62,3,1,2,4,9,6,5,10,13,12,64,81,8,0]),([w186,w4,w1,w2,w0],[69,63,5,26,66,65,8,6,7,75,68]),([w27,w4,w7,w1,w2,w0],[64,22,2,63,4,1,3,16,21,8,6,5,9,10,69,65,62,0]),([w26,w4,w7,w1,w2,w0],[80,13,25,4,6,2,8,1,78,10,5,18,64,63,85,62,0]),([w3,w1,w2,w0,w5,w6],[62,23,3,6,1,11,66,2,8,15,71,0]),([w4,w3,w1,w2,w0,w5,w6],[4,3,14,1,2,62,19,63,8,13,66,67,64,0]),([w17,w4,w7,w1,w2,w0],[80,62,3,2,4,5,8,12,13,1,63,64,0])]
noncomputable def s13_G6x17:=[([w26,w19,w3,w1,w2,w0],[64,67,4,8,16,1,2,6,18,47,5,9,15,3,68,0]),([w26,w36,w4,w3,w1,w2,w0],[1,3,2,8,6,4,10,25,62,5,63,14,18,7,17,29,64,78,0]),([w17,w19,w3,w1,w2,w0],[67,4,8,5,2,1,12,63,24,19,6,15,3,62,68,0]),([w17,w3,w1,w2,w0],[62,67,8,5,6,1,11,63,7,12,66,73,64,76]),([w17,w16,w4,w3,w1,w2,w0],[3,4,2,1,14,62,19,71,13,8,64,0]),([w214,w3,w1,w2,w0],[66,63,12,5,6,67,7,69,15,76,73]),([w31,w4,w3,w1,w2,w0,w6],[1,2,3,4,19,8,14,22,6,9,30,5,13,71,0]),([w4,w3,w1,w92,w2,w0],[62,24,9,6,4,14,13,1,8,74,19,2,71,73,76,0])]
noncomputable def s13_G6x18:=[([w27,w3,w1,w2,w0,w5],[63,2,10,4,11,3,22,16,1,15,67,5,6,72,0]),([w26,w3,w1,w2,w0,w5],[63,25,10,13,6,1,2,14,7,67,5,9,4,62,64,0]),([w19,w4,w3,w1,w2,w0,w85],[1,8,9,5,4,13,16,67,74,6,64,19,2,63,0]),([w17,w3,w1,w2,w0,w5],[4,5,2,11,1,3,62,67,10,63,66,0]),([w11,w4,w119,w1,w2,w0],[6,2,3,63,14,62,9,8,65,1,64,0])]
noncomputable def s13_G6x19:=[([w4,w3,w1,w73,w2,w0],[65,6,8,5,9,1,12,2,3,63,7,4,72,75,0]),([w11,w4,w1,w2,w155,w0],[93,77,8,6,16,12,65,15,69,63]),([w4,w3,w1,w262,w2,w0],[62,67,8,6,9,1,12,66,63,32,7]),([w172,w3,w1,w2,w0],[62,67,8,5,6,1,12,63,7,64,73,76,66]),([w4,w3,w65,w1,w2,w6],[68,6,2,12,22,8,9,13,30,62,3,48,14,66,0]),([w16,w36,w4,w3,w1,w2],[64,66,2,6,3,22,8,35,29,13,12,68,14,0]),([w212,w3,w1,w2,w0],[62,67,8,5,6,11,63,7,12,69,73,64,76]),([w106,w4,w3,w1,w2,w0],[68,6,2,8,78,65,1,25,7,10,75,0]),([w87,w4,w3,w1,w2,w0],[78,65,5,62,2,8,12,68,73,0]),([w4,w3,w60,w1,w2,w0],[68,67,8,5,9,2,3,63,6,15,64,75,74,72,0])]
noncomputable def s13_G6x20:=[([w19,w4,w3,w1,w2,w0,w22],[4,24,1,2,5,19,9,8,14,64,18,72,71,0]),([w19,w4,w3,w1,w2,w66,w0],[8,1,12,9,2,5,16,67,68,6,15,69,65,64,0]),([w4,w3,w1,w72,w2,w0],[67,4,8,9,21,12,6,65,2,25,7,1,72,75,0]),([w4,w3,w1,w84,w2,w0],[62,3,9,6,4,14,13,25,1,8,66,2,71,73,0]),([w4,w3,w151,w1,w2,w0],[68,66,1,8,6,10,3,25,13,12,17,69,71,73,76,0])]
noncomputable def s13_G6x21:=[([w4,w3,w71,w1,w2,w0],[64,20,2,63,10,65,9,3,75,7,72,0]),([w13,w4,w3,w1,w8,w2,w0],[1,2,3,4,19,6,5,12,8,11,14,71,64,72,0]),([w19,w4,w3,w1,w2,w0,w6],[1,24,4,8,2,19,22,9,64,6,14,47,5,63,67,0]),([w48,w19,w4,w3,w1,w2,w0],[4,1,19,9,5,8,2,13,67,3,6,74,16,64,0]),([w91,w4,w3,w1,w2,w0],[64,65,8,5,16,63,6,7,3,75,74,72,0]),([w69,w4,w3,w1,w2,w0],[64,67,20,2,3,21,65,9,7,75,74,72,68,0]),([w3,w15,w1,w2,w0,w5],[1,3,15,7,10,2,9,4,17,16,37,21,62,63,68,5,6,12,67,66,0]),([w4,w3,w15,w1,w2,w0,w5],[1,3,2,10,4,13,22,7,9,62,63,17,5,12,64,68,0]),([w4,w3,w1,w123,w2,w0],[68,66,1,8,6,63,65,7,62]),([w131,w4,w3,w1,w2,w0],[64,67,66,20,65,6,62,7,3])]
noncomputable def s13_G6x22:=[([w10,w3,w1,w2,w0,w5],[1,2,37,7,15,10,6,4,17,21,62,63,5,18,8,67,66,64,0]),([w4,w3,w15,w1,w2,w0],[64,22,2,1,3,10,9,12,16,13,68,72,71,17,5,21,75,73,74,76,0]),([w4,w145,w3,w2,w0],[63,66,12,5,3,6,20,65,7,62,64])]
noncomputable def s13_G6x23:=[([w77,w4,w3,w1,w8,w2,w0],[4,20,1,3,12,6,25,5,67,2,7,8,64,65,0]),([w27,w3,w1,w8,w2,w0],[64,2,4,8,3,12,67,6,11,9,63,5,7,0]),([w17,w3,w1,w8,w2,w0],[63,2,12,3,8,4,5,1,11,6,67,9,7,62,64,0]),([w48,w4,w3,w1,w8,w2,w0],[4,6,5,1,19,2,13,67,62,3,9,65,74,0]),([w11,w1,w2,w0,w5],[2,3,6,15,1,11,31,70,77,7,62,63,64,65,66,0]),([w17,w7,w1,w2,w0],[62,3,2,4,9,6,1,80,5,8,12,7,63,81,0]),([w17,w3,w1,w40,w2,w0],[4,2,3,63,12,8,5,1,67,7,62,64,0]),([w3,w1,w74,w2,w0,w5],[70,3,31,11,4,15,62,2,6,64,63,7,0]),([w4,w59,w1,w2,w0],[67,73,8,6,2,10,3,14,32,1,68,7,75,72,0]),([w4,w3,w65,w1,w8,w2,w0],[3,4,2,1,6,13,12,5,24,64,19,8,10,30,68,71,0]),([w4,w3,w1,w94,w8,w2,w0],[1,3,2,4,5,6,19,12,25,11,9,10,8,62,71,0])]
noncomputable def s13_G6x24:=[([w11,w4,w1,w8,w2,w0],[2,3,12,8,6,63,19,4,1,5,64,90,7,69,62,85,0]),([w4,w3,w1,w2,w0,w22],[9,1,14,5,3,4,2,8,68,16,20,72,6,75,76,74,0]),([w29,w4,w3,w1,w2,w0,w6],[4,1,14,38,20,9,66,65,2,11,12,71,69,0]),([w4,w3,w1,w2,w0,w6,w9],[1,3,6,2,4,19,8,11,7,9,30,5,13,62,66,71,0]),([w36,w27,w4,w3,w1,w2,w0],[3,4,2,1,9,22,10,8,64,14,6,5,17,63,0]),([w13,w4,w3,w1,w2,w0],[6,1,14,5,3,4,2,12,64,46,26,71,8,73,76,74,0]),([w4,w3,w1,w8,w2,w0,w85],[4,5,6,3,13,67,25,19,9,1,2,62,74,65,85,63,0]),([w16,w26,w4,w3,w1,w2,w0],[2,1,25,6,13,68,12,14,10,8,19,3,29,64,78,63,0]),([w10,w4,w3,w1,w2,w0],[6,1,2,46,8,13,10,4,20,17,21,71,72,75,73,5,18,76,74,0]),([w139,w4,w3,w1,w2,w0],[64,66,14,2,3,6,68,13,12,62,8,73,71,0]),([w48,w4,w3,w47,w1,w0],[66,67,14,4,65,6,25,8,9,13,24,69,0]),([w4,w3,w1,w2,w127,w0],[67,62,8,6,9,1,12,66,65,7])]
noncomputable def s13_G6x25:=[([w4,w3,w46,w1,w2,w0,w6],[2,14,8,23,3,68,62,11,7,1,78,65,69,0]),([w51,w4,w3,w1,w2,w0,w6],[2,14,8,23,3,62,68,4,11,7,71,65,69,0]),([w19,w4,w142,w3,w1,w2,w0],[1,24,4,5,9,19,2,8,3,64,6,10,18,63,0]),([w48,w29,w4,w3,w1,w0],[67,4,5,14,13,69,24,2,9,8,65,25,3,66,0]),([w17,w16,w3,w1,w2,w0],[62,3,2,6,4,9,1,11,66,15,8,71,0]),([w4,w3,w47,w1,w2,w0,w6],[6,4,9,8,1,20,14,66,7,2,64,76,68,0]),([w77,w44,w4,w3,w1,w0],[68,67,6,2,66,3,20,65,16,69,7,0]),([w4,w3,w1,w23,w0,w6],[9,1,3,14,8,6,4,2,22,82,23,19,66,65,30,12,67,68,0]),([w98,w4,w3,w1,w2,w0,w6],[9,1,2,6,8,14,66,16,32,7,3,12,65,62,0]),([w4,w3,w1,w2,w0,w6],[62,3,9,6,4,14,1,2,66,19,22,8,64,71,73,76,0]),([w4,w3,w1,w2,w0,w43],[62,63,2,65,8,6,9,3,14,64,74,0])]
noncomputable def s13_G6x26:=[([w4,w3,w1,w8,w2,w0,w6],[1,3,2,6,8,4,19,62,11,7,63,14,30,5,64,85,67,0]),([w10,w4,w3,w1,w2,w0,w5],[1,3,2,10,4,13,22,62,63,5,7,6,17,8,64,0]),([w44,w4,w3,w1,w2,w0,w6],[9,1,8,6,66,14,16,2,32,7,20,64,65,62,69,0]),([w16,w4,w3,w1,w2,w0,w6],[6,4,2,9,1,3,62,14,66,68,0]),([w4,w3,w1,w8,w2,w66,w0],[4,8,12,6,67,5,24,2,7,1,64,69,65,85,63,0]),([w4,w3,w1,w2,w0,w76],[66,1,14,65,5,38,10,9,71,13,64,75,0]),([w4,w3,w1,w2,w0,w55],[66,1,14,65,5,8,4,9,67,64,0]),([w30,w4,w3,w1,w2,w0,w6],[1,14,8,9,20,66,65,3,32,11,7,12,62,71,69,0]),([w4,w3,w1,w2,w0,w129],[66,1,67,9,38,65,6,10,14,75,64,0]),([w4,w3,w1,w2,w0,w96],[66,1,67,9,13,65,6,16,4,10,14,0]),([w4,w3,w1,w2,w0,w56],[63,2,10,9,14,1,3,22,4,67,64,11,72,75,74,0]),([w108,w4,w3,w1,w2,w0,w6],[16,14,8,20,68,114,6,9,62,7,76,66])]
noncomputable def s13_D6:=(BN (BN (BN (BN (BN (BL s13_G6x0) (BL s13_G6x1)) (BN (BN (BL s13_G6x2) (BL s13_G6x3)) (BL s13_G6x4))) (BN (BL s13_G6x5) (BL s13_G6x6))) (BN (BN (BN (BL s13_G6x7) (BL s13_G6x8)) (BN (BL s13_G6x9) (BN (BL s13_G6x10) (BL s13_G6x11)))) (BN (BL s13_G6x12) (BL s13_G6x13)))) (BN (BN (BN (BN (BL s13_G6x14) (BL s13_G6x15)) (BL s13_G6x16)) (BN (BN (BN (BL s13_G6x17) (BL s13_G6x18)) (BL s13_G6x19)) (BN (BL s13_G6x20) (BN (BL s13_G6x21) (BL s13_G6x22))))) (BN (BL s13_G6x23) (BN (BN (BL s13_G6x24) (BL s13_G6x25)) (BL s13_G6x26)))))
set_option maxHeartbeats 0 in theorem s13_C6x0 : K true s13_T s13_t 5 s13_D5 s13_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x1 : K true s13_T s13_t 5 s13_D5 s13_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x2 : K true s13_T s13_t 5 s13_D5 s13_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x3 : K true s13_T s13_t 5 s13_D5 s13_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x4 : K true s13_T s13_t 5 s13_D5 s13_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x5 : K true s13_T s13_t 5 s13_D5 s13_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x6 : K true s13_T s13_t 5 s13_D5 s13_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x7 : K true s13_T s13_t 5 s13_D5 s13_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x8 : K true s13_T s13_t 5 s13_D5 s13_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x9 : K true s13_T s13_t 5 s13_D5 s13_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x10 : K true s13_T s13_t 5 s13_D5 s13_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x11 : K true s13_T s13_t 5 s13_D5 s13_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x12 : K true s13_T s13_t 5 s13_D5 s13_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x13 : K true s13_T s13_t 5 s13_D5 s13_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x14 : K true s13_T s13_t 5 s13_D5 s13_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x15 : K true s13_T s13_t 5 s13_D5 s13_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x16 : K true s13_T s13_t 5 s13_D5 s13_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x17 : K true s13_T s13_t 5 s13_D5 s13_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x18 : K true s13_T s13_t 5 s13_D5 s13_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x19 : K true s13_T s13_t 5 s13_D5 s13_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x20 : K true s13_T s13_t 5 s13_D5 s13_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x21 : K true s13_T s13_t 5 s13_D5 s13_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x22 : K true s13_T s13_t 5 s13_D5 s13_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x23 : K true s13_T s13_t 5 s13_D5 s13_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x24 : K true s13_T s13_t 5 s13_D5 s13_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x25 : K true s13_T s13_t 5 s13_D5 s13_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x26 : K true s13_T s13_t 5 s13_D5 s13_G6x26 = true := rfl
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := (LN (LN (LN (LN (LN (LL s13_B s13_W s13_I5 s13_C6x0) (LL s13_B s13_W s13_I5 s13_C6x1)) (LN (LN (LL s13_B s13_W s13_I5 s13_C6x2) (LL s13_B s13_W s13_I5 s13_C6x3)) (LL s13_B s13_W s13_I5 s13_C6x4))) (LN (LL s13_B s13_W s13_I5 s13_C6x5) (LL s13_B s13_W s13_I5 s13_C6x6))) (LN (LN (LN (LL s13_B s13_W s13_I5 s13_C6x7) (LL s13_B s13_W s13_I5 s13_C6x8)) (LN (LL s13_B s13_W s13_I5 s13_C6x9) (LN (LL s13_B s13_W s13_I5 s13_C6x10) (LL s13_B s13_W s13_I5 s13_C6x11)))) (LN (LL s13_B s13_W s13_I5 s13_C6x12) (LL s13_B s13_W s13_I5 s13_C6x13)))) (LN (LN (LN (LN (LL s13_B s13_W s13_I5 s13_C6x14) (LL s13_B s13_W s13_I5 s13_C6x15)) (LL s13_B s13_W s13_I5 s13_C6x16)) (LN (LN (LN (LL s13_B s13_W s13_I5 s13_C6x17) (LL s13_B s13_W s13_I5 s13_C6x18)) (LL s13_B s13_W s13_I5 s13_C6x19)) (LN (LL s13_B s13_W s13_I5 s13_C6x20) (LN (LL s13_B s13_W s13_I5 s13_C6x21) (LL s13_B s13_W s13_I5 s13_C6x22))))) (LN (LL s13_B s13_W s13_I5 s13_C6x23) (LN (LN (LL s13_B s13_W s13_I5 s13_C6x24) (LL s13_B s13_W s13_I5 s13_C6x25)) (LL s13_B s13_W s13_I5 s13_C6x26)))))
noncomputable def s13_G7x0:=[([w29,w4,w3,w1,w2,w0],[65,5,13,71,4,1,8,9,24,14,66,2,42,3,0]),([w163,w4,w3,w1,w2,w0],[67,66,49,19,69,22,2,6,16,51,12,63,76,0]),([w4,w3,w1,w8,w2,w0],[1,3,13,2,63,6,5,4,12,19,67,85,8,11,9,74,72,75,0]),([w44,w4,w3,w1,w2,w0],[67,13,65,16,10,4,2,8,6,14,66,3,1,56,24,75,0]),([w16,w4,w3,w1,w2,w0],[9,1,3,2,4,68,6,14,12,66,13,62,19,8,29,71,73,76,0]),([w36,w4,w3,w1,w2,w0],[62,3,66,1,17,9,22,5,4,6,2,8,14,12,29,71,75,0]),([w108,w4,w3,w1,w2,w0],[69,67,5,14,73,6,8,68,7,75,76,74,62,0]),([w4,w3,w46,w1,w2,w0],[63,10,2,12,3,65,23,8,75,14,5,7,62,71,68,0]),([w51,w4,w3,w1,w2,w0],[65,5,13,71,2,8,75,14,3,62,4,73,68,0]),([w4,w3,w47,w1,w2,w0],[67,4,8,65,6,10,3,14,9,66,7,1,2,50,64,0]),([w130,w4,w3,w1,w2,w0],[66,67,9,1,65,5,20,12,6,7,3,55,72,74,0]),([w30,w4,w3,w1,w2,w0],[67,21,8,4,65,9,2,12,25,14,66,5,51,7,1,75,71,0])]
noncomputable def s13_G7x1:=[([w4,w3,w1,w2,w155,w0],[67,69,4,5,66,8,12,6,16,42,2,15,17,1,65,71,0]),([w4,w3,w1,w266,w2,w0],[66,67,65,5,12,6,20,62,9,7,3,54,75,74,0]),([w19,w4,w3,w1,w2,w0],[4,3,12,1,8,63,9,5,2,64,19,24,13,67,16,6,18,75,74,72,68,0]),([w68,w4,w3,w1,w2,w0],[62,14,3,66,1,9,5,13,4,6,2,71,41,22,0]),([w4,w7,w1,w2,w0],[9,3,12,2,4,1,10,75,5,13,6,8,69,62,17,0]),([w3,w1,w2,w0,w5],[10,1,37,11,2,23,6,15,7,66,62,12,0]),([w4,w3,w1,w2,w0,w5],[1,10,3,66,2,14,13,63,4,5,22,62,67,7,75,0]),([w4,w3,w1,w2,w272,w0],[65,66,9,10,8,63,12,6,75,7,76,0])]
noncomputable def s13_G7x2:=[([w17,w3,w1,w2,w0],[4,5,11,2,1,3,63,9,12,66,8,6,67,7,62,73,0]),([w48,w4,w3,w1,w2,w0],[62,14,74,1,9,4,5,13,8,6,2,67,3,55,0]),([w4,w3,w1,w2,w0,w279],[62,63,65,5,6,20,26,3,75,7,2,68,72]),([w11,w4,w1,w2,w0],[9,2,3,8,13,6,4,1,65,31,19,63,75,0]),([w77,w4,w3,w1,w2,w0],[66,1,69,20,9,6,13,3,31,4,5,67,2,25,56,64,0]),([w4,w3,w65,w1,w2,w0],[62,24,66,1,17,9,13,5,4,6,12,64,2,14,8,30,71,0])]
noncomputable def s13_G7x3:=[([w4,w3,w1,w74,w2,w0],[63,2,12,6,3,65,9,8,75,14,62,7,64,0]),([w4,w3,w1,w2,w0,w6],[9,1,3,66,14,8,2,22,6,62,4,23,19,46,30,12,71,73,76,75,0]),([w27,w4,w3,w1,w2,w0],[63,2,22,4,67,10,3,9,14,1,64,6,5,11,72,0]),([w26,w4,w3,w1,w2,w0],[63,25,13,67,4,10,6,2,8,14,9,5,18,1,75,72,0]),([w215,w4,w3,w1,w2,w0],[62,67,19,25,49,6,9,8,66,13,7,12,63,0]),([w17,w4,w3,w1,w2,w0],[63,5,2,67,4,8,12,3,14,72,13,41,1,0]),([w4,w3,w1,w2,w66,w0],[69,9,12,4,66,1,6,24,31,5,13,8,67,2,50,3,75,0]),([w4,w3,w1,w2,w0,w85],[66,1,9,17,69,13,8,5,3,4,6,67,25,24,54,75,72,0]),([w11,w4,w3,w1,w2,w0],[63,2,8,65,6,12,3,75,9,14,62,1,7,64,0]),([w185,w4,w3,w1,w2,w0],[63,66,3,5,6,20,26,65,75,1,7,68,72,0])]
noncomputable def s13_D7:=(BN (BN (BL s13_G7x0) (BL s13_G7x1)) (BN (BL s13_G7x2) (BL s13_G7x3)))
set_option maxHeartbeats 0 in theorem s13_C7x0 : K true s13_T s13_t 6 s13_D6 s13_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C7x1 : K true s13_T s13_t 6 s13_D6 s13_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C7x2 : K true s13_T s13_t 6 s13_D6 s13_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C7x3 : K true s13_T s13_t 6 s13_D6 s13_G7x3 = true := rfl
theorem s13_I7 : LevelNT true s13_T 7 s13_D7 := (LN (LN (LL s13_B s13_W s13_I6 s13_C7x0) (LL s13_B s13_W s13_I6 s13_C7x1)) (LN (LL s13_B s13_W s13_I6 s13_C7x2) (LL s13_B s13_W s13_I6 s13_C7x3)))
noncomputable def s13_G8x0:=[([w4,w3,w1,w2,w0],[9,1,10,3,12,4,2,14,5,13,6,75,23,46,26,8,0])]
noncomputable def s13_D8:=(BL s13_G8x0)
theorem s13_C8x0 : K true s13_T s13_t 7 s13_D7 s13_G8x0 = true := rfl
theorem s13_I8 : LevelNT true s13_T 8 s13_D8 := (LL s13_B s13_W s13_I7 s13_C8x0)
theorem s13_L : LowN true s13_R s13_T 9 := lowSearchT s13_B s13_I8 48 (rfl)
def stop_T : Nat := 0x232333307f7f7f7c232333307f7f7f7c
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8),(4,0,16),(5,2,34)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,9,[4,0,2,5,1])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s13_B s13_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D8 : BTree StP := BL []
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := levelEmpty
noncomputable def stop_G9x0:=[([w4,w3,w1,w2,w0,w286],[1])]
noncomputable def stop_D9:=(BL stop_G9x0)
theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (2531923698902859644 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 46705748487821093295385035198324244348
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨16, by omega⟩ ⟨52, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨52, by omega⟩ ⟨53, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨53, by omega⟩ ⟨55, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨16, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨52, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨53, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨55, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 10) :
    ∀ k, k < 10 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127041__k12

theorem PEqualNP.Outside.V_meta_127041__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2531923698902859644 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2531923698902859644 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127041__k12.Main.upper, PEqualNP.Outside.V_meta_127041__k12.LB.lower⟩

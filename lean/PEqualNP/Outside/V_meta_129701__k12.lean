import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129701__k12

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

def w0 : Nat := 0x00000000f0f0f0f0
def w1 : Nat := 0x00000000ffff0000
def w2 : Nat := 0x0000aaaa0000aaaa
def w3 : Nat := 0x0000cccc0000cccc
def w4 : Nat := 0x0000f0f00000f0f0
def w5 : Nat := 0x0000f0f0f0f0f0f0
def w6 : Nat := 0x0000fcfc0000fcfc
def w7 : Nat := 0x0000ff000000ff00
def w8 : Nat := 0x00aa00aa00aa00aa
def w9 : Nat := 0x00cc00cc00cc00cc
def w10 : Nat := 0x0a0a0a0a0a0a0a0a
def w11 : Nat := 0x0c0c0c0c0c0c0c0c
def w12 : Nat := 0x0f0f00000f0f0000
def w13 : Nat := 0x0f0f0000ffff0000
def w14 : Nat := 0x0f0f0c0c0f0f0c0c
def w15 : Nat := 0x2222222222222222
def w16 : Nat := 0x2222aaaa2222aaaa
def w17 : Nat := 0x2a2a2a2a2a2a2a2a
def w18 : Nat := 0x3030303030303030
def w19 : Nat := 0x3030f0f03030f0f0
def w20 : Nat := 0x3300330033003300
def w21 : Nat := 0x3300ff003300ff00
def w22 : Nat := 0x3333000033330000
def w23 : Nat := 0x3f003f003f003f00
def w24 : Nat := 0x3f3f00003f3f0000
def w25 : Nat := 0x4444cccc4444cccc
def w26 : Nat := 0x4c4c4c4c4c4c4c4c
def w27 : Nat := 0x5555000055550000
def w28 : Nat := 0x5f005f005f005f00
def w29 : Nat := 0x7070707070707070
def w30 : Nat := 0x7777000077770000
def w31 : Nat := 0x8888000088880000
def w32 : Nat := 0x8888888888888888
def w33 : Nat := 0xa0a00000a0a00000
def w34 : Nat := 0xa0a0a0a0a0a0a0a0
def w35 : Nat := 0xa0a0aaaaa0a0aaaa
def w36 : Nat := 0xa8a8a8a8a8a8a8a8
def w37 : Nat := 0xaa00aa00aa00aa00
def w38 : Nat := 0xaaaa0000aaaa0000
def w39 : Nat := 0xaaaa0a0aaaaa0a0a
def w40 : Nat := 0xaaaa8888aaaa8888
def w41 : Nat := 0xaaaaaaaaaaaaaaaa
def w42 : Nat := 0xc0c0c0c0c0c0c0c0
def w43 : Nat := 0xc0c0ccccc0c0cccc
def w44 : Nat := 0xc4c4c4c4c4c4c4c4
def w45 : Nat := 0xcccc0000cccc0000
def w46 : Nat := 0xcccc00cccccc00cc
def w47 : Nat := 0xcccc0c0ccccc0c0c
def w48 : Nat := 0xcccc4444cccc4444
def w49 : Nat := 0xcccccccccccccccc
def w50 : Nat := 0xccccfcfcccccfcfc
def w51 : Nat := 0xcececececececece
def w52 : Nat := 0xcfcfcccccfcfcccc
def w53 : Nat := 0xcfcfccccffffcccc
def w54 : Nat := 0xeaeaeaeaeaeaeaea
def w55 : Nat := 0xecececececececec
def w56 : Nat := 0xeeeeaaaaeeeeaaaa
def w57 : Nat := 0xeeeecccceeeecccc
def w58 : Nat := 0xf000f000f000f000
def w59 : Nat := 0xf0f00000f0f00000
def w60 : Nat := 0xf0f0c0c0f0f0c0c0
def w61 : Nat := 0xf0f0f0f000000000
def w62 : Nat := 0xf0f0f0f00000f0f0
def w63 : Nat := 0xf0f0f0f0f0f0f0f0
def w64 : Nat := 0xf5f50000f5f50000
def w65 : Nat := 0xfcfc0000fcfc0000
def w66 : Nat := 0xfcfcfcfcccccfcfc
def w67 : Nat := 0xfcfcfcfcfcfcfcfc
def w68 : Nat := 0xff005500ff005500
def w69 : Nat := 0xff00ff00ff00ff00
def w70 : Nat := 0xffc0ffc0ffc0ffc0
def w71 : Nat := 0xffccff00ffccff00
def w72 : Nat := 0xffccffccffccffcc
def w73 : Nat := 0xffff000000000000
def w74 : Nat := 0xffff00000f0f0000
def w75 : Nat := 0xffff0000ffff0000
def w76 : Nat := 0xffff0a0affff0a0a
def w77 : Nat := 0xffffaaaaffffaaaa
def w78 : Nat := 0xffffccccffffcccc
def w79 : Nat := 0xfffff0f0fffff0f0
def w80 : Nat := 0xffffff00ffffff00
def w81 : Nat := 0xffffffff00000000
def s0_T : Nat := 0xacacacacacacacac
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,5,s0_C.map (mkCut true s0_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w41,w49,w63],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0xa8c8a8c8a8c8a8c8
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := [(0x000000000000f0f0,3,[0,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_Y : ∀ q ∈ s1_Z, SliceN true s1_R s1_T q := by
  unfold s1_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 4) s1_B s0_B s0_L rfl,by simp⟩
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s1_t : Tabs := (1,8,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (3,2)) (RL (11,9))) (RN (RL (6,4)) (RL (13,9)))) (RN (RN (RL (6,2)) (RL (13,5))) (RN (RL (6,14)) (RL (13,12))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s1_D3 : BTree StP := BL []
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := levelEmpty
noncomputable def s1_G4x0 : List StP := [([w41,w49,w63,w69],[3,5,8,1,2,7,4,6,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_G4x0_ok : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
noncomputable def s1_D4 : BTree StP := (BL s1_G4x0)
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_G4x0_ok)
theorem s1_L : LowN true s1_R s1_T 5 := lowSearchT s1_B s1_I4 0 rfl
def s2_T : Nat := 0x02ca02ca02ca02ca
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := [(0x000000000000aaaa,3,[3,2,1]),(0x00000000000000ff,3,[1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_Y : ∀ q ∈ s2_Z, SliceN true s2_R s2_T q := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s0_B s0_L rfl,mkSlice (w := 0) s2_B s0_B s0_L rfl,by simp⟩
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s2_t : Tabs := (2,11,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RN (RL (6,4)) (RL (1,5))) (RL (6,2))) (RN (RN (RL (3,2)) (RL (9,13))) (RL (9,11)))) (RN (RN (RN (RL (1,0)) (RL (9,8))) (RL (6,14))) (RN (RL (3,11)) (RL (1,4))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s2_D2 : BTree StP := BL []
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := levelEmpty
noncomputable def s2_G3x0 : List StP := [([w10,w49,w63,w69],[6,7,1,4,8]),([w9,w41,w49,w63],[2,9,5,3,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_G3x0_ok : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
noncomputable def s2_D3 : BTree StP := (BL s2_G3x0)
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_G3x0_ok)
noncomputable def s2_G4x0 : List StP := [([w41,w49,w63,w69],[2,1,7,5,11,6,4,3,10,12,13,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_G4x0_ok : K true s2_T s2_t 3 s2_D3 s2_G4x0 = true := rfl
noncomputable def s2_D4 : BTree StP := (BL s2_G4x0)
theorem s2_I4 : LevelNT true s2_T 4 s2_D4 := (LL s2_B s2_W s2_I3 s2_G4x0_ok)
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchT s2_B s2_I4 0 rfl
def s3_T : Nat := 0x2e2e2e2e2e2e2e2e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_Y : ∀ q ∈ s3_Z, SliceN true s3_R s3_T q := by
  intro q h; cases h
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,6,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0 : List StP := [([w41,w49,w63],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_G2x0_ok : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
noncomputable def s3_D2 : BTree StP := (BL s3_G2x0)
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_G2x0_ok)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 0 rfl
def s4_T : Nat := 0x03aa03aa03aa03aa
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0x0000000000000f0f,3,[0,3,1]) := mkSlice (w := 0) s4_B s3_B s3_L rfl
theorem s4_L : LowN true s4_R s4_T 4 := lowProjected (k := 3) s4_B s4_slice (by decide)
def s5_T : Nat := 0x02ee02ee02ee02ee
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s5_B s3_B s3_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0xacfcacfcacfcacfc
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_slice : SliceN true s6_R s6_T (0x0000000000005555,3,[1,2,3]) := mkSlice (w := 0) s6_B s3_B s3_L rfl
theorem s6_L : LowN true s6_R s6_T 4 := lowProjected (k := 3) s6_B s6_slice (by decide)
def s7_T : Nat := 0x002acfaa002acfaa
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,0,8),(4,7,23)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x00000000aaaaaaaa,5,[4,3,2,1]),(0x00000000f0f0f0f0,5,[0,1,3,4]),(0x0000000033333333,4,[0,2,4,3]),(0x00000000cccccccc,4,[0,3,2,4]),(0x000000000000ffff,4,[1,0,3,2]),(0x0000000003030303,3,[0,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s1_B s1_L rfl,mkSlice (w := 4) s7_B s2_B s2_L rfl,mkSlice (w := 0) s7_B s4_B s4_L rfl,mkSlice (w := 2) s7_B s5_B s5_L rfl,mkSlice (w := 0) s7_B s6_B s6_L rfl,mkSlice (w := 0) s7_B s3_B s3_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (3,[]))) (RN (RL (1,[])) (RL (5,[])))) (RN (RN (RL (1,[(2,0,2)])) (RL (4,[]))) (RL (2,[]))))
def s7_t : Tabs := (7,35,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (14,26))) (RL (21,23))) (RN (RL (17,16)) (RL (3,23)))) (RN (RN (RL (8,24)) (RL (10,12))) (RN (RL (10,0)) (RL (10,16))))) (RN (RN (RN (RN (RL (8,12)) (RL (17,29))) (RL (5,13))) (RN (RL (5,12)) (RL (5,23)))) (RN (RN (RL (1,2)) (RL (1,25))) (RN (RL (17,25)) (RL (14,6)))))) (RN (RN (RN (RN (RN (RL (7,23)) (RL (17,27))) (RL (3,0))) (RN (RL (17,23)) (RL (5,4)))) (RN (RN (RL (14,12)) (RL (17,0))) (RN (RL (14,2)) (RL (10,24))))) (RN (RN (RN (RL (8,0)) (RL (8,2))) (RN (RL (8,16)) (RL (8,18)))) (RN (RN (RL (1,4)) (RL (3,2))) (RN (RL (19,23)) (RL (14,18))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0 : List StP := [([w8,w49,w63,w75,w80],[1,3,9,12,4,7,18,8,21,10,29,28,20,13,32,14,2]),([w7,w8,w49,w63,w75],[3,6,1,2,4,11,13,14,12,7,8,22,10,27,25]),([0xaaaa00aaaaaa00aa,w49,w63,w69,w75],[1,4,5,2,3,7,18,8,11,21,10,20,13,14])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G4x0_ok : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
noncomputable def s7_D4 : BTree StP := (BL s7_G4x0)
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_G4x0_ok)
noncomputable def s7_G5x0 : List StP := [([w8,w49,w63,w69,w75],[6,3,16,5,2,17,1,4,31,24,26,9,11,36,37,0]),([w41,w49,w63,w69,w75,w80],[1,3,6,5,15,9,7,8,10,34,30,35,33,12,19,2,42,40,38,0]),([w7,w41,w49,w63,w69,w75],[1,17,16,3,6,2,15,19,5,22,23,36,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G5x0_ok : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
noncomputable def s7_D5 : BTree StP := (BL s7_G5x0)
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_G5x0_ok)
noncomputable def s7_G6x0 : List StP := [([w41,w49,w63,w69,w75],[1,4,5,2,6,17,3,16,15,9,38,36,40,39,41,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G6x0_ok : K true s7_T s7_t 5 s7_D5 s7_G6x0 = true := rfl
noncomputable def s7_D6 : BTree StP := (BL s7_G6x0)
theorem s7_I6 : LevelNT true s7_T 6 s7_D6 := (LL s7_B s7_W s7_I5 s7_G6x0_ok)
theorem s7_L : LowN true s7_R s7_T 7 := lowSearchT s7_B s7_I6 0 rfl
def s8_T : Nat := 0x88a088a088a088a0
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s8_B s0_B s0_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0x0aca0aca0aca0aca
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0x00000000000000ff,3,[1,0,2]) := mkSlice (w := 0) s9_B s0_B s0_L rfl
theorem s9_L : LowN true s9_R s9_T 4 := lowProjected (k := 3) s9_B s9_slice (by decide)
def s10_T : Nat := 0x88b888b888b888b8
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_slice : SliceN true s10_R s10_T (0x00000000000000ff,3,[0,2,1]) := mkSlice (w := 0) s10_B s0_B s0_L rfl
theorem s10_L : LowN true s10_R s10_T 4 := lowProjected (k := 3) s10_B s10_slice (by decide)
def s11_T : Nat := 0x88aad8f088aad8f0
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,1,17)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x0000000033333333,5,[2,0,4,3]),(0x0000000000330033,3,[0,2,4]),(0x000000000000aaaa,3,[1,2,3]),(0x000000000f0f0f0f,4,[0,1,4,3]),(0x00000000f0f0f0f0,4,[4,3,0,1]),(0x00000000ff00ff00,4,[1,0,2,4]),(0x000000000000ff00,3,[1,2,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_Y : ∀ q ∈ s11_Z, SliceN true s11_R s11_T q := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s11_B s2_B s2_L rfl,mkSlice (w := 0) s11_B s0_B s0_L rfl,mkSlice (w := 1) s11_B s0_B s0_L rfl,mkSlice (w := 0) s11_B s8_B s8_L rfl,phaseSlice (w := 4) (flip := true) s9_B s9_L rfl,mkSlice (w := 8) s11_B s10_B s10_L rfl,mkSlice (w := 8) s11_B s0_B s0_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RN (RL (2,[])) (RL (0,[(2,1,3)])))) (RN (RN (RL (1,[])) (RL (5,[]))) (RN (RL (3,[])) (RL (6,[])))))
def s11_t : Tabs := (8,30,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RL (17,1)) (RL (6,2))) (RN (RL (27,25)) (RL (12,20)))) (RN (RN (RL (17,25)) (RL (4,8))) (RN (RL (12,13)) (RL (21,20))))) (RN (RN (RN (RL (4,0)) (RL (11,8))) (RN (RL (5,1)) (RL (19,3)))) (RN (RN (RL (11,9)) (RL (6,22))) (RL (11,10))))) (RN (RN (RN (RN (RL (5,13)) (RL (11,1))) (RN (RL (4,20)) (RL (12,24)))) (RN (RN (RL (11,3)) (RL (6,18))) (RN (RL (4,13)) (RL (23,20))))) (RN (RN (RN (RL (15,13)) (RL (12,28))) (RN (RL (12,8)) (RL (19,18)))) (RN (RN (RL (17,16)) (RL (11,2))) (RL (4,16)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0 : List StP := [([0x88aa88aa88aa88aa,w41,w63,w69,w75],[3,18,10,1,11,19,2,7,14,21,25,32])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G4x0_ok : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
noncomputable def s11_D4 : BTree StP := (BL s11_G4x0)
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_G4x0_ok)
noncomputable def s11_G5x0 : List StP := [([w15,w41,w63,w69,w75],[3,9,5,10,1,11,6,2,19,30,4,12,20,33,32]),([w37,w41,w49,w63,w75],[5,28,23,7,1,2,29,4,14,6,32,33]),([w8,w41,w49,w63,w75],[3,5,9,10,1,2,11,24,4,8,18,14,33,37,36]),([w20,w41,w63,w69,w75],[13,12,20,8,1,7,11,4,2,32,38,0]),([w41,w49,w69,w75,w79],[3,9,5,13,6,8,7,15,16,17,12,22,26,1,33,38,34]),([w4,w41,w49,w69,w75],[3,9,5,15,8,4,6,2,17,12,1,13,16,27,33,38,34])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G5x0_ok : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
noncomputable def s11_D5 : BTree StP := (BL s11_G5x0)
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_G5x0_ok)
noncomputable def s11_G6x0 : List StP := [([w41,w49,w63,w69,w75],[13,7,3,2,10,8,5,1,4,9,15,6,31,33,36,32,34,35,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G6x0_ok : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := rfl
noncomputable def s11_D6 : BTree StP := (BL s11_G6x0)
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LL s11_B s11_W s11_I5 s11_G6x0_ok)
theorem s11_L : LowN true s11_R s11_T 7 := lowSearchT s11_B s11_I6 0 rfl
def s12_T : Nat := 0x88f0fff088f0fff0
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,0,4),(3,0,8),(4,8,24)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0x00000000aaaaaaaa,4,[1,2,3,4]) := mkSlice (w := 1) s12_B s6_B s6_L rfl
theorem s12_L : LowN true s12_R s12_T 5 := lowProjected (k := 4) s12_B s12_slice (by decide)
def s13_T : Nat := 0xacccacccacccaccc
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_slice : SliceN true s13_R s13_T (0x000000000000f0f0,3,[0,1,3]) := mkSlice (w := 4) s13_B s0_B s0_L rfl
theorem s13_L : LowN true s13_R s13_T 4 := lowProjected (k := 3) s13_B s13_slice (by decide)
def s14_T : Nat := 0xaaacaaacaaacaaac
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_slice : SliceN true s14_R s14_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s14_B s0_B s0_L rfl
theorem s14_L : LowN true s14_R s14_T 4 := lowProjected (k := 3) s14_B s14_slice (by decide)
def s15_T : Nat := 0xaaacfcfcaaacfcfc
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,0,4),(3,17,25),(4,4,20)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x00000000ffff0000,4,[0,1,2,3]),(0x000000000f0f0f0f,4,[0,1,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_Y : ∀ q ∈ s15_Z, SliceN true s15_R s15_T q := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 16) s15_B s14_B s14_L rfl,mkSlice (w := 0) s15_B s13_B s13_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s15_t : Tabs := (2,16,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RL (2,0)) (RL (18,16))) (RN (RL (5,1)) (RL (23,22)))) (RN (RN (RL (4,0)) (RL (18,26))) (RN (RL (10,8)) (RL (25,17))))) (RN (RN (RN (RL (3,1)) (RL (18,22))) (RN (RL (6,22)) (RL (25,9)))) (RN (RN (RL (4,20)) (RL (21,20))) (RN (RL (12,8)) (RL (25,24)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s15_D4 : BTree StP := BL []
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := levelEmpty
noncomputable def s15_G5x0 : List StP := [([w41,w49,w63,w69,w75],[1,12,3,11,4,14,16,15,10,2,6,8,13,5,7,9,17,18])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G5x0_ok : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
noncomputable def s15_D5 : BTree StP := (BL s15_G5x0)
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_G5x0_ok)
theorem s15_L : LowN true s15_R s15_T 6 := lowSearchT s15_B s15_I5 0 rfl
def s16_T : Nat := 0x8888b8f08888b8f0
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,3,19)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x00000000cccccccc,4,[0,2,3,4]),(0x000000000000ffff,4,[0,2,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_Y : ∀ q ∈ s16_Z, SliceN true s16_R s16_T q := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s16_B s14_B s14_L rfl,mkSlice (w := 0) s16_B s13_B s13_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s16_t : Tabs := (2,14,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RL (4,0)) (RL (12,14))) (RN (RL (6,14)) (RL (19,17)))) (RN (RN (RL (5,1)) (RL (15,14))) (RL (11,10)))) (RN (RN (RN (RL (4,20)) (RL (12,28))) (RN (RL (11,3)) (RL (19,18)))) (RN (RN (RL (6,2)) (RL (19,3))) (RL (12,8))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s16_D4 : BTree StP := BL []
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := levelEmpty
noncomputable def s16_G5x0 : List StP := [([w41,w49,w63,w69,w75],[9,13,7,1,5,2,12,6,14,3,10,11,4,8,15,16])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x0_ok : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
noncomputable def s16_D5 : BTree StP := (BL s16_G5x0)
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_G5x0_ok)
theorem s16_L : LowN true s16_R s16_T 6 := lowSearchT s16_B s16_I5 0 rfl
def s17_T : Nat := 0x0aee0aee0aee0aee
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_Y : ∀ q ∈ s17_Z, SliceN true s17_R s17_T q := by
  intro q h; cases h
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s17_t : Tabs := (0,9,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RL (1,0)) (RL (9,10))) (RL (2,10))) (RN (RL (2,0)) (RL (5,13)))) (RN (RN (RL (1,4)) (RL (5,0))) (RN (RL (2,4)) (RL (6,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s17_D2 : BTree StP := BL []
theorem s17_I2 : LevelNT true s17_T 2 s17_D2 := levelEmpty
noncomputable def s17_G3x0 : List StP := [([w41,w49,w63,w69],[1,3,5,7,9,2,6,4,8])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G3x0_ok : K true s17_T s17_t 2 s17_D2 s17_G3x0 = true := rfl
noncomputable def s17_D3 : BTree StP := (BL s17_G3x0)
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := (LL s17_B s17_W s17_I2 s17_G3x0_ok)
theorem s17_L : LowN true s17_R s17_T 4 := lowSearchT s17_B s17_I3 0 rfl
def s18_T : Nat := 0x0aea0aea0aea0aea
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s18_B s3_B s3_L rfl
theorem s18_L : LowN true s18_R s18_T 4 := lowProjected (k := 3) s18_B s18_slice (by decide)
def s19_T : Nat := 0x00a8c8a800a8c8a8
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13),(4,11,27)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x00000000f0f0f0f0,4,[0,1,3,4]),(0x00000000aaaaaaaa,4,[1,2,4,3]),(0x00000000cccccccc,4,[0,2,3,4]),(0x000000000000ffff,5,[1,0,2,3]),(0x00000000c0c0c0c0,3,[0,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_Y : ∀ q ∈ s19_Z, SliceN true s19_R s19_T q := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 4) s19_B s9_B s9_L rfl,mkSlice (w := 1) s19_B s17_B s17_L rfl,mkSlice (w := 2) s19_B s18_B s18_L rfl,mkSlice (w := 0) s19_B s1_B s1_L rfl,mkSlice (w := 6) s19_B s3_B s3_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (3,[]))) (RN (RL (1,[])) (RL (3,[(0,2,3)])))) (RN (RN (RL (0,[(2,1,3)])) (RL (4,[]))) (RN (RL (2,[])) (RL (3,[(2,2,3)])))))
def s19_t : Tabs := (8,38,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RN (RN (RL (5,1)) (RL (14,26))) (RL (3,9))) (RN (RL (14,6)) (RL (3,6)))) (RN (RN (RN (RL (5,13)) (RL (19,17))) (RL (5,29))) (RN (RL (11,9)) (RL (5,20))))) (RN (RN (RN (RN (RL (3,1)) (RL (15,31))) (RL (14,2))) (RN (RL (11,10)) (RL (5,6)))) (RN (RN (RL (14,10)) (RL (3,0))) (RN (RL (14,12)) (RL (11,31)))))) (RN (RN (RN (RN (RN (RL (11,27)) (RL (15,13))) (RL (11,1))) (RN (RL (19,1)) (RL (3,17)))) (RN (RN (RN (RL (3,2)) (RL (21,17))) (RL (3,10))) (RN (RL (11,13)) (RL (5,25))))) (RN (RN (RN (RN (RL (5,4)) (RL (19,9))) (RL (19,27))) (RN (RL (3,27)) (RL (5,9)))) (RN (RN (RL (14,30)) (RL (5,17))) (RN (RL (11,2)) (RL (14,8))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s19_D3 : BTree StP := BL []
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := levelEmpty
noncomputable def s19_G4x0 : List StP := [([w29,w41,w49,w69,w75],[6,3,1,2,5,4,8,14,19,16,17,10,12]),([0x50f050f050f050f0,w41,w49,w69,w75],[6,3,7,2,1,9,8,4,22,18,10,12]),([w41,w49,w63,w69,0xffff00aaffff00aa],[29,11,3,1,21,13,2,14,12,31,5]),([w41,w49,0xf030f030f030f030,w69,w75],[4,3,8,1,5,6,2,16,14,17,10,19,12]),([w41,w49,w63,w69,0xffff00ccffff00cc],[4,26,1,5,6,12,13,11,14,24,2]),([0x0aaa0aaa0aaa0aaa,w49,w63,w69,w75],[4,3,8,7,1,9,2,23,22,18,10,12]),([w41,0xcc0ccc0ccc0ccc0c,w63,w69,w75],[4,3,8,1,5,6,2,16,14,17,10,19,12]),([w41,w49,w63,w69,0xffff00f0ffff00f0],[4,3,24,21,6,2,16,14,17,10,19,1,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G4x0_ok : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
noncomputable def s19_G4x1 : List StP := [([w7,w37,w41,w49,w63],[2,3,9,1,13,6,4,12,11,30,14]),([w7,w8,w41,w49,w63],[3,15,1,7,9,2,5,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G4x1_ok : K true s19_T s19_t 3 s19_D3 s19_G4x1 = true := rfl
noncomputable def s19_G4x2 : List StP := [([w3,w32,w41,w63,w69],[15,1,5,2,7,9,10,6,36,40]),([0x0000cc000000cc00,w41,w49,w63,w69],[6,1,7,11,3,13,9,4,17,5]),([w3,w9,w41,w63,w69],[13,4,1,6,5,10,7,18,9,11,43,40]),([w41,w49,w63,0xff003300ff003300,w69],[4,3,7,1,8,9,2,23,22,18,12,43]),([w41,w46,w49,w63,w69],[4,1,5,6,12,11,3,33,2,14,13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G4x2_ok : K true s19_T s19_t 3 s19_D3 s19_G4x2 = true := rfl
noncomputable def s19_D4 : BTree StP := (BN (BN (BN (BN (BL s19_G4x0) (BL s19_G4x1)) (BL [])) (BL [])) (BL s19_G4x2))
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LN (LN (LN (LN (LL s19_B s19_W s19_I3 s19_G4x0_ok) (LL s19_B s19_W s19_I3 s19_G4x1_ok)) levelEmpty) levelEmpty) (LL s19_B s19_W s19_I3 s19_G4x2_ok))
noncomputable def s19_G5x0 : List StP := [([w32,w41,w49,w63,w69,w75],[1,5,8,20,2,7,15,4,6,3,27,9,39,0]),([w34,w41,w49,w63,w69,w75],[3,9,2,34,20,35,6,5,4,1,15,25,7,8,10]),([w37,w41,w49,w63,w69,w75],[3,1,8,2,13,4,9,6,11,5,22,14,10,19,39,0]),([w8,w41,w49,w63,w69,w75],[13,7,2,1,3,11,9,8,6,5,15,16,10,43,0]),([w41,0xcc00cc00cc00cc00,w49,w63,w69,w75],[6,8,1,7,11,3,5,2,4,13,9,17,10,21,43,0]),([w9,w41,w49,w63,w69,w75],[4,1,2,6,5,13,8,7,3,9,11,18,21,39,43,0]),([w41,w49,w58,w63,w69,w75],[4,3,8,15,2,20,6,16,10,7,5,28,1,41,45,0]),([0x00f000f000f000f0,w41,w49,w63,w69,w75],[6,3,2,4,20,8,7,1,5,16,32,18,10,19,46,42,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x0_ok : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := rfl
noncomputable def s19_G5x1 : List StP := [([w7,w41,w49,w63,w69],[6,3,15,1,7,11,8,12,2,4,21,5,43,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x1_ok : K true s19_T s19_t 4 s19_D4 s19_G5x1 = true := rfl
noncomputable def s19_G5x2 : List StP := [([w3,w41,w49,w63,w69],[4,11,1,7,5,9,8,10,2,20,3,42,43,40,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x2_ok : K true s19_T s19_t 4 s19_D4 s19_G5x2 = true := rfl
noncomputable def s19_D5 : BTree StP := (BN (BN (BN (BN (BL s19_G5x0) (BL s19_G5x1)) (BL [])) (BL [])) (BL s19_G5x2))
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LN (LN (LN (LN (LL s19_B s19_W s19_I4 s19_G5x0_ok) (LL s19_B s19_W s19_I4 s19_G5x1_ok)) levelEmpty) levelEmpty) (LL s19_B s19_W s19_I4 s19_G5x2_ok))
noncomputable def s19_G6x0 : List StP := [([w41,w49,w63,w69,w75],[4,15,37,7,38,9,8,20,11,2,5,43,44,41,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G6x0_ok : K true s19_T s19_t 5 s19_D5 s19_G6x0 = true := rfl
noncomputable def s19_D6 : BTree StP := (BL s19_G6x0)
theorem s19_I6 : LevelNT true s19_T 6 s19_D6 := (LL s19_B s19_W s19_I5 s19_G6x0_ok)
theorem s19_L : LowN true s19_R s19_T 7 := lowSearchT s19_B s19_I6 0 rfl
def s20_T : Nat := 0xa88ca88ca88ca88c
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,2,10)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_Y : ∀ q ∈ s20_Z, SliceN true s20_R s20_T q := by
  intro q h; cases h
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s20_t : Tabs := (0,10,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RL (2,0)) (RL (13,9))) (RL (7,6))) (RN (RL (2,10)) (RL (11,10)))) (RN (RN (RN (RL (2,6)) (RL (13,12))) (RL (11,9))) (RN (RL (7,5)) (RL (13,5))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s20_D3 : BTree StP := BL []
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := levelEmpty
noncomputable def s20_G4x0 : List StP := [([w41,w49,w63,w69],[1,10,2,9,3,8,5,4,7,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G4x0_ok : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
noncomputable def s20_D4 : BTree StP := (BL s20_G4x0)
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LL s20_B s20_W s20_I3 s20_G4x0_ok)
theorem s20_L : LowN true s20_R s20_T 5 := lowSearchT s20_B s20_I4 0 rfl
def s21_T : Nat := 0x8880a0f08880a0f0
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,21,23),(2,0,4),(3,4,12),(4,4,20)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x00000000cccccccc,5,[0,2,3,4]),(0x00000000aa00aa00,3,[1,2,4]),(0x00000000ff00ff00,4,[0,1,2,4]),(0x00000000f0f0f0f0,4,[4,3,1,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_Y : ∀ q ∈ s21_Z, SliceN true s21_R s21_T q := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s21_B s20_B s20_L rfl,mkSlice (w := 9) s21_B s0_B s0_L rfl,mkSlice (w := 8) s21_B s8_B s8_L rfl,phaseSlice (w := 4) (flip := true) s17_B s17_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s21_t : Tabs := (4,44,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RN (RN (RN (RL (4,12)) (RL (27,17))) (RL (27,11))) (RN (RN (RL (5,0)) (RL (23,29))) (RL (27,8)))) (RN (RN (RN (RL (23,21)) (RL (4,28))) (RL (5,21))) (RN (RL (13,21)) (RL (5,1))))) (RN (RN (RN (RN (RL (4,20)) (RL (4,8))) (RL (4,21))) (RN (RN (RL (23,19)) (RL (27,24))) (RL (4,2)))) (RN (RN (RN (RL (23,22)) (RL (23,17))) (RL (6,20))) (RN (RL (6,0)) (RL (7,0)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (4,1))) (RL (27,26))) (RN (RN (RL (23,3)) (RL (27,3))) (RL (27,9)))) (RN (RN (RN (RL (27,19)) (RL (5,19))) (RL (6,12))) (RN (RL (27,25)) (RL (13,9))))) (RN (RN (RN (RN (RL (13,12)) (RL (4,16))) (RL (5,20))) (RN (RN (RL (13,1)) (RL (31,29))) (RL (4,14)))) (RN (RN (RN (RL (4,22)) (RL (23,28))) (RL (13,29))) (RN (RL (23,20)) (RL (15,12))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s21_D2 : BTree StP := BL []
theorem s21_I2 : LevelNT true s21_T 2 s21_D2 := levelEmpty
noncomputable def s21_G3x0 : List StP := [([w28,w32,w63,w75],[1,6,16,2,3,31,25,10]),([w32,w63,w68,w75],[2,1,6,16,3,31,25,10])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_G3x0_ok : K true s21_T s21_t 2 s21_D2 s21_G3x0 = true := rfl
noncomputable def s21_D3 : BTree StP := (BL s21_G3x0)
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := (LL s21_B s21_W s21_I2 s21_G3x0_ok)
noncomputable def s21_G4x0 : List StP := [([w32,w34,w63,w69,w75],[5,3,43,1,17,4,6,9,20,0]),([w2,w32,w63,w69,w75],[2,1,16,6,4,11,9,20,3,25,45,0]),([w28,w41,w49,w63,w75],[1,6,7,2,3,16,9,19,27,15,23,8,10,0]),([w41,w49,w63,w68,w75],[5,2,1,6,7,3,9,19,15,8,10,0]),([w41,w45,w59,w63,w69],[4,5,1,26,7,2,3,9,11,13,12]),([w4,w41,w45,w63,w69],[1,6,4,18,5,26,8,2]),([w41,w47,w63,w69,w75],[4,5,2,1,7,3,9,39,41,8,12,10,13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_G4x0_ok : K true s21_T s21_t 3 s21_D3 s21_G4x0 = true := rfl
noncomputable def s21_G4x1 : List StP := [([w31,w41,w63,w69,w75],[2,1,6,11,3,16,26,20,19]),([w30,w41,w63,w69,w75],[4,2,1,6,14,5,26,3,9,25,38,45]),([w41,w48,w63,w69,w75],[4,2,1,7,11,3,22,28,23,8,12,13]),([w16,w41,w63,w69,w75],[2,1,3,29,21,4,33,5,40,16,12,11,13]),([0x0f00ff000f00ff00,w41,w49,w63,w75],[1,7,2,3,4,22,28,12,13,9,27,15,23,8,10]),([0x00f0f0f000f0f0f0,w41,w49,w69,w75],[2,4,1,7,3,9,27,15,12,10,22,28,23,8,13]),([w41,w46,w63,w69,w75],[4,5,2,1,7,3,9,15,22,8,12,10,13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_G4x1_ok : K true s21_T s21_t 3 s21_D3 s21_G4x1 = true := rfl
noncomputable def s21_D4 : BTree StP := (BN (BL s21_G4x0) (BL s21_G4x1))
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := (LN (LL s21_B s21_W s21_I3 s21_G4x0_ok) (LL s21_B s21_W s21_I3 s21_G4x1_ok))
noncomputable def s21_G5x0 : List StP := [([w32,w41,w63,w69,w75],[2,3,5,17,1,6,11,14,4,32,46,45,0]),([w34,w41,w49,w63,w69,w75],[14,1,3,6,17,5,21,18,4,29,34,2,47,0]),([w38,w41,w49,w63,w69,w75],[5,2,1,6,11,4,3,7,21,32,20,8,45,0]),([w2,w41,w49,w63,w69,w75],[5,2,1,6,11,29,7,3,4,21,19,8,45,47,0]),([w41,w49,w58,w63,w69,w75],[4,5,3,7,2,44,24,9,15,8,30,1,35,6,10]),([w41,w49,w63,0xff000000ff000000,w69,w75],[4,2,5,18,14,1,3,7,8,12,10,6,24,13,48,0]),([w7,w41,w49,w63,w69,w75],[7,5,2,4,30,3,6,1,24,15,33,8,10,37,45,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_G5x0_ok : K true s21_T s21_t 4 s21_D4 s21_G5x0 = true := rfl
noncomputable def s21_G5x1 : List StP := [([w41,w45,w63,w69,w75],[4,2,1,6,18,11,5,3,14,24,7,30,8,45,0]),([w41,w49,w59,w63,w69,w75],[4,14,1,7,5,2,17,9,11,3,12,36,42,47,0]),([w4,w41,w49,w63,w69,w75],[7,5,6,1,4,11,17,2,3,18,14,10,45,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_G5x1_ok : K true s21_T s21_t 4 s21_D4 s21_G5x1 = true := rfl
noncomputable def s21_D5 : BTree StP := (BN (BL s21_G5x0) (BL s21_G5x1))
theorem s21_I5 : LevelNT true s21_T 5 s21_D5 := (LN (LL s21_B s21_W s21_I4 s21_G5x0_ok) (LL s21_B s21_W s21_I4 s21_G5x1_ok))
noncomputable def s21_G6x0 : List StP := [([w41,w49,w63,w69,w75],[4,2,1,3,6,17,18,5,7,11,14,45,46,48,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_G6x0_ok : K true s21_T s21_t 5 s21_D5 s21_G6x0 = true := rfl
noncomputable def s21_D6 : BTree StP := (BL s21_G6x0)
theorem s21_I6 : LevelNT true s21_T 6 s21_D6 := (LL s21_B s21_W s21_I5 s21_G6x0_ok)
theorem s21_L : LowN true s21_R s21_T 7 := lowSearchT s21_B s21_I6 0 rfl
def s22_T : Nat := 0xaaecaaecaaecaaec
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_slice : SliceN true s22_R s22_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s22_B s0_B s0_L rfl
theorem s22_L : LowN true s22_R s22_T 4 := lowProjected (k := 3) s22_B s22_slice (by decide)
def s23_T : Nat := 0xaaafecccaaafeccc
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,0,16)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x0000000033333333,5,[0,4,2,3]),(0x000000000f0f0f0f,4,[0,1,4,3]),(0x00000000f0f0f0f0,4,[0,1,3,4]),(0x0000000000ff00ff,4,[0,1,4,2]),(0x00000000ff00ff00,4,[0,1,2,4]),(0x0000000055555555,4,[1,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_Y : ∀ q ∈ s23_Z, SliceN true s23_R s23_T q := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s23_B s20_B s20_L rfl,mkSlice (w := 0) s23_B s6_B s6_L rfl,mkSlice (w := 4) s23_B s22_B s22_L rfl,mkSlice (w := 0) s23_B s6_B s6_L rfl,mkSlice (w := 8) s23_B s22_B s22_L rfl,mkSlice (w := 0) s23_B s4_B s4_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RN (RL (1,[])) (RL (5,[]))) (RL (3,[]))))
def s23_t : Tabs := (6,27,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RN (RN (RL (2,0)) (RL (6,4))) (RN (RL (2,1)) (RL (17,0)))) (RN (RN (RL (13,12)) (RL (7,22))) (RL (16,0)))) (RN (RN (RN (RL (16,20)) (RL (3,0))) (RN (RL (6,22)) (RL (25,24)))) (RN (RN (RL (2,8)) (RL (11,24))) (RL (21,20))))) (RN (RN (RN (RN (RL (13,5)) (RL (10,24))) (RN (RL (6,20)) (RL (23,22)))) (RN (RN (RL (16,24)) (RL (10,8))) (RL (17,1)))) (RN (RN (RN (RL (13,9)) (RL (6,0))) (RL (7,20))) (RN (RN (RL (3,1)) (RL (13,1))) (RL (2,4)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s23_D3 : BTree StP := BL []
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := levelEmpty
noncomputable def s23_G4x0 : List StP := [([w41,w63,w69,w77,w78],[1,3,2,8,12,23,18,10,5,24,20,7]),([w41,0xddddccccddddcccc,w63,w69,w75],[1,3,4,6,2,10,5,9,12,13]),([w27,w41,w63,w69,w78],[3,4,6,2,1,12,13,9,19])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G4x0_ok : K true s23_T s23_t 3 s23_D3 s23_G4x0 = true := rfl
noncomputable def s23_D4 : BTree StP := (BL s23_G4x0)
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := (LL s23_B s23_W s23_I3 s23_G4x0_ok)
noncomputable def s23_G5x0 : List StP := [([w41,w49,w63,w69,w75,w77],[1,3,6,4,8,2,14,21,15,5,16,7,11,29,30,31,32,0]),([w27,w41,w49,w63,w69,w75],[1,4,3,2,6,5,14,15,11,9,25,16,7,28,0]),([w41,w63,w69,w75,w78],[3,4,27,6,2,5,10,1,18,15,8,17,22,13,28,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G5x0_ok : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := rfl
noncomputable def s23_D5 : BTree StP := (BL s23_G5x0)
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_G5x0_ok)
noncomputable def s23_G6x0 : List StP := [([w41,w49,w63,w69,w75],[1,5,3,6,11,4,2,26,14,17,8,7,28,32,29,30,31,33,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G6x0_ok : K true s23_T s23_t 5 s23_D5 s23_G6x0 = true := rfl
noncomputable def s23_D6 : BTree StP := (BL s23_G6x0)
theorem s23_I6 : LevelNT true s23_T 6 s23_D6 := (LL s23_B s23_W s23_I5 s23_G6x0_ok)
theorem s23_L : LowN true s23_R s23_T 7 := lowSearchT s23_B s23_I6 0 rfl
def s24_T : Nat := 0xacccccccaccccccc
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,28,29),(1,0,2),(2,25,29),(3,21,29),(4,13,29)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x00000000f0f0f0f0,4,[0,1,3,4]) := mkSlice (w := 4) s24_B s13_B s13_L rfl
theorem s24_L : LowN true s24_R s24_T 5 := lowProjected (k := 4) s24_B s24_slice (by decide)
def s25_T : Nat := 0x88f088f088f088f0
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s25_B s0_B s0_L rfl
theorem s25_L : LowN true s25_R s25_T 4 := lowProjected (k := 3) s25_B s25_slice (by decide)
def s26_T : Nat := 0xaafcaafcaafcaafc
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s26_B s0_B s0_L rfl
theorem s26_L : LowN true s26_R s26_T 4 := lowProjected (k := 3) s26_B s26_slice (by decide)
def stop_T : Nat := 0xf3e0f7c41300f7c4
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8),(4,2,18),(5,21,53)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x00000000ffffffff,7,[3,2,0,1,4]),(0xaaaaaaaaaaaaaaaa,7,[2,5,3,4,1]),(0x5555555555555555,5,[2,5,3,1,4]),(0x2222222222222222,4,[5,3,2,4]),(0xf0f0f0f0f0f0f0f0,6,[5,3,1,0,4]),(0xffff0000ffff0000,6,[5,2,3,0,1]),(0x3030303030303030,4,[5,3,0,4]),(0x3333000033330000,4,[5,3,0,2]),(0xff00ff00ff00ff00,7,[1,4,0,2,5]),(0x00ff00ff00ff00ff,7,[2,5,1,0,4]),(0x000000000f0f0f0f,4,[3,0,4,1]),(0xffffffff00000000,7,[2,3,0,4,1]),(0x3333333333333333,5,[5,3,0,2,4]),(0x000000000000ffff,4,[2,3,1,0]),(0x0f0f0f0f00000000,4,[3,0,4,1]),(0x0000ffff00000000,4,[2,3,1,0]),(0x0000000000000f0f,3,[3,1,0]),(0x00cc00cc00cc00cc,4,[4,0,5,2]),(0x5555000055550000,4,[2,5,3,1]),(0x5050505050505050,4,[5,3,1,4]),(0x0000000005050505,3,[3,1,4]),(0x3030000030300000,3,[5,3,0]),(0x0000000050505050,3,[3,1,4]),(0x2020202020202020,3,[5,3,4]),(0x2222000022220000,3,[5,3,2]),(0x5050000050500000,3,[5,3,1]),(0xa0a0a0a0a0a0a0a0,4,[5,1,3,4]),(0xffff000000000000,4,[2,3,0,1]),(0x00a000a000a000a0,3,[5,1,4]),(0x000000000000aaaa,3,[2,3,1]),(0x0505050500000000,3,[3,1,4]),(0xaaaa0000aaaa0000,4,[5,2,3,1]),(0x00000000f0f0f0f0,4,[3,1,0,4]),(0x0000aaaa00000000,3,[2,3,1]),(0xf0f00000f0f00000,4,[5,3,0,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s7_B s7_L rfl,mkSlice (w := 1) stop_B s11_B s11_L rfl,mkSlice (w := 0) stop_B s12_B s12_L rfl,mkSlice (w := 1) stop_B s13_B s13_L rfl,mkSlice (w := 4) stop_B s15_B s15_L rfl,mkSlice (w := 16) stop_B s16_B s16_L rfl,mkSlice (w := 4) stop_B s13_B s13_L rfl,mkSlice (w := 16) stop_B s13_B s13_L rfl,phaseSlice (w := 8) (flip := true) s19_B s19_L rfl,mkSlice (w := 0) stop_B s21_B s21_L rfl,mkSlice (w := 0) stop_B s4_B s4_L rfl,mkSlice (w := 32) stop_B s23_B s23_L rfl,mkSlice (w := 0) stop_B s24_B s24_L rfl,mkSlice (w := 0) stop_B s6_B s6_L rfl,mkSlice (w := 32) stop_B s4_B s4_L rfl,mkSlice (w := 32) stop_B s6_B s6_L rfl,mkSlice (w := 0) stop_B s3_B s3_L rfl,phaseSlice (w := 2) (flip := true) s17_B s17_L rfl,mkSlice (w := 16) stop_B s25_B s25_L rfl,mkSlice (w := 4) stop_B s6_B s6_L rfl,mkSlice (w := 0) stop_B s3_B s3_L rfl,mkSlice (w := 20) stop_B s0_B s0_L rfl,mkSlice (w := 4) stop_B s3_B s3_L rfl,mkSlice (w := 5) stop_B s0_B s0_L rfl,mkSlice (w := 17) stop_B s0_B s0_L rfl,mkSlice (w := 20) stop_B s0_B s0_L rfl,mkSlice (w := 5) stop_B s26_B s26_L rfl,mkSlice (w := 48) stop_B s22_B s22_L rfl,mkSlice (w := 5) stop_B s0_B s0_L rfl,mkSlice (w := 1) stop_B s0_B s0_L rfl,mkSlice (w := 32) stop_B s3_B s3_L rfl,mkSlice (w := 17) stop_B s10_B s10_L rfl,mkSlice (w := 4) stop_B s5_B s5_L rfl,mkSlice (w := 33) stop_B s0_B s0_L rfl,mkSlice (w := 20) stop_B s14_B s14_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,1,4)]))) (RL (0,[(0,2,4),(3,1,2)]))) (RN (RL (21,[])) (RL (0,[(1,1,3),(0,5,4)])))) (RN (RN (RL (1,[(2,2,4)])) (RL (0,[(0,2,4)]))) (RN (RL (1,[(0,0,3),(1,5,4)])) (RL (9,[(2,0,1),(3,5,4)]))))) (RN (RN (RN (RL (1,[(2,0,4)])) (RL (11,[(1,0,2)]))) (RN (RL (0,[(2,2,3),(3,1,2)])) (RL (8,[(1,0,1)])))) (RN (RN (RL (2,[(0,0,1)])) (RL (8,[(3,0,3)]))) (RN (RL (1,[(1,0,3)])) (RL (8,[(0,0,1),(1,5,2)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (11,[(3,0,3)]))) (RL (9,[(3,0,3),(0,0,1)]))) (RN (RL (1,[(0,1,3)])) (RL (1,[(3,0,4),(0,0,3)])))) (RN (RN (RL (0,[(1,3,4)])) (RL (1,[(0,0,4),(1,5,2)]))) (RN (RL (1,[(0,0,3),(1,2,4)])) (RL (9,[(2,2,4)]))))) (RN (RN (RN (RL (0,[(1,1,3)])) (RL (11,[(1,3,4),(0,5,2)]))) (RN (RL (4,[(1,2,3),(0,5,4)])) (RL (8,[(3,1,3),(3,5,2)])))) (RN (RN (RL (4,[(2,1,2)])) (RL (8,[(1,0,3),(0,5,2)]))) (RN (RL (8,[(2,2,3),(1,5,1)])) (RL (1,[(1,3,4),(2,5,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(2,0,1),(2,0,3)]))) (RL (8,[(2,2,3)]))) (RN (RL (9,[(2,0,1)])) (RL (9,[(3,0,2)])))) (RN (RN (RL (11,[(0,3,4),(3,5,2)])) (RL (11,[(2,2,3)]))) (RN (RL (0,[(1,2,4),(0,1,2)])) (RL (9,[(0,2,4)]))))) (RN (RN (RN (RL (13,[])) (RL (5,[(1,3,4),(0,5,1)]))) (RN (RL (25,[])) (RL (9,[(1,0,4)])))) (RN (RN (RL (4,[(1,1,2)])) (RL (12,[(0,3,4)]))) (RN (RL (9,[(3,0,3),(3,5,2)])) (RL (11,[(3,3,4)])))))) (RN (RN (RN (RN (RL (10,[])) (RL (8,[(2,2,3),(0,3,4),(3,6,1)]))) (RN (RL (9,[(3,1,4)])) (RL (8,[(1,0,1),(0,5,2)])))) (RN (RN (RL (17,[])) (RL (8,[(0,0,3)]))) (RN (RL (28,[])) (RL (9,[(3,0,4),(1,5,2)]))))) (RN (RN (RN (RL (0,[(0,2,3),(1,5,0)])) (RL (8,[(0,1,2)]))) (RN (RL (27,[])) (RL (8,[(2,1,3),(3,5,2)])))) (RN (RN (RL (20,[])) (RL (8,[(1,0,3),(0,5,1)]))) (RN (RL (3,[(0,2,3)])) (RL (0,[(1,1,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (0,[(0,2,3)])) (RL (1,[(2,0,3),(0,0,1)]))) (RL (30,[]))) (RN (RL (1,[(2,0,1)])) (RL (11,[(1,0,4),(2,5,3)])))) (RN (RN (RL (9,[(0,2,4),(3,5,3)])) (RL (8,[(3,1,2)]))) (RN (RL (1,[(0,0,3)])) (RL (9,[(0,1,4),(3,5,0)]))))) (RN (RN (RN (RL (9,[])) (RL (31,[(2,2,3)]))) (RN (RL (24,[])) (RL (9,[(0,0,4)])))) (RN (RN (RL (4,[(0,3,4)])) (RL (0,[(3,3,4)]))) (RN (RL (9,[(3,1,4),(3,5,0)])) (RL (11,[(0,3,4)])))))) (RN (RN (RN (RN (RL (8,[(0,0,3),(3,5,2)])) (RL (0,[(3,1,2)]))) (RN (RL (4,[(3,0,4)])) (RL (8,[(0,0,1)])))) (RN (RN (RL (11,[(0,2,4)])) (RL (1,[(0,0,4),(3,5,2)]))) (RN (RL (8,[(0,2,3),(0,3,4)])) (RL (9,[(2,0,4)]))))) (RN (RN (RN (RL (9,[(0,2,3)])) (RL (9,[(0,3,4),(3,5,2)]))) (RN (RL (0,[(1,1,3),(0,5,2)])) (RL (8,[(3,1,3)])))) (RN (RN (RL (11,[(2,1,4)])) (RL (8,[(1,0,3)]))) (RN (RL (0,[(3,1,2),(1,5,4)])) (RL (11,[(1,3,4),(2,5,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[(3,2,3)])) (RL (11,[(3,0,3),(3,5,2)]))) (RL (8,[(0,3,4),(2,2,3)]))) (RN (RL (8,[(0,1,4)])) (RL (11,[(3,0,4),(1,1,4)])))) (RN (RN (RL (1,[(2,3,4)])) (RL (1,[(2,0,1),(3,5,3)]))) (RN (RL (9,[(0,0,3)])) (RL (1,[(2,2,4),(1,3,4),(0,6,0)]))))) (RN (RN (RN (RL (14,[])) (RL (0,[(1,2,3),(0,5,4)]))) (RN (RL (26,[(1,1,2)])) (RL (9,[(2,0,4),(3,5,3)])))) (RN (RN (RL (11,[(1,1,4)])) (RL (0,[(3,1,3)]))) (RN (RL (9,[(3,0,3),(1,5,4)])) (RL (0,[(1,3,4),(0,5,1)])))))) (RN (RN (RN (RN (RL (12,[])) (RL (0,[(0,1,4)]))) (RN (RL (1,[(1,3,4)])) (RL (8,[(1,0,1),(0,5,3)])))) (RN (RN (RL (1,[(0,0,1)])) (RL (9,[(2,0,2)]))) (RN (RL (9,[(0,0,3),(0,0,1)])) (RL (9,[(0,2,4),(1,5,3)]))))) (RN (RN (RN (RL (11,[(0,2,4),(3,5,1)])) (RL (8,[(0,3,4),(3,5,1)]))) (RN (RL (1,[(3,0,4)])) (RL (8,[(2,1,4),(3,5,3)])))) (RN (RN (RL (9,[(0,0,1)])) (RL (8,[(1,0,3),(2,5,1)]))) (RN (RL (8,[(2,2,3),(3,5,1)])) (RL (1,[(2,0,1),(0,0,3)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[(2,2,3)])) (RL (11,[(2,0,3),(3,5,2)]))) (RL (29,[]))) (RN (RL (22,[])) (RL (0,[(1,1,3),(2,5,4)])))) (RN (RN (RL (8,[(0,0,1),(3,5,2)])) (RL (33,[]))) (RN (RL (1,[(3,0,3)])) (RL (8,[(2,3,4),(3,5,1)]))))) (RN (RN (RN (RL (8,[])) (RL (9,[(0,3,4),(1,5,2)]))) (RN (RL (23,[])) (RL (8,[(2,0,1)])))) (RN (RN (RL (18,[(0,0,1)])) (RL (11,[(2,0,4)]))) (RN (RL (1,[(0,0,1),(3,5,3)])) (RL (1,[(0,3,4),(3,5,2)])))))) (RN (RN (RN (RN (RL (7,[])) (RL (11,[(3,0,2)]))) (RN (RL (1,[(3,1,3)])) (RL (0,[(2,3,4)])))) (RN (RN (RL (16,[])) (RL (8,[(0,0,3),(1,5,2)]))) (RN (RL (0,[(0,1,2),(1,0,3)])) (RL (0,[(2,3,4),(2,0,3)]))))) (RN (RN (RN (RL (1,[(1,2,4)])) (RL (1,[(3,3,4)]))) (RN (RL (26,[])) (RL (8,[(3,1,3),(3,5,0)])))) (RN (RN (RL (5,[(2,2,4)])) (RL (9,[(1,0,2),(0,5,3)]))) (RN (RL (1,[(2,2,4),(2,0,3)])) (RL (0,[(1,3,4),(2,5,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (11,[(2,0,3)]))) (RL (0,[(3,1,2),(1,0,3)]))) (RN (RL (5,[(3,0,1)])) (RL (8,[(2,0,3)])))) (RN (RN (RL (1,[(0,3,4)])) (RL (0,[(3,1,4)]))) (RN (RL (0,[(0,1,2)])) (RL (9,[(3,2,4)]))))) (RN (RN (RN (RL (11,[])) (RL (0,[(1,3,4),(0,5,2)]))) (RN (RL (11,[(2,2,4)])) (RL (8,[(1,1,3)])))) (RN (RN (RL (5,[(1,2,4)])) (RL (0,[(0,1,3)]))) (RN (RL (1,[(2,2,4),(0,0,4)])) (RL (2,[(0,0,1),(3,5,4)])))))) (RN (RN (RN (RN (RL (11,[(0,0,4),(3,5,2)])) (RL (1,[(0,1,3),(3,5,0)]))) (RN (RL (1,[(1,0,4)])) (RL (9,[(1,2,4),(0,5,0)])))) (RN (RN (RL (18,[])) (RL (11,[(0,0,4)]))) (RN (RL (1,[(2,2,4),(0,0,3)])) (RL (9,[(3,0,4),(3,5,2)]))))) (RN (RN (RN (RL (8,[(0,0,2)])) (RL (11,[(0,2,3)]))) (RN (RL (11,[(1,0,4),(0,5,2)])) (RL (8,[(2,1,3)])))) (RN (RN (RL (8,[(0,3,4)])) (RL (9,[(1,0,2),(2,5,4)]))) (RN (RL (9,[(3,0,3),(3,5,4)])) (RL (11,[(0,0,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,1,4),(3,5,2)]))) (RL (9,[(3,0,3)]))) (RN (RL (8,[(2,3,4)])) (RL (11,[(1,0,4)])))) (RN (RN (RL (0,[(0,3,4),(3,5,2)])) (RL (9,[(2,3,4)]))) (RN (RL (0,[(0,1,2),(2,2,4)])) (RL (8,[(0,1,4),(3,5,3)]))))) (RN (RN (RN (RL (5,[])) (RL (1,[(1,3,4),(0,5,0)]))) (RN (RL (8,[(3,0,2)])) (RL (8,[(0,1,3)])))) (RN (RN (RL (19,[])) (RL (7,[(0,2,3)]))) (RN (RL (1,[(3,1,3),(3,5,0)])) (RL (11,[(2,3,4)])))))) (RN (RN (RN (RN (RL (9,[(0,0,2),(3,5,3)])) (RL (31,[]))) (RN (RL (8,[(2,1,4)])) (RL (8,[(3,0,1)])))) (RN (RN (RL (5,[(0,1,3)])) (RL (9,[(0,0,2)]))) (RN (RL (0,[(2,0,3),(0,1,2)])) (RL (9,[(3,0,4)]))))) (RN (RN (RN (RL (11,[(0,2,4),(1,5,1)])) (RL (9,[(0,3,4)]))) (RN (RL (0,[(1,2,3),(0,5,1)])) (RL (9,[(3,0,4),(3,5,3)])))) (RN (RN (RL (0,[(2,0,3)])) (RL (9,[(1,0,2),(0,5,4)]))) (RN (RL (11,[(3,0,2),(1,5,3)])) (RL (11,[(1,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (5,[(2,3,4)])) (RL (0,[(3,1,4),(3,5,2)]))) (RL (0,[(2,0,3),(3,1,2)]))) (RN (RL (9,[(0,1,4)])) (RL (34,[])))) (RN (RN (RL (15,[])) (RL (9,[(0,0,2),(1,5,3)]))) (RN (RL (8,[(0,2,3)])) (RL (8,[(1,0,1),(2,5,3)]))))) (RN (RN (RN (RL (4,[])) (RL (32,[]))) (RN (RL (1,[(1,0,4),(0,5,3)])) (RL (6,[(0,2,3)])))) (RN (RN (RL (0,[(1,0,3)])) (RL (11,[(3,0,4)]))) (RN (RL (1,[(1,2,4),(2,0,3)])) (RL (11,[(1,3,4),(0,5,0)])))))) (RN (RN (RN (RN (RL (1,[(0,0,4)])) (RL (0,[(2,1,4)]))) (RN (RL (1,[(2,0,3)])) (RL (9,[(1,2,4),(2,5,0)])))) (RN (RN (RL (0,[(0,1,2),(0,2,3)])) (RL (0,[(2,1,3)]))) (RN (RL (11,[(0,0,2)])) (RL (1,[(0,3,4),(1,5,2)]))))) (RN (RN (RN (RL (0,[(0,2,3),(3,5,0)])) (RL (19,[(3,0,3)]))) (RN (RL (8,[(0,2,3),(3,5,0)])) (RL (9,[(0,0,1),(3,5,4)])))) (RN (RN (RL (5,[(0,0,1)])) (RL (11,[(1,0,4),(0,5,3)]))) (RN (RL (11,[(3,0,2),(3,5,3)])) (RL (11,[(1,0,3)]))))))))))
def stop_t : Tabs := (265,166,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (2,18)) (RL (9,5))) (RL (7,21))) (RN (RN (RL (24,18)) (RL (54,35))) (RL (34,48)))) (RN (RN (RN (RL (24,16)) (RL (34,0))) (RL (39,37))) (RN (RL (41,35)) (RL (34,3))))) (RN (RN (RN (RN (RL (25,29)) (RL (15,22))) (RL (12,29))) (RN (RL (24,29)) (RL (8,11)))) (RN (RN (RN (RL (53,37)) (RL (53,0))) (RL (62,26))) (RN (RL (6,18)) (RL (2,32)))))) (RN (RN (RN (RN (RN (RL (2,0)) (RL (10,3))) (RL (28,20))) (RN (RN (RL (39,3)) (RL (56,58))) (RL (6,20)))) (RN (RN (RN (RL (53,52)) (RL (38,32))) (RL (7,1))) (RN (RL (8,26)) (RL (41,3))))) (RN (RN (RN (RN (RL (34,50)) (RL (24,21))) (RL (53,33))) (RN (RL (25,17)) (RL (15,29)))) (RN (RN (RN (RL (6,4)) (RL (53,22))) (RL (7,29))) (RN (RL (38,36)) (RL (6,50))))))) (RN (RN (RN (RN (RN (RN (RL (2,3)) (RL (9,27))) (RL (8,32))) (RN (RN (RL (15,11)) (RL (54,58))) (RL (55,51)))) (RN (RN (RN (RL (9,11)) (RL (38,0))) (RL (2,35))) (RN (RL (2,22)) (RL (34,36))))) (RN (RN (RN (RN (RL (9,1)) (RL (24,11))) (RL (25,19))) (RN (RL (28,22)) (RL (13,1)))) (RN (RN (RN (RL (53,5)) (RL (53,18))) (RL (6,23))) (RN (RL (7,4)) (RL (6,11)))))) (RN (RN (RN (RN (RN (RL (7,3)) (RL (13,21))) (RL (8,16))) (RN (RL (53,17)) (RL (7,35)))) (RN (RN (RN (RL (7,23)) (RL (40,50))) (RL (12,36))) (RN (RL (6,3)) (RL (2,5))))) (RN (RN (RN (RN (RL (40,32)) (RL (24,58))) (RL (24,0))) (RN (RL (39,35)) (RL (25,23)))) (RN (RN (RN (RL (2,50)) (RL (53,48))) (RL (12,0))) (RN (RL (47,11)) (RL (8,52)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (54,22)) (RL (9,19))) (RL (24,22))) (RN (RN (RL (54,18)) (RL (54,48))) (RL (38,4)))) (RN (RN (RN (RL (53,21)) (RL (34,33))) (RL (53,1))) (RN (RL (7,22)) (RL (34,18))))) (RN (RN (RN (RN (RL (54,50)) (RL (15,31))) (RL (54,36))) (RN (RL (25,27)) (RL (10,18)))) (RN (RN (RN (RL (10,26)) (RL (53,4))) (RL (2,1))) (RN (RL (62,58)) (RL (2,52)))))) (RN (RN (RN (RN (RN (RL (61,29)) (RL (12,30))) (RL (8,1))) (RN (RN (RL (28,30)) (RL (60,52))) (RL (7,11)))) (RN (RN (RN (RL (12,4)) (RL (38,35))) (RL (8,18))) (RN (RL (2,16)) (RL (57,59))))) (RN (RN (RN (RN (RL (7,5)) (RL (24,50))) (RL (56,50))) (RN (RL (10,11)) (RL (24,30)))) (RN (RN (RN (RL (54,52)) (RL (53,36))) (RL (9,0))) (RN (RL (44,36)) (RL (8,3))))))) (RN (RN (RN (RN (RN (RN (RL (28,29)) (RL (9,35))) (RL (6,5))) (RN (RN (RL (53,49)) (RL (56,26))) (RL (2,19)))) (RN (RN (RN (RL (34,35)) (RL (38,18))) (RL (6,52))) (RN (RL (55,23)) (RL (40,0))))) (RN (RN (RN (RN (RL (13,29)) (RL (24,20))) (RL (38,3))) (RN (RL (6,0)) (RL (13,3)))) (RN (RN (RN (RL (6,22)) (RL (53,20))) (RL (7,19))) (RN (RL (10,58)) (RL (6,36)))))) (RN (RN (RN (RN (RN (RL (8,0)) (RL (14,30))) (RL (13,11))) (RN (RL (13,5)) (RL (8,4)))) (RN (RN (RN (RL (9,3)) (RL (41,43))) (RL (25,26))) (RN (RL (2,4)) (RL (2,23))))) (RN (RN (RN (RN (RL (24,26)) (RL (28,16))) (RL (28,26))) (RN (RL (9,29)) (RL (28,18)))) (RN (RN (RN (RL (34,32)) (RL (54,21))) (RL (24,48))) (RN (RL (56,48)) (RL (8,58))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0 : List StP := [([w41,w55,w62,w72,w75],[33,3,34,14,27,1,8,24,55,39]),([w13,w20,w41,w57,w63],[1,5,3,8,7,65,71,12,70,24,231])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_D4 : BTree StP := (BL stop_G4x0)
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_G4x0_ok)
noncomputable def stop_G5x0 : List StP := [([w41,0xb3a03300b3a03300,w49,w63,w75,w81],[3,8,5,1,7,135,70,59,141,113,83,24,104,67,116,44,121,145,103,37,114,31]),([w41,w49,w62,w64,w69],[3,7,8,5,1,41,34,48,22,14,21,11,16,35,27,231])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w2,w13,w34,w49,w69],[7,11,1,41,5,3,16,17,27,18,26,40,23,14,46,231,267]),([w13,w34,w41,w49,w72,w75],[7,3,9,8,33,24,18,34,27,1,41,107,94,5,127,231]),([w13,w20,w34,w41,w49,w75],[8,5,7,9,3,17,18,34,27,1,70,24,41,14,122,231]),([w10,w13,w38,w49,w69],[1,11,3,9,45,41,5,153,42,18,26,231]),([w13,w38,w41,w49,w63,w72],[1,18,7,24,8,45,9,75,33,4,3,5,95,231]),([w13,w20,w38,w41,w49,w63],[1,7,18,8,45,5,9,3,24,231,0]),([w41,w62,w63,w66,w72,w75],[3,8,1,21,29,27,33,24,7,18,112,66]),([w35,w49,w62,w69,w75],[3,7,8,5,1,41,34,48,19,22,21,11,35,14,27,231])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w41,w55,w63,w72,w73,w75],[33,3,10,14,7,18,1,8,2,24,50,66,142,79,31]),([w1,w41,w55,w63,w72,w75],[3,24,7,14,33,18,10,8,2,27,31,1,66,0]),([w41,w49,0xecececec0000ecec,w63,w69,w75],[3,4,14,16,9,7,8,18,31,40,1,71]),([w20,w34,w41,w49,w62,w75],[1,18,27,8,34,40,5,14,24,71,41]),([w0,w20,w41,w57,w63,w75],[8,3,5,1,65,22,29,18,160,7,70,24,71,59,76,155,12]),([w13,w40,w49,w63,w69],[3,1,8,4,5,45,7,42,9,23,26,231,412]),([w13,w39,w49,w63,w69],[3,1,8,4,5,82,16,17,18,9,26,11,19,56,231,412])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([0x5f4cffcc5f4cffcc,w41,w49,w63,w75,w81],[8,3,24,7,1,33,94,5,95,79,67,116,159,50,113,83,66,117,132,57,103,37,114,31]),([0x0e0e0c0ceeeecccc,w41,w49,w63,w69,w75],[156,98,42,18,7,45,3,8,27,1,37,102]),([w13,w20,w41,w53,w63,w75],[8,3,7,17,4,9,5,18,54,59,44,84,27])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w41,w49,w55,w62,w69,w75],[3,34,27,8,14,9,1,40,68,55,5,72,39,71,260,187,0]),([w34,w41,w49,w62,w72,w75],[18,1,27,34,24,8,40,33,41,111,5,0]),([w20,w41,w57,w61,w63,w75],[3,8,5,1,7,18,70,24,87,157,65,98,37,231,0]),([w13,w41,w49,w57,w63,w69],[3,1,7,8,42,27,9,45,50,12,5,231,179,0]),([w36,w49,w62,w69,w75],[3,7,8,5,40,1,34,27,41,14,21,16,35,26,231]),([w41,w49,w62,w65,w69],[3,7,8,5,1,4,34,48,22,14,21,11,80,35,27,231]),([w13,w41,w49,w60,w69],[3,1,8,4,5,7,16,9,17,23,26,11,19,231,412])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BL stop_G5x2) (BN (BL stop_G5x3) (BL stop_G5x4))))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LL stop_B stop_W stop_I4 stop_G5x1_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x2_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x3_ok) (LL stop_B stop_W stop_I4 stop_G5x4_ok))))
noncomputable def stop_G6x0 : List StP := [([w32,w34,w49,w61,w69,w75],[52,40,1,41,5,7,6,3,16,25,46,61,62,14,23,21,12,216,175,214]),([w10,w15,w49,w61,w69,w75],[11,5,1,18,3,9,25,34,16,62,41,21,61,6,76,119,12,216,175,247]),([w2,w34,w49,w61,w69,w75],[7,11,5,34,6,3,1,41,19,40,14,76,46,23,16,26,231,266,215,0]),([w34,w41,w49,w61,w72,w75],[34,1,25,18,24,8,9,3,40,7,33,5,272,231,273,253,274,0]),([w20,w34,w41,w49,w61,w75],[18,1,12,7,3,8,5,34,9,40,14,30,6,24,25,274,231,277,272,0]),([w10,w38,w49,w61,w69,w75],[11,5,42,34,6,3,41,9,21,1,45,62,76,120,61,26,231,295,213,0]),([w10,w41,w49,w61,w72,w75],[11,1,34,18,25,62,33,24,41,21,9,3,7,37,5,231,300,301,272]),([w10,w20,w41,w49,w61,w75],[11,1,34,6,5,62,25,21,41,7,9,14,3,37,24,12,61,231,274,302,303]),([w38,w41,w49,w61,w63,w72,w75],[24,8,2,7,18,45,9,75,3,1,23,5,37,231,0]),([w0,w38,w41,w49,w63,w72,w75],[2,37,18,39,1,3,24,8,45,75,7,28,4,23,33,34,50,5]),([w20,w38,w41,w49,w61,w63,w75],[8,5,7,2,45,9,18,3,1,24,87,23,74,37,231,0]),([w0,w20,w38,w41,w49,w63,w75],[8,5,2,37,45,18,39,1,3,22,7,28,24,4,23,59,34,50,74,175,0]),([w17,w49,w61,w63,w69,w75],[21,61,62,1,12,19,2,4,11,6,39,25,208,175]),([w0,w17,w49,w63,w69,w75],[4,29,22,1,12,3,19,2,6,11,9,208,175])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w41,w42,w49,w65,w69,w81],[4,2,20,1,80,6,69,10,35,5,48,19,11,44,13,208,347]),([w41,w49,w63,w65,w72,w81],[3,8,10,2,1,25,21,18,43,7,49,11,15,5,231,355])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w6,w41,w49,w63,w72,w81],[1,25,4,48,18,86,8,10,2,3,22,21,7,130,11,43,151,77,15,29,220,356,219]),([w20,w41,w49,w63,w65,w81],[3,8,7,2,1,6,12,4,5,10,11,15,14,20,13,24,30,231,354]),([w6,w20,w41,w49,w63,w81],[1,4,20,48,18,12,10,8,30,14,22,2,13,6,7,11,15,86,223,224,357]),([w14,w41,w49,w72,w75,w81],[4,10,28,18,77,43,8,7,2,3,36,21,17,75,1,11,78,15,44,220,219,374]),([w14,w20,w41,w49,w75,w81],[7,4,20,28,18,8,44,9,48,10,2,13,17,30,6,11,15,85,33,223,398,224]),([w20,w41,w52,w63,w75,w81],[3,8,5,7,2,54,6,12,4,162,11,15,14,20,97,24,30,231,403])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w1,w30,w41,w49,w63,w69],[4,16,17,7,9,3,31,14,23,11,2,138,10,208,176]),([w1,w16,w49,w63,w69,w75],[4,16,17,7,9,3,14,2,6,11,1,10,208,176]),([w41,w45,w49,w60,w69,w81],[4,2,65,20,1,69,6,10,48,19,23,5,11,26,53,208,347])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w17,w49,w63,w69,w75,w81],[4,20,12,13,29,22,2,19,10,6,9,11,16,17,179,177,178,173,180]),([w41,w55,w63,w72,w75,w81],[8,1,33,2,10,49,25,7,3,18,17,81,20,43,253,211,231,0]),([w26,w41,w63,w72,w75,w81],[3,10,2,8,21,23,81,111,1,18,33,25,49,36,43,5,176,175,262]),([w20,w41,w51,w63,w75,w81],[90,11,12,13,6,85,15,10,2,146,5,14,231,211]),([w20,w41,w44,w63,w75,w81],[8,10,2,9,1,21,12,4,6,5,14,11,22,15,13,33,30,176,223,283]),([w49,w54,w63,w70,w75,w81],[4,20,12,13,32,22,9,18,19,123,2,16,11,36,17,179,335,192,334,189]),([w23,w49,w54,w63,w75,w81],[22,4,20,68,12,13,18,16,55,9,11,17,6,2,150,179,337,192,334,189]),([w17,w49,w63,w72,w75,w81],[3,10,8,2,21,1,25,9,18,33,36,11,49,22,15,43,5,176,175,178]),([w17,w20,w49,w63,w75,w81],[3,8,10,2,9,1,12,6,4,5,11,20,22,15,30,13,24,176,175,284,178]),([w17,w49,w63,w70,w75,w81],[20,13,15,4,43,12,2,5,11,18,17,19,163,9,179,175,189]),([w17,w23,w49,w63,w75,w81],[20,13,15,4,29,12,2,19,11,17,6,10,9,16,179,175,189]),([w36,w42,w49,w69,w75,w81],[3,2,1,8,10,35,6,5,41,72,12,40,20,15,13,44,32,346]),([0x3c3c3c3c3c3c3c3c,w41,w49,w69,w75,w81],[28,2,3,8,10,44,4,6,9,12,72,13,11,20,17,15,115,175,176]),([0x3f0c3f0c3f0c3f0c,w41,w49,w63,w75,w81],[28,2,8,13,29,36,21,3,9,33,6,22,17,15,61,172,176,223]),([w41,w49,w63,0xf3c0f3c0f3c0f3c0,w75,w81],[1,2,8,9,5,4,23,20,36,43,18,13,22,17,15,32,172,176,219]),([w36,w49,w63,w72,w75,w81],[3,8,10,2,1,25,21,18,33,7,40,15,43,5,231,211]),([w20,w36,w49,w63,w75,w81],[3,8,7,2,1,6,12,4,5,10,40,15,14,20,13,33,30,231,352]),([w40,w45,w49,w63,w69,w81],[3,2,10,9,6,1,8,5,73,109,23,45,20,26,15,53,13,32,382]),([0x3333cccc3333cccc,w41,w49,w63,w69,w81],[10,2,3,8,9,1,53,6,12,4,65,11,20,22,15,13,97,176,175])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w16,w21,w49,w63,w75,w81],[10,30,4,20,17,19,2,9,1,12,6,11,22,13,187,200,201,206])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([0x4c4ccccc4c4ccccc,w41,w63,w69,w75,w81],[10,4,20,16,17,14,18,9,12,13,2,11,22,6,187,181,179]),([w41,w49,w63,0xf0f0fafa0000aaaa,w69,w75],[8,5,7,2,11,1,27,6,19,4,21,9,76,26,231,280]),([0x2a2aaaaa2a2aaaaa,w49,w63,w69,w75,w81],[10,4,20,16,17,14,2,9,1,6,12,11,22,13,187,181,179]),([w39,w45,w49,w63,w69,w81],[3,2,10,48,6,1,8,5,73,19,11,20,26,15,53,13,32,382,246]),([w41,w49,w59,w63,w69,w74],[3,1,8,5,38,4,18,26,11,21,17,14,16,51,231,179]),([w12,w41,w49,w62,w69,w75],[3,7,5,8,16,9,4,2,51,22,14,21,11,48,35,39,17,1,27,231,216,422,281,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([0x00000000f0f0c0c0,w41,w49,w60,w69,w75],[3,8,5,38,4,1,2,6,23,69,34,11,63,7,19,26,231,413]),([w41,w49,w59,w62,w69,w75],[3,7,8,5,38,4,2,22,14,21,11,35,51,231,187]),([w4,w41,w49,w63,w69,w74],[3,1,5,8,28,12,51,4,48,18,19,26,11,21,17,7,27,16,39,231,422]),([w1,w35,w49,w63,w69,w75],[3,8,5,2,7,4,16,6,10,17,14,11,31,1,27,35,60,231,429,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w49,w56,w63,w71,w75,w81],[20,137,15,32,4,9,25,19,47,18,11,2,187,175,406])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([0x00000000f5f50000,w41,w49,w63,w64,w69],[4,16,17,7,14,3,2,6,10,11,1,208,231,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w35,w49,w63,w69,w73,w75],[3,8,5,10,2,35,6,30,4,19,11,21,1,12,64,31,231,430])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w13,w34,w41,w49,w69,w75],[14,40,18,16,27,7,9,3,17,34,6,1,41,46,216,208,280,0]),([w1,w41,w49,w63,w64,w69],[16,4,14,17,3,7,2,31,6,11,1,10,208,231,0]),([w13,w38,w41,w49,w63,w69],[42,45,18,7,26,5,9,3,27,8,4,326,280,325,0]),([w13,w41,w49,w63,w72,w75],[3,8,2,7,18,9,24,33,21,4,17,11,27,1,5,231,325,222,0]),([w5,w41,w49,w63,w72,w75],[3,8,2,1,12,18,24,43,21,4,22,34,39,11,7,5,231,394,222]),([w13,w20,w41,w49,w63,w75],[3,8,2,7,9,6,4,5,27,17,11,1,24,14,84,231,390,226,0]),([w5,w20,w41,w49,w63,w75],[3,8,2,1,12,6,4,5,14,22,11,39,7,24,34,231,393,226]),([w19,w41,w49,w61,w69,w75],[3,34,1,17,5,4,6,7,19,9,12,11,25,175,187,215])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_G6x12 : List StP := [([w41,w49,0xecec0000ecec0000,w63,w69,w81],[10,12,32,35,13,15,14,20,11,2,18,24,22,211,187,255,206]),([w41,w49,w63,w64,w69,w73],[30,21,64,4,10,7,14,11,2,16,6,1,31,208,231]),([w41,w47,w63,w72,w75,w81],[3,1,2,8,21,25,10,9,18,33,49,14,17,61,5,36,175,220,384])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
noncomputable def stop_G6x13 : List StP := [([w10,w13,w41,w49,w69,w75],[19,11,18,7,9,21,5,27,34,17,41,16,6,3,1,216,231,305,307,0]),([w41,w49,w63,w69,w75,0xffff0a0a0a0a0a0a],[8,5,10,11,1,2,6,19,12,4,21,39,58,7,31,231,305,290]),([w2,w13,w41,w49,w63,w69],[16,9,17,14,1,154,4,23,3,7,26,296,231,0]),([w41,w49,w63,w69,w75,0xffff0c0c0c0c0c0c],[3,34,8,2,4,9,1,12,29,6,164,11,22,64,14,176,349]),([w16,w49,w63,w69,w73,w75],[21,30,64,10,9,19,1,12,4,2,6,3,11,31,208,176]),([w41,w49,w63,w69,w75,0xffffcccc0f0f0c0c],[3,8,29,16,4,34,1,2,12,6,11,63,17,14,7,231,416]),([w41,w49,w62,w63,w66,w69,w75],[3,8,1,4,9,27,22,29,21,7,18,71,208,241,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
noncomputable def stop_G6x14 : List StP := [([w33,w41,w49,w63,w72,w75,w81],[2,24,8,3,10,18,1,7,33,4,9,23,94,50,66,5,95,79,31,211,181,0]),([w41,w42,w49,w64,w69,w81],[2,23,41,3,10,35,5,19,48,6,44,13,291,208]),([w41,w49,w63,w64,w72,w81],[3,8,10,2,1,25,21,18,33,7,11,49,15,43,5,231,293]),([w41,w49,w63,0xf5f5000000000000,w64,w69],[21,30,64,10,35,19,4,2,11,6,31,208,231]),([w0,w39,w49,w63,w69,w75],[3,8,5,2,1,4,6,28,29,19,22,34,11,9,39,16,89,26,231,426,427]),([w13,w41,w49,w53,w63,w69,w75],[3,7,17,4,9,8,16,27,21,18,1,208,241,207,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x14_ok : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
noncomputable def stop_G6x15 : List StP := [([w20,w34,w41,w49,w59,w75,w81],[18,7,3,8,5,1,10,30,14,129,24,140,71,67,4,92,37,83,51,31,276,274]),([w20,w39,w49,w63,w75,w81],[3,8,36,2,1,6,5,4,9,30,11,15,20,13,24,10,28,231,381,313,288]),([w20,w35,w49,w63,w75,w81],[3,8,7,2,1,6,12,4,5,10,11,15,14,20,13,24,30,231,386])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x15_ok : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
noncomputable def stop_G6x16 : List StP := [([w41,w49,w57,w61,w63,w69,w75],[3,1,8,42,18,7,45,9,2,5,65,37,87,231,179,317,0]),([w1,w41,w49,w63,w65,w69],[3,8,5,38,4,7,2,31,6,17,10,11,1,14,27,35,60,231,358,0]),([w41,w49,w60,w72,w75,w81],[3,8,10,2,1,21,18,9,33,49,11,23,15,13,5,36,231,373]),([w0,w16,w49,w63,w69,w75],[3,1,2,8,4,12,5,6,14,34,16,63,22,11,17,175,187]),([w0,w40,w49,w63,w69,w75],[3,8,5,2,1,4,6,23,42,29,22,34,45,63,7,26,231,316]),([w13,w41,w49,w63,w69,w78],[3,1,8,7,4,84,42,27,17,23,9,26,11,12,5,231,368,216,326,325,0]),([w4,w13,w41,w49,w63,w69],[3,1,5,8,4,27,82,16,17,14,18,9,26,11,28,7,22,231,423,326,325,179,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x16_ok : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
noncomputable def stop_G6x17 : List StP := [([0x3300ffcc3300ffcc,w41,w49,w63,w75,w81],[10,2,8,7,30,24,25,12,21,3,6,22,17,15,172,175,224]),([w41,w49,w63,w72,w74,w75],[3,8,34,2,21,33,7,18,24,11,28,39,17,23,5,1,231,392,221]),([w20,w41,w49,w63,w74,w75],[3,8,7,2,6,39,28,12,4,11,17,5,21,24,14,34,30,1,231,391,225]),([w13,w22,w41,w49,w63,w69],[1,3,9,7,4,5,26,19,84,231,296])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x17_ok : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
noncomputable def stop_G6x18 : List StP := [([w41,0xececccccececcccc,w63,w69,w75,w81],[14,35,10,46,16,26,6,65,8,2,11,32,13,179,211,187]),([w1,w17,w49,w63,w69,w75],[3,2,8,10,4,9,5,16,6,31,27,17,11,22,19,29,60,176,179]),([w1,w36,w49,w63,w69,w75],[3,8,5,2,7,4,16,6,10,17,14,40,31,1,27,35,60,231,260,0]),([0x00000000fcfc0000,w41,w49,w63,w65,w69],[4,38,69,3,7,14,2,6,10,11,1,208,231,0]),([0x0000fcfcfcfcfcfc,w41,w49,w63,w69,w75],[3,8,143,14,2,39,6,1,35,11,21,22,46,12,31,10,231,361]),([0x0c0c0c0cffff0c0c,w41,w49,w63,w69,w75],[2,8,29,27,26,36,9,21,16,46,17,6,22,249,309,310])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x18_ok : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
noncomputable def stop_G6x19 : List StP := [([0x0a0a0a0affff0a0a,w41,w49,w63,w69,w75],[8,5,2,10,11,31,9,6,19,21,4,27,1,60,231,289])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x19_ok : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
noncomputable def stop_G6x20 : List StP := [([w41,w49,w55,w63,w69,w73,w75],[3,10,8,14,18,1,12,40,2,7,68,4,5,72,9,96,31,257,259,258,187,0]),([w34,w41,w49,w63,w72,w73,w75],[24,8,2,1,40,18,23,33,10,4,7,55,3,66,5,79,31,176,272,0]),([w20,w34,w41,w49,w63,w73,w75],[8,5,18,1,12,40,14,2,10,24,96,4,7,55,3,31,274]),([w20,w25,w41,w63,w75,w81],[3,1,8,2,7,4,6,12,9,5,10,13,11,17,15,30,20,24,14,175,176,321]),([w17,w49,w63,w69,w73,w75],[3,10,9,12,2,1,4,6,5,19,8,11,31,176,179]),([w36,w49,w63,w69,w73,w75],[3,8,5,10,2,35,6,16,4,14,40,21,1,12,64,30,31,231,257]),([w41,w49,w62,w67,w69,w75],[3,7,8,1,29,9,80,4,34,22,21,11,27,35,14,5,39,26,231,216,350,281,0]),([w41,w49,w62,w63,w72,w75],[3,8,2,1,27,18,21,33,9,11,22,24,112,5,7,231,389,221,0]),([w20,w40,w49,w63,w75,w81],[3,8,7,2,1,6,9,10,45,20,13,33,15,5,23,30,231,211]),([w41,w49,0xf0f0c0c000000000,w60,w69,w75],[3,8,5,2,1,6,7,4,19,30,11,23,37,26,231,179,0]),([w41,w49,w60,w61,w69,w75],[3,8,5,7,2,1,6,38,4,11,23,19,9,37,26,231,413,215,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x20_ok : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
noncomputable def stop_G6x21 : List StP := [([w12,w17,w49,w69,w75,w81],[3,17,51,2,10,9,4,6,5,11,77,16,48,20,15,1,19,32,175,176]),([w1,w24,w41,w49,w63,w69],[16,17,9,3,4,7,31,14,28,22,136,296,176,179]),([w20,w41,w43,w63,w75,w81],[28,2,8,7,3,4,9,6,47,15,25,24,12,5,20,30,172,176,223,404]),([w39,w49,w61,w63,w69,w75],[3,8,5,2,1,6,9,4,19,11,61,16,39,28,26,231,179,425,0]),([w5,w12,w41,w49,w69,w75],[3,7,5,8,4,16,34,22,82,2,35,28,39,89,14,11,9,1,12,231,423])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x21_ok : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
noncomputable def stop_G6x22 : List StP := [([w15,w49,w63,w69,w76,w81],[3,8,2,4,161,48,21,12,6,11,5,139,20,15,68,32,175,174,246]),([w41,w49,w63,w72,w76,w81],[1,8,2,25,4,10,48,21,18,33,11,49,15,5,77,175,220,285]),([w20,w41,w49,w63,w76,w81],[1,8,2,21,77,11,6,12,5,4,48,14,13,15,10,30,24,175,224,285]),([w20,w41,w49,w63,w64,w81],[3,8,7,2,1,6,12,4,5,10,11,15,14,20,13,24,30,231,292]),([w5,w41,w49,w59,w69,w75],[3,7,8,5,38,4,22,2,35,11,14,28,231,187]),([w13,w41,w49,w59,w63,w69],[3,1,8,5,38,4,7,26,11,18,14,9,35,231,187,179]),([0x22222a2a22222a2a,w49,w63,w69,w75,w81],[5,4,20,10,8,1,2,9,12,6,19,13,11,29,32,22,15,174,181,173])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x22_ok : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
noncomputable def stop_G6x23 : List StP := [([w20,w33,w41,w49,w63,w75,w81],[2,8,5,3,7,1,18,10,70,24,104,71,67,4,9,23,59,50,44,74,31,211,181,0]),([w34,w41,w49,w59,w72,w75,w81],[18,24,8,7,3,1,10,33,4,107,92,37,83,66,5,117,144,51,79,67,31,271,176,272]),([w17,w49,w59,w69,w75,w81],[20,10,15,9,32,38,4,13,11,2,6,19,51,26,176,179,291]),([w35,w42,w49,w69,w75,w81],[3,2,1,8,10,35,6,5,41,19,48,11,20,15,13,44,32,346]),([w39,w49,w63,w72,w75,w81],[3,8,10,2,1,21,9,18,33,49,11,15,13,5,36,28,231,383,286]),([w35,w49,w63,w72,w75,w81],[3,8,10,2,1,25,21,18,33,7,11,49,15,43,5,231,387]),([0x0f0f0c0cffffcccc,w41,w49,w63,w69,w75],[3,8,98,42,2,7,6,27,26,11,21,17,46,37,9,231,417,216]),([0x0000ccccf0f0fcfc,w41,w49,w63,w69,w75],[3,2,8,28,39,35,21,16,6,25,14,11,12,22,46,17,34,175,309,332])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x23_ok : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
noncomputable def stop_G6x24 : List StP := [([w1,w41,w49,w55,w63,w69,w75],[3,7,17,40,14,18,27,31,2,1,68,4,10,5,72,9,260,240,187,186,0]),([w1,w34,w41,w49,w63,w72,w75],[2,31,27,18,24,8,40,10,33,1,4,7,55,3,66,5,176,0]),([w1,w20,w34,w41,w49,w63,w75],[8,5,2,31,27,40,14,18,17,10,1,24,4,7,55,3,0]),([w41,w49,w63,w65,w69,w73],[3,8,5,10,2,1,6,35,38,4,11,21,12,64,14,30,31,231,359]),([0x2020aaaa2020aaaa,w49,w63,w69,w75,w81],[20,1,15,32,4,10,12,2,19,11,35,6,14,13,175,187]),([w20,w41,w49,w60,w75,w81],[3,8,7,2,1,6,9,4,5,10,11,15,20,30,13,24,23,231,372,397]),([0x2a2a0a0a2a2a0a0a,w49,w63,w69,w75,w81],[20,10,15,9,32,16,4,28,11,2,6,19,26,13,176,179,171]),([0xa8a88888a8a88888,w49,w63,w69,w75,w81],[6,4,26,5,20,8,10,7,16,13,32,17,15,211,218,212])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x24_ok : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := rfl
noncomputable def stop_G6x25 : List StP := [([w16,w49,w63,w69,w75,w81],[5,4,20,10,8,1,2,12,9,6,19,13,14,7,11,16,32,22,17,15,202,203,200,201]),([w0,w41,w49,w57,w63,w69,w75],[3,22,1,45,42,18,34,2,28,39,7,88,4,50,5,65,12,318,319,179,233,0]),([w16,w49,w63,w72,w75,w81],[3,1,8,2,21,25,10,18,9,33,49,11,17,15,7,5,36,175,176,201]),([w40,w49,w63,w72,w75,w81],[3,8,10,2,1,21,18,9,33,45,23,15,13,75,5,93,78,36,231,371]),([w16,w20,w49,w63,w75,w81],[3,1,8,2,10,4,9,6,12,5,13,11,20,17,15,30,14,7,24,175,176,201]),([w21,w49,w56,w63,w75,w81],[20,50,15,32,4,9,19,18,47,11,12,6,25,187,175,408]),([w16,w49,w63,w71,w75,w81],[10,4,20,33,17,14,2,7,106,18,25,11,9,22,187,200,201,206])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x25_ok : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := rfl
noncomputable def stop_G6x26 : List StP := [([w20,w41,w57,w63,w75,w81],[8,3,7,5,2,1,30,10,9,6,22,15,65,13,14,20,313,312,231,0]),([w41,w49,w63,0xfcfc000000000000,w65,w69],[21,30,166,19,4,10,7,2,11,6,31,208,231]),([w41,w49,w63,0xffcc3300ffcc3300,w75,w81],[10,2,8,7,5,12,4,20,25,33,18,17,15,32,172,175,220]),([w41,w50,w63,w72,w75,w81],[3,29,10,2,1,21,33,18,7,49,36,14,61,13,23,231,211]),([w16,w49,w61,w63,w69,w75],[3,1,2,17,5,4,6,14,7,11,12,19,9,37,25,175,187,215]),([w40,w49,w61,w63,w69,w75],[3,8,5,2,1,6,42,7,4,9,45,23,37,26,231,316,215,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x26_ok : K true stop_T stop_t 5 stop_D5 stop_G6x26 = true := rfl
noncomputable def stop_G6x27 : List StP := [([w41,w49,0xe0e0c0c0e0e0c0c0,w69,w75,w81],[9,32,46,6,26,19,23,10,8,2,16,7,11,17,13,211,179,315,189]),([w41,w49,w63,0xfcfcfcfc0000fcfc,w69,w75],[3,8,29,16,4,10,2,31,6,9,11,27,22,14,1,60,231,360]),([w41,w49,w63,0xf0f0fcfc0000cccc,w69,w75],[2,8,124,7,4,3,12,9,25,16,62,6,17,248,368])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x27_ok : K true stop_T stop_t 5 stop_D5 stop_G6x27 = true := rfl
noncomputable def stop_G6x28 : List StP := [([w34,w41,w49,w62,w69,w75],[14,40,18,1,27,19,9,8,3,34,6,41,26,216,282,281,0]),([w10,w41,w49,w62,w69,w75],[11,5,1,34,22,19,6,27,41,21,9,3,7,29,26,231,282,311,281,0]),([0x0000aaaaf0f0fafa,w41,w49,w63,w69,w75],[8,5,2,39,11,1,12,6,19,21,4,35,34,231]),([w18,w41,w49,w62,w69,w75],[3,7,8,1,27,4,5,19,34,11,35,29,26,231,179]),([w20,w41,w49,w62,w63,w75],[3,8,1,2,27,6,9,4,5,14,11,22,21,24,7,231,281,225,0]),([w0,w41,w49,w60,w69,w75],[3,8,5,38,4,37,2,6,1,23,22,11,7,19,34,63,26,231,414])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x28_ok : K true stop_T stop_t 5 stop_D5 stop_G6x28 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BL stop_G6x2)) (BN (BL stop_G6x3) (BN (BL stop_G6x4) (BL stop_G6x5)))) (BN (BL stop_G6x6) (BL stop_G6x7))) (BN (BN (BL stop_G6x8) (BN (BL stop_G6x9) (BN (BL stop_G6x10) (BL stop_G6x11)))) (BN (BL stop_G6x12) (BL stop_G6x13)))) (BN (BN (BN (BL stop_G6x14) (BL stop_G6x15)) (BN (BN (BL stop_G6x16) (BL stop_G6x17)) (BN (BL stop_G6x18) (BN (BL stop_G6x19) (BL stop_G6x20))))) (BN (BN (BL stop_G6x21) (BN (BL stop_G6x22) (BL stop_G6x23))) (BN (BN (BL stop_G6x24) (BL stop_G6x25)) (BN (BL stop_G6x26) (BN (BL stop_G6x27) (BL stop_G6x28)))))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LL stop_B stop_W stop_I5 stop_G6x2_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x3_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok)))) (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LL stop_B stop_W stop_I5 stop_G6x7_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x8_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x9_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x10_ok) (LL stop_B stop_W stop_I5 stop_G6x11_ok)))) (LN (LL stop_B stop_W stop_I5 stop_G6x12_ok) (LL stop_B stop_W stop_I5 stop_G6x13_ok)))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x14_ok) (LL stop_B stop_W stop_I5 stop_G6x15_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x16_ok) (LL stop_B stop_W stop_I5 stop_G6x17_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x18_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x19_ok) (LL stop_B stop_W stop_I5 stop_G6x20_ok))))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x21_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x22_ok) (LL stop_B stop_W stop_I5 stop_G6x23_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x24_ok) (LL stop_B stop_W stop_I5 stop_G6x25_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x26_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x27_ok) (LL stop_B stop_W stop_I5 stop_G6x28_ok)))))))
noncomputable def stop_G7x0 : List StP := [([w32,w41,w49,w61,w63,w69,w75],[52,1,8,9,5,4,21,25,7,62,23,16,6,3,12,37,231,213,169,228,229,0]),([w0,w32,w41,w49,w63,w69,w75],[11,5,1,21,12,18,39,16,63,52,4,23,17,7,6,3,34,232,233,234,235,175,209,236,206]),([w15,w41,w49,w61,w63,w69,w75],[1,2,8,7,9,5,62,3,16,6,25,4,14,12,59,61,37,248,251,168,0]),([w0,w15,w41,w49,w63,w69,w75],[1,2,8,37,5,39,12,16,3,17,7,6,4,14,59,34,63,248,232,252]),([w34,w41,w49,w61,w69,w75],[5,8,1,34,12,9,7,6,3,19,41,25,213,268,216,256,273,277,208,190,0]),([w34,w41,w49,w61,w63,w69,w75],[1,14,2,16,62,12,4,7,3,55,46,34,6,25,248,208,190]),([w0,w34,w41,w49,w63,w69,w75],[1,14,2,16,22,12,3,6,4,37,76,34,46,248,208,268]),([w10,w41,w49,w61,w69,w75],[5,8,1,34,9,7,12,16,6,41,17,3,37,25,213,305,190,303,301,175,216,296,0]),([w38,w41,w49,w61,w63,w69,w75],[42,45,18,9,61,3,1,7,6,4,2,37,26,187,218,213,248,228,229,0]),([w0,w38,w41,w49,w63,w69,w75],[42,45,18,39,29,3,1,6,34,2,7,28,4,63,26,206,218,233,248,234,235,0]),([w2,w41,w49,w61,w63,w69,w75],[16,9,2,6,14,8,1,3,7,23,4,21,100,37,296,231,327,0]),([w0,w2,w41,w49,w63,w69,w75],[34,16,2,6,29,8,1,21,4,7,28,3,23,100,63,328,231,331,0]),([w41,w42,w49,w61,w63,w69,w75],[21,1,62,2,5,19,4,23,11,12,6,9,29,7,56,39,25,208,175,213,228,229,218,0]),([w0,w41,w42,w49,w63,w69,w75],[4,22,1,12,3,2,6,5,19,39,28,11,9,37,208,190,233,234,235,175,218,0]),([w18,w41,w49,w61,w63,w69,w75],[21,62,1,2,5,19,4,12,11,6,29,9,7,44,37,25,208,175]),([w0,w18,w41,w49,w63,w69,w75],[4,22,1,12,2,3,5,19,6,11,7,29,39,34,147,208,175]),([w41,w49,w61,w63,w72,w75],[4,1,25,7,62,3,33,2,9,24,11,18,43,5,37,222,248,228,231,226,234,0]),([w0,w41,w49,w63,w72,w75],[3,1,4,8,12,24,43,39,2,34,37,17,18,7,21,5,234,248,221,231,222,235,0]),([w20,w41,w49,w61,w63,w75],[3,1,4,18,12,7,9,61,8,2,5,14,30,24,87,37,25,226,248,229,231,222,235,0]),([w0,w20,w41,w49,w63,w75],[3,4,1,12,5,14,8,2,37,34,22,39,30,7,24,235,248,225,231,226,234,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w41,w49,w63,w65,w69,w81],[5,3,1,8,2,4,6,12,10,38,35,13,20,32,69,15,190,187,211,254,218,175,355,0]),([0x3333303033333030,w41,w49,w63,w69,w75,w81],[4,9,12,6,20,8,13,5,10,22,2,19,11,32,15,211,186,190,171,170,345,188]),([w41,w49,w52,w63,w69,w75,w81],[12,3,17,13,20,10,7,6,16,11,2,5,110,9,15,231,211,190,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w41,w49,w63,w65,w69,w75,w81],[10,20,38,15,32,4,11,2,35,6,14,1,231,187,167,188,0]),([w6,w41,w49,w63,w69,w81],[1,3,53,8,18,14,2,4,48,10,12,6,11,31,190,186,361,211,360,175,357,0]),([w21,w41,w45,w49,w63,w75,w81],[10,2,17,5,19,25,12,67,4,30,1,54,172,187,175,395,184,0]),([w22,w41,w45,w49,w63,w69,w81],[10,2,17,6,3,1,4,9,5,26,19,12,54,25,50,53,187,172,175,167]),([w41,w45,w49,w63,w69,w73,w75],[21,10,64,9,2,5,19,4,7,11,6,12,16,1,54,27,208,176,239,237,238,212,0]),([w14,w41,w49,w69,w75,w81],[4,20,10,44,8,9,18,1,2,16,48,6,13,186,190,211,417,415,416,175,398,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w41,w45,w49,w63,w69,w78,w81],[10,2,8,3,12,9,25,1,54,109,6,26,15,50,4,20,13,5,97,172,186,175,0]),([w1,w41,w45,w49,w63,w69,w75],[4,7,17,9,3,2,6,5,19,27,10,11,12,31,208,186,240,242,243,176,212,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w15,w32,w49,w63,w69,w75,w81],[7,23,52,8,9,3,5,13,4,12,16,47,6,21,46,17,15,90,59,20,32,172,175,176,167]),([0x8080808080808080,w41,w49,w63,w69,w75,w81],[1,52,3,8,4,29,12,19,23,11,17,14,7,10,9,2,16,6,175,189,184,185,182,186,187,179,0]),([w29,w41,w49,w63,w69,w75,w81],[20,13,29,15,4,52,12,19,11,17,9,7,2,16,99,6,175,179,189]),([w32,w41,w49,w63,0xff88ff88ff88ff88,w75,w81],[1,52,8,9,23,4,5,10,21,2,7,15,13,133,32,175,176,192,193,194,195]),([0x7700770077007700,w32,w41,w49,w63,w75,w81],[1,52,8,7,21,5,10,4,12,6,16,15,23,13,9,3,32,175,176,199,192,193,197,198]),([w32,w34,w49,w63,w69,w75,w81],[52,23,10,40,3,13,5,15,4,46,21,16,6,14,55,20,68,7,29,12,32,58,175,212,190,214,0]),([w32,w38,w49,w63,w69,w75,w81],[7,52,8,3,1,4,5,21,16,6,9,46,47,15,13,59,50,20,88,23,32,26,176,218,186]),([w32,w41,w49,w63,w72,w75,w81],[1,52,8,9,25,4,10,21,33,18,7,23,15,3,5,78,36,175,176,192,196,199,221,222]),([w20,w32,w41,w49,w63,w75,w81],[1,52,8,7,21,10,4,12,5,6,15,23,13,33,9,3,30,175,176,199,193,192,225,226]),([0x2020202020202020,w41,w49,w63,w69,w75,w81],[12,6,40,19,7,10,29,4,14,9,3,16,17,13,179,211,171,186,187,183,189]),([w41,w49,0xd0d0d0d0d0d0d0d0,w63,w69,w75,w81],[13,19,15,2,12,5,17,4,9,41,16,7,36,6,218,179,172,189,0]),([w10,w15,w49,w63,w69,w75,w81],[11,5,3,1,18,10,4,6,20,21,12,16,32,15,13,105,55,46,68,41,29,58,175,212,247,0]),([w2,w15,w49,w63,w69,w75,w81],[11,7,5,3,18,1,4,16,6,9,20,21,32,47,15,13,59,46,50,14,73,26,176,218,0]),([w15,w41,w49,w63,w72,w75,w81],[1,8,2,7,36,25,3,15,4,24,33,126,10,20,5,248,211,249]),([w15,w20,w41,w49,w63,w75,w81],[1,8,2,7,9,10,13,3,17,15,4,14,33,5,59,20,248,211,249]),([w41,w49,w55,w63,w69,w75,w81],[8,1,6,3,14,10,7,13,20,12,68,5,72,81,9,15,211,256,231,187,188,244,190,212,186,167,0]),([w26,w41,w49,w63,w69,w75,w81],[3,10,2,8,23,9,13,14,6,4,11,20,15,5,12,81,176,175,261,184,185,191,188,262,0]),([w2,w34,w49,w63,w69,w75,w81],[11,5,3,1,2,6,10,4,21,14,16,20,40,15,13,55,46,23,7,91,32,58,28,26,231,171,190,266,0]),([w34,w41,w42,w49,w69,w75,w81],[2,23,9,10,5,19,36,17,13,58,6,41,72,3,55,46,44,12,208,172,170]),([w11,w34,w41,w49,w69,w75,w81],[14,2,10,23,6,40,110,58,13,7,3,55,5,41,9,36,12,232,249,268]),([w34,w41,w49,w63,w72,w75,w81],[1,8,2,24,10,25,3,18,43,7,55,20,5,49,15,248,270,231,272,221,0]),([w20,w34,w41,w49,w63,w75,w81],[1,5,8,2,40,30,10,3,12,6,13,24,15,7,55,20,275,231,274,192,211,225,172,0]),([w41,w49,w51,w63,w69,w75,w81],[12,3,11,13,20,15,10,7,19,2,18,5,85,9,231,211,183,0]),([w41,w44,w49,w63,w69,w75,w81],[10,2,8,1,9,12,4,19,21,6,11,15,13,105,152,176,190,182,184,185,188,167,283,0]),([w10,w38,w49,w63,w69,w75,w81],[11,5,3,10,2,42,6,4,1,21,20,45,15,13,55,46,41,91,29,32,58,28,26,231,186,171,295,0]),([w10,w41,w42,w49,w69,w75,w81],[2,23,19,9,10,11,12,5,36,58,17,6,3,7,41,44,16,13,227,172,182,208,296,297,0]),([w10,w41,w49,w63,w72,w75,w81],[11,1,33,2,25,18,10,15,49,4,21,3,43,5,231,192,299,221,222,300,0]),([w10,w20,w41,w49,w63,w75,w81],[11,1,5,15,10,2,6,12,21,4,14,13,3,24,30,231,298,199,225,226,302,0]),([w38,w41,w49,w63,w72,w75,w81],[7,8,2,24,3,1,36,75,18,43,13,23,10,50,20,5,49,28,15,249,323,231,222,221,0]),([w20,w38,w41,w49,w63,w75,w81],[8,7,2,5,3,1,10,30,22,15,13,24,4,23,14,50,20,28,249,322,231,226,225,0]),([w2,w41,w49,w63,w72,w75,w81],[11,9,33,2,18,1,49,15,10,4,21,7,13,3,5,231,329,192,221,222]),([w2,w20,w41,w49,w63,w75,w81],[11,9,5,15,1,2,6,10,14,21,4,7,30,13,3,24,231,330,199,225,226]),([w42,w49,w54,w63,w69,w75,w81],[20,28,2,4,22,5,19,9,12,11,36,6,13,68,55,56,176,179,182,336,334,0]),([w17,w49,w63,w69,w75,w81],[5,4,20,10,8,1,2,9,12,19,6,16,13,172,179,180,173,176,171,177,178,0]),([w17,w41,w49,w63,w69,w75,w81],[19,8,1,10,9,2,12,29,6,22,15,13,3,32,172,212,218]),([w17,w42,w49,w63,w69,w75,w81],[28,2,22,5,19,4,9,36,6,3,12,29,10,56,13,172,179,176,170,177,178,0]),([w18,w41,w42,w49,w69,w75,w81],[2,28,3,8,4,12,10,35,5,19,11,17,6,56,44,16,175,189,179,167]),([w18,w41,w49,w63,w69,w75,w81],[3,8,1,2,4,12,6,10,5,35,22,19,16,9,17,344,190,341,183,181,187,186,342,343]),([w41,w42,w49,w63,w70,w75,w81],[23,2,4,3,22,13,5,9,16,18,36,17,43,102,56,172,179,176,338,0]),([w23,w41,w42,w49,w63,w75,w81],[23,2,22,4,3,24,36,9,67,29,7,56,13,172,179,176,338,184,0]),([w41,w42,w49,w67,w69,w75,w81],[2,1,8,3,9,10,35,36,56,6,72,15,13,4,20,5,12,115,172,176,190,0]),([w41,w42,w49,w63,w72,w75,w81],[3,1,2,8,21,25,9,18,33,49,36,11,23,15,43,7,108,5,175,176,172,339,192,221,222,0]),([w20,w41,w42,w49,w63,w75,w81],[3,1,2,8,36,9,6,15,5,28,13,24,20,29,7,56,32,175,172,176,338,199,225,226,0]),([w36,w49,w63,w69,w75,w81],[5,3,8,1,2,4,6,12,7,16,14,40,10,13,190,212,260,211,351,257,175,0]),([w36,w41,w49,w63,w69,w75,w81],[14,7,1,8,2,16,6,10,15,13,3,12,32,35,248,212]),([w41,w49,w63,w67,w72,w75,w81],[8,1,4,2,10,7,25,15,43,21,108,24,29,9,248,211,231,222,221,192,0]),([w20,w41,w49,w63,w67,w75,w81],[8,3,1,7,29,30,15,10,20,13,70,43,56,5,9,231,275,226,225,199,0]),([0xa2a2a2a2a2a2a2a2,w41,w49,w63,w69,w75,w81],[14,8,1,10,9,2,16,12,6,22,15,13,4,32,172,212,190]),([w41,w42,w49,w63,w69,w75,w81],[23,4,20,2,22,32,9,12,6,19,13,11,16,17,7,36,179,190,182,181,184,185,186,187,340,0]),([w11,w18,w41,w49,w69,w75,w81],[4,20,1,8,6,35,10,12,13,2,5,29,44,11,66,17,15,175,211,176,0]),([w11,w41,w49,w63,w72,w75,w81],[1,2,8,25,4,9,3,36,43,18,21,22,15,24,7,66,29,172,176,219,364,221,222,365,0]),([w11,w20,w41,w49,w63,w75,w81],[1,2,8,4,36,20,9,12,29,6,22,15,13,5,7,43,44,30,172,176,223,363,225,226,0]),([0x8a8a8a8a8a8a8a8a,w41,w49,w63,w69,w75,w81],[11,19,7,52,23,13,29,6,10,4,21,15,3,12,32,35,212,175,184,185,187,188]),([w18,w41,w49,w63,w72,w75,w81],[3,8,12,21,10,7,18,2,25,43,9,1,33,11,66,5,15,231,211]),([w18,w20,w41,w49,w63,w75,w81],[3,8,12,13,6,2,7,10,11,20,29,9,24,15,5,44,231,211]),([w16,w45,w49,w63,w69,w75,w81],[10,2,17,5,19,4,12,25,6,3,16,1,9,54,172,187,175,170,200,201,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w3,w41,w49,w59,w63,w69,w81],[3,8,53,18,1,4,7,2,12,30,25,6,26,13,131,11,20,47,15,5,28,57,48,35,366,175,212,265]),([0x00000000f0f00000,w41,w49,w59,w63,w69,w75],[3,8,5,38,4,2,6,11,1,14,7,39,27,57,26,231,179,167,187,0]),([w41,w49,w59,w63,w69,w73,w75],[3,8,5,38,2,6,4,7,11,14,1,9,28,35,57,31,231,187,212,167,188,0]),([w1,w41,w49,w59,w63,w69,w75],[3,8,5,38,4,2,6,7,11,1,14,31,9,27,35,125,231,187,188,167,212,0]),([w12,w41,w49,w63,w69,w73,w75],[3,5,8,2,16,7,6,64,4,28,14,11,12,9,1,35,51,27,231,332,239,212,237,238,188,0]),([w1,w12,w41,w49,w63,w69,w75],[3,5,8,16,4,7,17,18,14,11,6,28,31,27,35,82,231,187,212,240,431,167,242,243,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w41,0xc0c00000c0c00000,w49,w63,w69,w75,w81],[2,13,22,14,12,16,4,7,3,9,17,6,38,10,28,47,179,172,184,185,187,170,0]),([w41,w45,w49,w59,w63,w69,w81],[2,3,1,47,4,5,12,25,6,26,19,35,14,53,57,101,48,296,175,265,190]),([w41,w47,w49,w63,w69,w75,w81],[3,1,2,8,10,9,4,6,29,12,11,20,15,13,14,61,175,186,184,185,170,171,191,188,384,0]),([w13,w41,w49,w63,w69,w75],[3,4,5,7,8,9,27,18,16,17,2,1,251,296,325,231,390,188,167,208,0]),([w5,w41,w49,w63,w69,w75],[3,4,5,8,1,12,2,34,6,14,16,39,89,17,7,227,318,308,393,394,167,188,208,236,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w24,w41,w49,w63,w69,w75,w81],[7,16,2,20,4,14,22,6,11,9,1,28,47,208,176,296,0]),([w19,w41,w49,w63,w69,w75,w81],[20,13,29,15,4,2,12,19,11,17,6,7,10,16,175,179,189,0]),([w4,w41,w45,w49,w63,w69,w81],[2,3,8,5,10,48,12,25,1,14,6,26,19,15,28,7,4,20,13,32,248,186,246,0]),([w41,w49,0xf0f03030f0f03030,w63,w69,w75,w81],[20,13,38,15,4,12,2,5,11,17,6,19,7,9,47,179,175,167,188,186]),([w3,w22,w41,w49,w63,w69,w81],[4,9,6,26,20,8,12,10,23,13,25,5,16,53,74,15,211,172,175,0]),([w22,w41,w49,w63,w69,w73,w75],[21,64,7,2,5,19,4,9,10,11,6,16,12,1,53,31,208,176]),([w1,w22,w41,w49,w63,w69,w75],[4,17,7,9,2,3,5,19,6,11,1,16,27,10,31,128,208,176]),([0x0c0ccccc0c0ccccc,w41,w49,w63,w69,w75,w81],[1,7,2,8,4,20,9,12,38,30,47,6,13,15,5,172,175,176,191,184,185,188])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w41,w49,w63,w64,w69,w81],[5,8,2,10,1,12,6,16,4,3,35,17,13,265,190,187,294,212,292,293,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w41,w49,0xf0f0000000000000,w59,w63,w69,w75],[3,8,5,30,2,6,4,19,7,11,1,9,28,35,57,231,187,179,188,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w33,w41,w49,w63,w69,w75,w81],[18,10,11,19,1,32,3,35,26,6,4,9,23,2,46,50,16,13,218,187,211,184,181,185,265,179,212,0]),([0x5f5f00005f5f0000,w41,w49,w63,w69,w75,w81],[7,14,2,16,6,4,10,1,23,91,25,208,248,212,190]),([0x5050f0f05050f0f0,w41,w49,w63,w69,w75,w81],[29,22,2,28,19,3,9,99,6,4,7,41,46,50,16,26,13,249,179,218,186]),([w41,w49,w59,w63,w72,w75,w81],[3,8,33,21,7,1,2,18,43,49,47,13,11,5,9,28,57,15,231,378,271,222,221,0]),([0x0a0aaaaa0a0aaaaa,w41,w49,w63,w69,w75,w81],[14,11,10,7,2,16,6,13,3,26,227,231,265,211,419,184,188]),([0xaaaaa0a0aaaaa0a0,w41,w49,w63,w69,w75,w81],[1,8,2,5,10,9,14,6,19,15,13,12,32,248,186,171]),([w39,w41,w49,w63,w69,w75,w81],[19,10,8,1,2,9,32,6,15,13,23,26,249,218,186,246]),([w41,w49,w59,w63,w69,w75,w81],[4,38,69,2,20,14,13,7,11,6,28,47,179,186,378,265,181,211,190,377,187,167,188]),([w4,w41,w49,w61,w63,w69,w75],[3,5,8,2,1,6,14,4,16,22,11,7,28,9,39,51,26,231,179,213,218,188,167,228,229,425,0]),([w35,w41,w49,w63,w69,w75,w81],[14,2,13,10,7,12,16,15,17,3,6,227,248,212])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w12,w34,w41,w49,w69,w75,w81],[14,51,17,15,10,16,2,6,25,9,3,58,1,4,12,32,248,212,268,279]),([w41,w49,0xf0f05050f0f05050,w63,w69,w75,w81],[20,29,28,15,4,2,19,11,6,7,16,9,47,26,13,231,179,265,167,188]),([w12,w41,w42,w49,w69,w75,w81],[28,2,3,17,9,5,7,4,6,11,77,16,36,20,35,48,15,10,1,19,44,47,32,175,176,227,218,0]),([w4,w41,w49,w63,w72,w75,w81],[3,8,24,21,10,1,2,18,9,33,13,7,22,28,5,49,51,15,231,385,249,221,222,192,0]),([w12,w41,w49,w63,w72,w75,w81],[3,8,24,21,7,28,2,18,25,33,47,9,17,1,43,5,49,51,15,231,388,248,221,222,192,0]),([w4,w20,w41,w49,w63,w75,w81],[3,8,5,2,36,1,6,14,9,30,13,22,7,28,24,15,20,51,231,401,249,225,226,199,0]),([w12,w20,w41,w49,w63,w75,w81],[17,3,5,12,7,30,15,20,47,25,9,1,70,24,51,231,275,225,226,199,0]),([w41,w49,w59,w61,w63,w69,w75],[3,8,5,38,2,6,4,11,1,14,7,9,28,37,57,26,231,179,187,167,188,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w41,w49,w63,w72,w75,w78,w81],[8,4,7,2,3,36,1,33,18,21,15,13,30,93,24,78,12,249,231,375,222,221,192,0]),([w20,w41,w49,w63,w75,w78,w81],[8,3,7,2,4,1,10,15,13,33,30,20,54,5,12,249,211,231,226,225,199,0]),([w41,w49,w60,w69,w75,w81],[5,3,7,8,2,4,6,1,9,19,10,20,38,32,69,15,13,23,26,186,211,179,314,212,176,373,0]),([w41,w49,w63,0xfcfcccccfcfccccc,w69,w75,w81],[8,3,6,10,7,38,1,2,4,20,30,13,80,5,101,9,12,15,211,366,263,349,188,171,170,186,190,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w31,w41,w49,w63,w69,w75,w81],[99,4,20,16,18,17,14,1,9,52,12,10,11,22,6,42,23,2,13,187,181,184,185,204,190,179,206,0]),([w30,w41,w49,w63,w69,w75,w81],[10,20,16,15,4,52,9,14,11,22,1,23,2,6,187,176,206,0]),([0x2222000022220000,w41,w49,w63,w69,w75,w81],[9,6,45,14,23,16,13,4,42,12,3,10,22,211,187,171,190,179,205,206]),([w25,w41,w49,w63,w69,w75,w81],[3,1,2,8,9,10,4,6,12,42,13,11,20,15,5,118,175,176,320,184,185,179,188,321,0]),([w41,w45,w49,w63,w72,w75,w81],[3,10,2,8,21,7,12,18,24,25,11,15,33,1,5,93,49,36,176,175,172,369,192,221,222,0]),([w20,w22,w41,w49,w63,w75,w81],[3,8,9,1,6,2,10,11,23,20,13,24,15,30,12,5,74,231,211]),([w16,w41,w49,w63,w69,w75,w81],[1,10,14,8,2,7,12,16,6,13,17,15,3,9,32,172,218,212]),([w40,w41,w49,w63,w69,w75,w81],[42,23,10,8,32,15,7,2,6,13,3,9,26,249,218]),([0xaaaa2222aaaa2222,w41,w49,w63,w69,w75,w81],[1,42,8,10,2,32,7,12,6,13,17,15,4,9,172,218,186]),([w41,w45,w49,w63,w69,w75,w81],[10,4,20,32,17,2,9,12,6,19,14,11,22,1,25,187,186,204,181,184,185,190,179,409,0]),([0x8888aaaa8888aaaa,w41,w49,w63,w69,w75,w81],[11,19,7,52,23,10,32,6,4,21,15,13,3,9,16,26,218,176,179,184,185,188]),([w41,w49,w63,w69,w74,w75],[5,4,34,8,35,3,2,16,6,23,12,14,11,39,1,232,259,208,333,391,392,167,188,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w45,w49,w56,w63,w69,w75,w81],[10,2,20,4,17,5,19,12,9,11,25,6,88,50,54,175,187,204,407,405,0]),([w41,w45,w49,w63,w71,w75,w81],[10,2,17,5,19,4,12,18,25,3,7,33,106,54,172,187,175,395,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_G7x15 : List StP := [([w1,w41,w49,w63,w72,w75],[3,7,4,8,24,43,2,31,27,10,22,18,9,1,21,5,249,242,221,231,222,243,0]),([w1,w20,w41,w49,w63,w75],[3,4,7,9,5,2,31,27,8,14,17,10,30,18,1,24,243,249,225,231,226,242,0]),([w41,w45,w49,w61,w63,w69,w75],[21,61,62,12,2,7,19,6,4,9,25,11,16,1,54,37,208,175,296,228,229,213,190,0]),([w0,w3,w41,w49,w63,w69,w75],[3,4,2,8,16,25,12,39,63,22,30,17,7,6,5,1,53,248,411,236,234,235,0]),([w0,w22,w41,w49,w63,w69,w75],[3,8,2,39,4,5,6,19,1,34,11,7,28,16,12,53,63,231,206])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
noncomputable def stop_G7x16 : List StP := [([w32,w41,w49,w63,w69,w73,w75],[7,52,23,4,12,21,9,5,10,16,6,3,14,90,31,227,176,237,238]),([w41,w49,0xdddd0000dddd0000,w63,w69,w75,w81],[10,14,15,2,16,9,22,4,12,73,1,25,6,212,187,172,206,0]),([w15,w41,w49,w63,w69,w73,w75],[2,12,10,1,9,5,16,6,4,14,3,59,31,249,227]),([w34,w41,w49,w63,w69,w73,w75],[14,40,2,23,10,6,12,3,19,64,4,1,58,31,232,212,239,179,176,237,238,268,0]),([w10,w41,w49,w63,w69,w73,w75],[11,5,1,2,10,6,19,64,12,4,21,3,29,58,31,231,305,239,237,238,186,0]),([w41,w49,w57,w63,w69,w75,w81],[8,9,3,6,1,10,42,23,20,13,88,5,65,118,12,15,211,306,231,179,188,245,186,218,190,167,0]),([w38,w41,w49,w63,w69,w73,w75],[7,42,2,5,22,10,6,4,9,23,3,46,50,1,31,249,208]),([w41,w49,0xcccceeeecccceeee,w63,w69,w75,w81],[4,6,9,17,20,14,1,19,10,12,22,13,296,211,186,179,190,328]),([w41,w42,w49,w63,w69,w73,w75],[2,23,3,4,12,9,36,6,5,19,29,7,56,31,227,176,237,238,239,0]),([w41,w49,w63,w67,w69,w73,w75],[3,8,29,10,2,1,6,35,4,38,11,12,14,56,5,9,31,231,191,239,212,238,237,186,0]),([w11,w41,w49,w63,w69,w73,w75],[3,1,2,4,12,9,36,6,29,38,5,7,44,31,232,176,237,238,348,0]),([w18,w41,w49,w63,w69,w73,w75],[3,8,2,12,1,6,4,5,19,10,11,29,9,7,44,31,231,179]),([w41,w49,w63,w72,w73,w75],[4,10,1,78,64,3,12,24,2,22,43,7,21,5,31,222,249,237,231,226,242,0]),([w20,w41,w49,w63,w73,w75],[3,7,4,18,1,12,9,30,8,5,10,2,14,24,96,31,226,249,238,231,222,243,0]),([w41,0xc0c0f0f0c0c0f0f0,w49,w63,w69,w75,w81],[2,14,23,3,22,4,16,6,9,36,7,26,13,227,176,170,184,185,0]),([w41,w49,w62,w63,w69,w75],[5,4,8,1,27,3,14,9,2,6,16,22,26,21,11,7,231,227,281,389,282,188,167,208,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
noncomputable def stop_G7x17 : List StP := [([w41,w49,w63,w64,w69,w75,w81],[20,16,10,7,15,14,4,2,11,6,1,208,231,167,188,0]),([w41,w49,w63,0xf3f30000f3f30000,w69,w75,w81],[7,20,38,4,2,14,22,6,11,1,9,47,28,13,208,176,190,207,188]),([w41,w49,w63,w72,w75,w79,w81],[8,4,28,2,10,33,25,3,49,9,18,21,5,57,7,15,1,248,380,220,222,221]),([w20,w41,w49,w63,w75,w79,w81],[5,3,8,36,6,2,4,9,28,25,30,24,15,10,20,57,7,1,275,224,226,225,380,181,211]),([w0,w41,w49,w59,w63,w69,w75],[3,8,5,38,4,2,6,1,11,7,14,37,39,28,148,26,231,179,188,167,421,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
noncomputable def stop_G7x18 : List StP := [([w41,w49,w63,w69,w76,w81],[5,8,2,1,10,48,6,4,19,12,13,246,186,190,290,285,287,289,0]),([w41,0xccccc0c0ccccc0c0,w49,w63,w69,w75,w81],[10,28,2,3,8,4,9,5,6,12,19,11,20,15,25,32,57,181,186,190,170,184,185,171,188,167,0]),([w41,w43,w49,w63,w69,w75,w81],[28,2,7,8,4,20,9,16,6,47,15,25,12,165,172,190,176,184,185,207,188,404,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x18_ok : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
noncomputable def stop_G7x19 : List StP := [([w34,w41,w49,w59,w69,w75,w81],[18,14,40,7,10,38,1,2,58,6,4,35,92,51,13,208,212,265,176,172,268,0]),([w10,w41,w49,w59,w69,w75,w81],[11,5,1,2,6,19,10,15,7,4,21,47,38,13,3,9,35,32,58,51,26,231,265,305,186]),([w41,w42,w49,w59,w69,w75,w81],[2,3,7,13,4,5,9,16,36,6,35,26,44,57,80,28,227,176,186,0]),([w11,w41,w49,w59,w69,w75,w81],[3,8,44,18,7,4,1,2,9,38,36,6,35,47,11,20,15,13,5,10,57,85,149,28,26,366,176,212,218,367]),([w20,w41,w49,w59,w63,w75,w81],[3,8,5,30,18,7,1,2,11,15,20,47,13,24,14,9,28,57,231,377,276,226,225,0]),([w39,w49,w63,w69,w75,w81],[5,3,8,10,9,2,6,4,1,19,11,28,13,186,179,424,217,383,381,171,306,246,0]),([w0,w4,w41,w49,w63,w69,w75],[3,5,8,2,4,1,14,22,6,34,16,11,9,37,28,39,89,82,26,231,428,233,167,218,234,235,427,0]),([w35,w49,w63,w69,w75,w81],[5,3,8,1,2,4,6,12,10,19,35,11,13,190,187,429,210,171,256,386,387,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x19_ok : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
noncomputable def stop_G7x20 : List StP := [([w1,w32,w41,w49,w63,w69,w75],[7,52,8,21,5,31,4,9,16,17,6,22,1,3,10,27,29,60,176,240,209,242,243,227,241,189,186,212,0]),([w1,w15,w41,w49,w63,w69,w75],[2,7,8,31,27,9,3,5,16,17,6,22,4,14,59,29,60,249,212,227]),([w1,w34,w41,w49,w63,w69,w75],[14,40,18,27,16,60,10,3,6,2,1,4,58,189,212,240,249,242,243,0]),([w1,w10,w41,w49,w63,w69,w75],[11,5,2,10,17,31,6,19,21,4,27,1,3,29,58,60,231,304,240,242,243,186,0]),([w1,w38,w41,w49,w63,w69,w75],[7,42,2,5,9,17,3,6,1,4,27,10,46,31,249,208,240]),([w1,w41,w42,w49,w63,w69,w75],[2,3,4,27,60,36,9,5,16,6,1,29,7,56,297,176,242,243,240,186,0]),([w1,w41,w49,w63,w67,w69,w75],[3,8,2,31,4,29,7,6,38,10,11,1,14,27,56,5,9,35,60,231,362,240,212,243,242,186,0]),([w1,w11,w41,w49,w63,w69,w75],[3,4,2,8,29,36,9,27,60,38,17,6,22,1,5,7,44,249,350,241,242,243,0]),([w1,w18,w41,w49,w63,w69,w75],[3,8,2,27,4,5,16,6,7,11,60,1,29,9,19,44,231,189,0]),([w3,w41,w49,w61,w63,w69,w75],[4,8,2,3,9,7,12,25,16,30,6,17,5,1,53,37,248,368,230,228,229,0]),([w22,w41,w49,w61,w63,w69,w75],[3,9,2,7,6,4,5,1,19,16,12,53,37,231,296,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x20_ok : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
noncomputable def stop_G7x21 : List StP := [([w38,w41,w45,w49,w63,w69,w81],[2,10,9,1,5,19,6,12,8,25,26,73,65,3,50,46,53,208,172,170]),([w41,w48,w49,w63,w69,w75,w81],[1,2,8,10,4,9,14,6,21,19,15,13,59,12,81,175,204,186,184,185,188,167,0]),([w2,w41,w45,w49,w63,w69,w81],[10,32,15,18,9,1,73,12,2,19,14,25,26,22,3,23,158,53,28,6,296,172,208,204,328]),([0x3030000030300000,w41,w49,w63,w69,w75,w81],[4,6,69,10,16,14,20,11,1,7,23,38,9,12,2,13,187,211,179,171,170]),([w20,w41,w45,w49,w63,w75,w81],[3,7,2,8,10,25,6,4,5,12,15,24,9,20,30,1,54,32,176,175,172,395,199,225,226,0]),([w16,w49,w63,w69,w75,w81],[5,4,20,10,8,1,2,12,9,19,6,14,13,172,187,203,174,175,171,200,201,0]),([w40,w49,w63,w69,w75,w81],[5,3,7,8,2,4,6,9,42,10,1,45,23,13,186,218,319,211,371,316,176,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x21_ok : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
noncomputable def stop_G7x22 : List StP := [([w41,w49,0xcfcf0000cfcf0000,w63,w69,w75,w81],[10,2,16,17,4,20,14,12,25,6,1,35,296,175,170,184,185,0]),([w0,w41,w45,w49,w63,w69,w75],[2,34,3,4,5,25,12,6,19,63,29,7,16,1,54,328,175,234,235,233,0]),([w41,w49,w60,w63,w69,w75,w81],[23,20,38,15,32,4,11,2,26,6,19,7,13,231,179,349,188,0]),([w41,w49,w50,w63,w69,w75,w81],[9,3,22,1,20,10,6,29,11,23,2,13,5,134,12,15,231,211,186,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x22_ok : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
noncomputable def stop_G7x23 : List StP := [([w3,w38,w41,w49,w63,w69,w81],[7,42,45,1,18,74,6,9,26,13,12,25,10,15,23,3,50,5,73,248,212]),([w3,w41,w49,w63,w72,w75,w81],[7,2,8,4,36,3,12,25,33,18,21,17,15,24,1,30,86,78,172,175,220,376,221,222,0]),([w22,w41,w49,w63,w72,w75,w81],[3,8,9,21,1,18,10,2,23,13,33,12,24,11,5,86,15,231,211]),([w3,w20,w41,w49,w63,w75,w81],[7,2,8,4,20,25,9,12,30,6,17,15,10,5,1,33,74,172,175,224,399,225,226,400,0]),([w22,w41,w49,w63,w69,w75,w81],[4,9,17,2,10,20,32,1,6,19,14,11,22,12,13,187,186,396,205,190,179,370,410]),([w41,w49,w61,w63,w69,w75,w78],[3,8,16,2,7,1,6,30,4,11,23,42,9,54,5,37,26,12,231,207,213,216,218,190,229,228,0]),([w0,w41,w49,w63,w69,w75,w78],[3,8,2,34,4,16,1,6,23,30,11,63,7,42,54,5,26,12,231,418,233,218,190,235,234,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x23_ok : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BL stop_G7x2)) (BN (BL stop_G7x3) (BN (BL stop_G7x4) (BL [])))) (BL stop_G7x5)) (BN (BL stop_G7x6) (BL stop_G7x7))) (BN (BN (BN (BN (BL stop_G7x8) (BN (BL stop_G7x9) (BL stop_G7x10))) (BL stop_G7x11)) (BN (BN (BL stop_G7x12) (BN (BL stop_G7x13) (BL stop_G7x14))) (BN (BL stop_G7x15) (BN (BL []) (BL stop_G7x16))))) (BN (BN (BL stop_G7x17) (BN (BL stop_G7x18) (BL stop_G7x19))) (BN (BN (BN (BL []) (BL stop_G7x20)) (BL stop_G7x21)) (BN (BL stop_G7x22) (BL stop_G7x23))))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LL stop_B stop_W stop_I6 stop_G7x2_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x3_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) levelEmpty))) (LL stop_B stop_W stop_I6 stop_G7x5_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x6_ok) (LL stop_B stop_W stop_I6 stop_G7x7_ok))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x8_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x9_ok) (LL stop_B stop_W stop_I6 stop_G7x10_ok))) (LL stop_B stop_W stop_I6 stop_G7x11_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x12_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x13_ok) (LL stop_B stop_W stop_I6 stop_G7x14_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x15_ok) (LN levelEmpty (LL stop_B stop_W stop_I6 stop_G7x16_ok))))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x17_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x18_ok) (LL stop_B stop_W stop_I6 stop_G7x19_ok))) (LN (LN (LN levelEmpty (LL stop_B stop_W stop_I6 stop_G7x20_ok)) (LL stop_B stop_W stop_I6 stop_G7x21_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x22_ok) (LL stop_B stop_W stop_I6 stop_G7x23_ok))))))
noncomputable def stop_G8x0 : List StP := [([w41,w49,w61,w63,w69,w75],[5,4,8,1,25,3,2,7,9,6,19,12,16,17,37,167,190,213,229,228,188,0]),([w0,w41,w49,w63,w69,w75],[3,4,5,8,1,12,2,34,63,14,16,6,39,17,7,188,233,190,235,234,167,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w32,w41,w49,w63,w69,w75,w81],[9,8,1,18,7,5,52,16,4,23,17,10,29,3,21,67,13,170,175,209,196,193,169,176,190,186,185,184,227,0]),([w15,w41,w49,w63,w69,w75,w81],[7,8,1,2,12,9,5,6,3,16,11,10,17,4,13,170,227,252,211,218,250,172,190,185,186,167,0]),([w34,w41,w49,w63,w69,w75,w81],[5,8,1,2,12,10,6,14,40,16,17,3,13,170,208,278,270,269,190,268,256,186,212,0]),([w10,w41,w49,w63,w69,w75,w81],[19,11,1,2,32,10,12,15,13,21,16,3,190,170,231,299,305,298,304,186,188,167,0]),([w38,w41,w49,w63,w69,w75,w81],[5,7,8,2,9,1,42,6,45,10,3,13,170,208,324,218,323,322,186,306,190,167,0]),([w2,w41,w49,w63,w69,w75,w81],[14,7,11,2,16,4,1,6,9,22,10,3,13,186,170,331,227,218,329,330,167,190,188,0]),([w41,w42,w49,w63,w69,w75,w81],[3,8,1,2,4,6,9,12,16,36,32,23,19,17,7,56,13,208,172,340,190,338,339,170,176,186,167,184,185,0]),([w41,w49,w63,w67,w69,w75,w81],[8,3,1,29,2,4,6,12,10,38,35,17,56,5,9,13,190,362,211,244,191,353,175,218,170,185,186,167,188,0]),([w11,w41,w49,w63,w69,w75,w81],[3,1,8,18,29,4,12,9,2,38,6,14,36,5,7,44,13,190,172,350,176,349,363,364,170,184,185,186,188,167,218,0]),([w18,w41,w49,w63,w69,w75,w81],[3,8,1,2,4,12,6,10,35,16,32,13,22,20,17,15,9,44,208,175,183,211,190,343,185,186,167,188,227,0]),([w41,w49,w63,w72,w75,w81],[4,10,1,25,2,33,8,9,49,3,18,7,43,22,21,5,17,184,221,192,222,185,0]),([w20,w41,w49,w63,w75,w81],[3,7,1,18,4,12,8,5,30,10,2,9,24,22,17,67,13,185,225,199,226,184,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w41,w45,w49,w63,w69,w75,w81],[3,10,8,2,9,12,6,4,14,25,32,7,19,22,1,54,208,172,186,409,395,369,170,175,190,167,184,185,0]),([w41,w49,w63,w69,w75,w78,w81],[8,3,7,16,2,4,30,6,1,10,9,22,23,54,5,12,13,186,211,245,418,375,207,176,212,170,190,185,167,188,0]),([w41,w49,w59,w63,w69,w75,w81],[5,4,20,8,2,38,7,69,6,13,26,57,47,227,366,265,420,378,377,186,190,167,187,188,0]),([w4,w41,w49,w63,w69,w75,w81],[29,22,3,18,10,9,4,2,13,19,6,26,7,51,186,179,428,246,190,212,385,401,167,170,188,0]),([w12,w41,w49,w63,w69,w75,w81],[16,17,3,18,28,4,32,7,12,2,6,1,51,47,25,190,187,431,264,186,388,402,167,218,170,188,0]),([w41,w49,w63,w69,w73,w75],[5,4,10,8,3,2,1,9,12,6,19,30,7,22,31,167,239,186,238,237,188,0]),([w1,w41,w49,w63,w69,w75],[3,4,5,7,8,9,16,31,27,2,17,14,10,22,18,1,188,240,242,243,186,167,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w3,w41,w49,w63,w69,w75,w81],[3,7,8,18,16,4,30,10,12,2,22,42,5,1,53,25,67,186,172,411,376,399,368,175,170,190,184,185,188,167,212,0]),([w22,w41,w49,w63,w69,w75,w81],[3,7,8,2,9,5,1,6,4,19,23,17,10,14,26,12,53,13,231,208,410,205,186,211,370,190,185,167,0]),([w41,w49,w63,w69,w75,w79,w81],[5,3,8,2,6,4,10,9,28,19,12,57,7,1,25,190,186,422,279,423,218,380,379,167,188,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BL stop_G8x0) (BN (BL []) (BN (BL stop_G8x1) (BL [])))) (BL [])) (BL [])) (BN (BL stop_G8x2) (BL stop_G8x3)))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LN levelEmpty (LN (LL stop_B stop_W stop_I7 stop_G8x1_ok) levelEmpty))) levelEmpty) levelEmpty) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) (LL stop_B stop_W stop_I7 stop_G8x3_ok)))
noncomputable def stop_G9x0 : List StP := [([w41,w49,w63,w69,w75,w81],[5,4,20,10,8,1,2,9,12,6,19,14,7,16,22,17,13,188,170,167,185,184,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_D9 : BTree StP := (BL stop_G9x0)
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_G9x0_ok)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (17573318167504156612 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xf3e0f7c41300f7c4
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
    let r0 : Row := ⟨2, by decide⟩
    let r1 : Row := ⟨3, by decide⟩
    let r2 : Row := ⟨7, by decide⟩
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

def witness : Circuit := ⟨[⟨.or, [1,3]⟩,⟨.and, [2,5]⟩,⟨.and, [0,2]⟩,⟨.or, [8,1]⟩,⟨.not, [2]⟩,⟨.and, [0,10]⟩,⟨.or, [11,4]⟩,⟨.and, [9,12]⟩,⟨.not, [13]⟩,⟨.and, [14,6]⟩,⟨.and, [13,7]⟩,⟨.or, [15,16]⟩], 17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_129701__k12

theorem PEqualNP.Outside.V_meta_129701__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17573318167504156612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17573318167504156612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129701__k12.LB.upper, PEqualNP.Outside.V_meta_129701__k12.LB.lower⟩

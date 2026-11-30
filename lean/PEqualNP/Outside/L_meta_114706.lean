import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114706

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
    rw [cost,if_pos c]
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
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKF u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem levelLeafChunks {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (cs : List (List StP))
    (h : ∀ c ∈ cs, levelOKP u T t k next c = true) :
    LevelNT u T (k+1) (.leaf cs.flatten) := by
  intro _ p hp
  obtain ⟨c, hc, hp⟩ := List.mem_flatten.mp hp
  exact stStep hB ht hI (stOKF_sound (List.all_eq_true.mp (h c hc) p hp))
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


abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xcccccccccccccccccccccccccccccccc
def w2:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xffffffffffffffff0000000000000000
def w7:=0xffffccccffffccccffffccccffffcccc
def w8:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w9:=0xaaaa0000aaaa0000aaaa0000aaaa
def w10:=0xf0f0f0f000000000f0f0f0f00000000
def w11:=0x33333333000000003333333300000000
def w12:=0xaaaaaaaa00000000aaaaaaaa00000000
def w13:=0xf0f0f0f0f0f0f0f0000000000000000
def w14:=0x33333333333333330000000000000000
def w15:=0xaaaaaaaaaaaaaaaa0000000000000000
def w16:=0xaaaaaaaa00000000aaaaaaaa
def w17:=0xf0f00000f0f00000f0f00000f0f0000
def w18:=0x33330000333300003333000033330000
def w19:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w20:=0xcfcfcfcfcccccccccfcfcfcfcccccccc
def w21:=0xcfcfcfcfcfcfcfcfcccccccccccccccc
def w22:=0xeeeeeeeecccccccceeeeeeeecccccccc
def w23:=0xeeeeeeeeeeeeeeeecccccccccccccccc
def w24:=0xf3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0
def w25:=0xf3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0
def w26:=0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def w27:=0xfafafafafafafafaf0f0f0f0f0f0f0f0
def w28:=0xffffffffccccccccffffffffcccccccc
def w29:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w30:=0xaaaaaaaaaaaaaaaa
def w31:=0xffffffffffffffffcccccccccccccccc
def w32:=0xfffffffffffffffff0f0f0f0f0f0f0f0
def w33:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w34:=0x33333030333330303333303033333030
def w35:=0x8888888888888888aaaaaaaaaaaaaaaa
def w36:=0x88888888aaaaaaaa88888888aaaaaaaa
def w37:=0xa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa
def w38:=0xa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa
def w39:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w40:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w41:=0xcccceeeecccceeeecccceeeecccceeee
def w42:=0xcf00cf00cc00cc00cf00cf00cc00cc00
def w43:=0xcf00cf00cf00cf00cc00cc00cc00cc00
def w44:=0xee00ee00cc00cc00ee00ee00cc00cc00
def w45:=0xee00ee00ee00ee00cc00cc00cc00cc00
def w46:=0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w47:=0xf300f300f000f000f300f300f000f000
def w48:=0xf300f300f300f300f000f000f000f000
def w49:=0xfa00fa00f000f000fa00fa00f000f000
def w50:=0xfa00fa00fa00fa00f000f000f000f000
def w51:=0x55005f0055005f0055005f0055005f00
def w52:=0x55007700550077005500770055007700
def w53:=0x5f005f00550055005f005f0055005500
def w54:=0x5f005f005f005f005500550055005500
def w55:=0x77007700550055007700770055005500
def w56:=0x77007700770077005500550055005500
def w57:=0xcc00cf00cc00cf00cc00cf00cc00cf00
def w58:=0xcc00ee00cc00ee00cc00ee00cc00ee00
def w59:=0xf000f300f000f300f000f300f000f300
def w60:=0xf000fa00f000fa00f000fa00f000fa00
def w61:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w62:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w63:=0xffccffccffccffccffccffccffccffcc
def w64:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w65:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w66:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w67:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w68:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w69:=0xf000f000f000f000f000f000f000f00
def w70:=0x22222222222222222222222222222222
def w71:=0x30303030303030303030303030303030
def w72:=0x32323232323232323232323232323232
def w73:=0x33003300330033003300330033003300
def w74:=0x44444444444444444444444444444444
def w75:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w76:=0x50505050505050505050505050505050
def w77:=0x5f005f005f005f005f005f005f005f00
def w78:=0x70707070707070707070707070707070
def w79:=0x77007700770077007700770077007700
def w80:=0x88888888888888888888888888888888
def w81:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w82:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w83:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w84:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w85:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w86:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w87:=0xecececececececececececececececec
def w88:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w89:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w90:=0xf000f000f000f000f000f000f000f000
def w91:=0xf300f300f300f300f300f300f300f300
def w92:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w93:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w94:=0xfafafafafafafafafafafafafafafafa
def w95:=0xa0a00000a0a00000a0a00000a0a
def w96:=0x2222000022220000222200002222
def w97:=0xcccc0000cccc0000cccc0000cccc
def w98:=0xeeee0000eeee0000eeee0000eeee
def w99:=0xf0f00000f0f00000f0f00000f0f0
def w100:=0xfafa0000fafa0000fafa0000fafa
def w101:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w102:=0xee00ee00ee00ee00ee00ee00ee00ee
def w103:=0xf000f000f000f000f000f000f000f0
def w104:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w105:=0x3030303000000000303030300000000
def w106:=0x3030303030303030000000000000000
def w107:=0xa0a0a0a000000000a0a0a0a00000000
def w108:=0xa0a0a0a0a0a0a0a0000000000000000
def w109:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w110:=0xf0f0f0f00000000ffffffff00000000
def w111:=0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
def w112:=0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c
def w113:=0xf0f0f0fffffffff0000000000000000
def w114:=0x22222222000000002222222200000000
def w115:=0x22222222222222220000000000000000
def w116:=0x33223322332233223322332233223322
def w117:=0x3333333300000000ffffffff00000000
def w118:=0x33333333303030303333333330303030
def w119:=0x33333333333333333030303030303030
def w120:=0x33333333ffffffff0000000000000000
def w121:=0x3f3f3f3f000000003f3f3f3f00000000
def w122:=0x3f3f3f3f3f3f3f3f0000000000000000
def w123:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w124:=0x50f050f050f050f050f050f050f050f0
def w125:=0x55005500550055005500550055005500
def w126:=0x55555555000000005555555500000000
def w127:=0x55555555555555550000000000000000
def w128:=0x5f5f5f5f000000005f5f5f5f00000000
def w129:=0x5f5f5f5f5f5f5f5f0000000000000000
def w130:=0x77777777000000007777777700000000
def w131:=0x77777777777777770000000000000000
def w132:=0x8888aaaa8888aaaa8888aaaa8888aaaa
def w133:=0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w134:=0xaaaaaaaa00000000ffffffff00000000
def w135:=0xaaaaaaaa88888888aaaaaaaa88888888
def w136:=0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w137:=0xaaaaaaaaaaaaaaaa8888888888888888
def w138:=0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
def w139:=0xaaaaaaaaffffffff0000000000000000
def w140:=0xafafafaf00000000afafafaf00000000
def w141:=0xafafafafafafafaf0000000000000000
def w142:=0xbbbbbbbb00000000bbbbbbbb00000000
def w143:=0xbbbbbbbbbbbbbbbb0000000000000000
def w144:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w145:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w146:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w147:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w148:=0xcccccccc00000000cccccccc00000000
def w149:=0xcccccccccccccccc0000000000000000
def w150:=0xcccccccccccccccceeeeeeeeeeeeeeee
def w151:=0xcccccccceeeeeeeecccccccceeeeeeee
def w152:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w153:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w154:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w155:=0xcfcfcfcf00000000cfcfcfcf00000000
def w156:=0xcfcfcfcfcfcfcfcf0000000000000000
def w157:=0xeecceecceecceecceecceecceecceecc
def w158:=0xeeeecccceeeecccceeeecccceeeecccc
def w159:=0xeeeeeeee00000000eeeeeeee00000000
def w160:=0xeeeeeeeeeeeeeeee0000000000000000
def w161:=0xf030f030f030f030f030f030f030f030
def w162:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w163:=0xf0f0f0f000000000f0f0f0f000000000
def w164:=0xf0f0f0f0f0f0f0f00000000000000000
def w165:=0xf0f0f0f0f0f0f0f0fafafafafafafafa
def w166:=0xf0f0f0f0fafafafaf0f0f0f0fafafafa
def w167:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w168:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w169:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w170:=0xf3f3f3f300000000f3f3f3f300000000
def w171:=0xf3f3f3f3f3f3f3f30000000000000000
def w172:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w173:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w174:=0xfafafafa00000000fafafafa00000000
def w175:=0xfafafafafafafafa0000000000000000
def w176:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w177:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w178:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w179:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w180:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w181:=0xffff0c0cffff0c0cffff0c0cffff0c0c
def w182:=0xffff0f0f00000000ffff0f0f00000000
def w183:=0xffff0f0fffff0f0f0000000000000000
def w184:=0xffff3030ffff3030ffff3030ffff3030
def w185:=0xffff333300000000ffff333300000000
def w186:=0xffff3333ffff33330000000000000000
def w187:=0xffff4444ffff4444ffff4444ffff4444
def w188:=0xffff5050ffff5050ffff5050ffff5050
def w189:=0xffff5555ffff0000ffff5555ffff0000
def w190:=0xffff5555ffff5555ffff0000ffff0000
def w191:=0xffff8888ffff8888ffff8888ffff8888
def w192:=0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w193:=0xffffaaaa00000000ffffaaaa00000000
def w194:=0xffffaaaaffffaaaa0000000000000000
def w195:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w196:=0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w197:=0xffffccccffff0000ffffccccffff0000
def w198:=0xffffccccffffccccffff0000ffff0000
def w199:=0xfffff0f0ffff0000fffff0f0ffff0000
def w200:=0xfffff0f0fffff0f0ffff0000ffff0000
def w201:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def s1_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,6,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (5,4)) (RL (6,2))) (RL (3,2))) (RN (RN (RL (6,4)) (RL (5,1))) (RL (3,1)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D2 : BTree StP := BL []
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := levelEmpty
noncomputable def s1_G3x0:=[([w0,w1,w2],[1,3,2,4,5,6])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s2_B s1_B s1_L rfl,by simp⟩
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s2_t : Tabs := (1,0,s2_C.map (mkCut true s2_Z),RE,RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D3 : BTree StP := BL []
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := levelEmpty
noncomputable def s2_G4x0:=[([w0,w1,w2,w3],[1])]
noncomputable def s2_D4:=(BL s2_G4x0)
theorem s2_C4x0 : K true s2_T s2_t 3 s2_D3 s2_G4x0 = true := rfl
theorem s2_I4 : LevelNT true s2_T 4 s2_D4 := (LL s2_B s2_W s2_I3 s2_C4x0)
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchT s2_B s2_I4 5 (rfl)
def s3_T : Nat := 0xeaeaeae8eaeaeae8eaeaeae8eaeaeae8
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s3_B s2_B s2_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s3_t : Tabs := (1,0,s3_C.map (mkCut true s3_Z),RE,RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D4 : BTree StP := BL []
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := levelEmpty
noncomputable def s3_G5x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s3_D5:=(BL s3_G5x0)
theorem s3_C5x0 : K true s3_T s3_t 4 s3_D4 s3_G5x0 = true := rfl
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := (LL s3_B s3_W s3_I4 s3_C5x0)
theorem s3_L : LowN true s3_R s3_T 6 := lowSearchT s3_B s3_I5 48 (rfl)
def s4_T : Nat := 0xeae8e8e8eae8e8e8eae8e8e8eae8e8e8
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,17,25),(4,9,25)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s4_B s2_B s2_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s4_t : Tabs := (1,0,s4_C.map (mkCut true s4_Z),RE,RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D4 : BTree StP := BL []
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := levelEmpty
noncomputable def s4_G5x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s4_D5:=(BL s4_G5x0)
theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 48 (rfl)
def s5_T : Nat := 0xfeeafeeafeeafeeafeeafeeafeeafeea
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s5_B s1_B s1_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s5_t : Tabs := (1,0,s5_C.map (mkCut true s5_Z),RE,RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D3 : BTree StP := BL []
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := levelEmpty
noncomputable def s5_G4x0:=[([w0,w1,w2,w3],[1])]
noncomputable def s5_D4:=(BL s5_G4x0)
theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearchT s5_B s5_I4 5 (rfl)
def s6_T : Nat := 0xa880a880a880a880a880a880a880a880
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s6_B s1_B s1_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s6_t : Tabs := (1,0,s6_C.map (mkCut true s6_Z),RE,RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D3 : BTree StP := BL []
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := levelEmpty
noncomputable def s6_G4x0:=[([w0,w1,w2,w3],[1])]
noncomputable def s6_D4:=(BL s6_G4x0)
theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
theorem s6_L : LowN true s6_R s6_T 5 := lowSearchT s6_B s6_I4 5 (rfl)
def s7_T : Nat := 0xeaeaeae8eae8e8e8eaeaeae8eae8e8e8
def s7_R : List Nat := [0,1,2,3,4,5]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,17,25),(4,9,25),(5,9,41)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,1,2,4,5]),(0xffffffff00000000ffffffff,6,[0,1,2,3,4]),(0xffffffff00000000ffffffff00000000,6,[0,1,2,3,4]),(0x22222222222222222222222222222222,5,[2,3,4,5]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[1,3,4,5]),(0xffff0000ffff0000ffff0000ffff,6,[0,1,2,3,5]),(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3,5]),(0x3030303030303030303030303030303,5,[0,3,4,5])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s7_B s3_B s3_L rfl,mkSlice (w:=0) s7_B s4_B s4_L rfl,mkSlice (w:=0) s7_B s4_B s4_L rfl,mkSlice (w:=32) s7_B s3_B s3_L rfl,mkSlice (w:=1) s7_B s5_B s5_L rfl,mkSlice (w:=1) s7_B s5_B s5_L rfl,mkSlice (w:=0) s7_B s4_B s4_L rfl,mkSlice (w:=16) s7_B s3_B s3_L rfl,mkSlice (w:=0) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (3,[(2,0,3)]))) (RL (2,[(1,2,3)]))) (RN (RN (RL (0,[])) (RL (0,[(0,0,4)]))) (RL (0,[(3,2,3)])))) (RN (RN (RN (RL (4,[])) (RL (0,[(2,0,3)]))) (RL (3,[(3,2,3)]))) (RN (RN (RL (1,[(1,1,4)])) (RL (3,[(1,1,3)]))) (RL (3,[(2,0,4)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,0,3)]))) (RL (3,[(1,2,3)]))) (RN (RN (RL (1,[(3,1,3)])) (RL (0,[(2,0,4)]))) (RL (0,[(1,2,4)])))) (RN (RN (RN (RL (2,[])) (RL (1,[(1,1,3)]))) (RL (0,[(1,2,3)]))) (RN (RN (RL (1,[(3,1,4)])) (RL (3,[(3,1,3)]))) (RL (3,[(0,0,3)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(0,0,3)]))) (RL (0,[(1,1,3)]))) (RN (RN (RL (0,[(3,2,4)])) (RL (1,[(2,0,4)]))) (RL (1,[(1,2,4)])))) (RN (RN (RN (RL (3,[])) (RL (2,[(2,0,4)]))) (RL (1,[(1,2,3)]))) (RN (RN (RL (0,[(1,1,4)])) (RL (2,[(3,1,3)]))) (RL (2,[(0,0,3)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (1,[(2,0,3)]))) (RL (2,[(3,2,3)]))) (RN (RN (RL (0,[(3,1,3)])) (RL (2,[(1,1,3)]))) (RL (1,[(3,2,4)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(0,0,4)]))) (RL (1,[(3,2,3)]))) (RN (RL (0,[(3,1,4)])) (RL (2,[(2,0,3)])))))))
def s7_t : Tabs := (47,41,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RN (RN (RL (6,4)) (RL (38,52))) (RL (41,9))) (RN (RN (RL (49,17)) (RL (22,50))) (RL (5,33)))) (RN (RN (RN (RL (5,4)) (RL (38,42))) (RL (25,24))) (RN (RL (37,33)) (RL (3,1))))) (RN (RN (RN (RN (RL (25,17)) (RL (22,52))) (RL (13,9))) (RN (RL (21,17)) (RL (41,40)))) (RN (RN (RN (RL (19,18)) (RL (38,50))) (RL (5,17))) (RN (RL (19,17)) (RL (38,44)))))) (RN (RN (RN (RN (RN (RL (41,33)) (RL (14,44))) (RL (5,9))) (RN (RL (11,10)) (RL (3,17)))) (RN (RN (RN (RL (49,33)) (RL (14,26))) (RL (3,33))) (RN (RL (35,33)) (RL (22,28))))) (RN (RN (RN (RN (RL (6,2)) (RL (22,26))) (RL (3,2))) (RN (RL (25,9)) (RL (49,48)))) (RN (RN (RN (RL (35,34)) (RL (14,42))) (RL (11,9))) (RN (RL (3,9)) (RL (14,28))))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D6 : BTree StP := BL []
theorem s7_I6 : LevelNT true s7_T 6 s7_D6 := levelEmpty
noncomputable def s7_G7x0:=[([w17,w0,w1,w2,w3,w5],[44,1,42,45,5,3,9,19,13,2,66,8,14,7,26,10,16,65,43,47,48]),([w0,w1,w2,w64,w4,w5],[45,44,50,1,5,6,9,36,37,7,15,12,8,14,17,58,60,49,42,43]),([w0,w1,w2,w3,w4,w29],[45,44,47,1,5,3,12,40,41,10,24,2,7,15,6,67,68,48,42,43])]
noncomputable def s7_G7x1:=[([w10,w0,w1,w2,w3,w4],[44,1,48,45,5,2,6,19,11,3,51,7,15,8,22,10,16,69,47,43,42]),([w82,w0,w1,w2,w4,w5],[46,4,44,49,1,12,17,5,6,2,3,7,8,15,14,11,13,9,10,16,18,71,72]),([w65,w0,w1,w2,w4,w5],[46,4,50,44,6,1,9,10,11,15,12,3,2,21,27,14,13,17,73,74,49]),([w0,w1,w2,w3,w4,w28],[46,4,45,47,20,3,12,34,35,19,2,10,7,11,6,5,54,55,48,42,43]),([w69,w0,w1,w2,w4,w5],[44,1,49,45,5,12,17,11,13,6,7,8,15,14,9,10,16,61,62,50,43,42]),([w73,w0,w1,w2,w4,w5],[46,4,49,45,20,12,17,1,21,6,8,15,14,11,13,9,18,87,88,50,43,42]),([w0,w1,w2,w3,w7,w5],[46,4,45,43,20,2,17,32,33,19,3,10,8,13,9,5,80,59,42,48,47])]
noncomputable def s7_G7x2:=[([w0,w1,w2,w63,w4,w5],[46,4,45,50,20,6,9,30,31,11,12,7,8,13,17,5,85,86,49,42,43]),([w19,w0,w1,w2,w3,w5],[46,4,42,44,1,3,9,5,2,76,8,14,13,7,26,23,10,16,18,75,47,48]),([w9,w0,w1,w2,w3,w5],[46,4,44,1,3,2,9,17,19,7,70,78,29,77,79,21,28,16,22,25,42]),([w12,w0,w1,w2,w3,w4],[46,4,48,44,1,2,6,5,3,82,7,15,11,22,25,10,16,18,81,47,43,42]),([w16,w0,w1,w2,w3,w4],[46,4,47,44,1,3,12,8,19,24,2,27,28,15,11,6,83,84,48,43,42]),([w0,w1,w2,w3,w8,w5],[45,44,43,1,5,2,17,38,39,10,24,3,8,14,9,63,64,42,48,47]),([w18,w0,w1,w2,w3,w5],[46,4,42,45,20,3,9,1,21,2,53,8,14,13,23,16,18,52,43,47,48]),([w11,w0,w1,w2,w3,w4],[46,4,48,45,20,2,6,1,27,3,57,7,15,11,25,16,18,56,47,43,42])]
noncomputable def s7_D7:=(BN (BL s7_G7x0) (BN (BL s7_G7x1) (BL s7_G7x2)))
set_option maxHeartbeats 0 in theorem s7_C7x0 : K true s7_T s7_t 6 s7_D6 s7_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s7_C7x1 : K true s7_T s7_t 6 s7_D6 s7_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s7_C7x2 : K true s7_T s7_t 6 s7_D6 s7_G7x2 = true := rfl
theorem s7_I7 : LevelNT true s7_T 7 s7_D7 := (LN (LL s7_B s7_W s7_I6 s7_C7x0) (LN (LL s7_B s7_W s7_I6 s7_C7x1) (LL s7_B s7_W s7_I6 s7_C7x2)))
noncomputable def s7_G8x0:=[([w0,w1,w2,w3,w4,w5],[5,1,4,6,3,8,46,14,2,50,43,13,12,44,49,42,10,7,48,47,16,26,18,23,45,0])]
noncomputable def s7_D8:=(BL s7_G8x0)
theorem s7_C8x0 : K true s7_T s7_t 7 s7_D7 s7_G8x0 = true := rfl
theorem s7_I8 : LevelNT true s7_T 8 s7_D8 := (LL s7_B s7_W s7_I7 s7_C8x0)
theorem s7_L : LowN true s7_R s7_T 9 := lowSearchT s7_B s7_I8 47 (rfl)
def s8_T : Nat := 0xeaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,22,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RN (RL (3,1)) (RL (9,0))) (RL (9,8))) (RN (RN (RL (9,1)) (RL (7,6))) (RL (7,1)))) (RN (RN (RN (RL (5,1)) (RL (13,12))) (RL (13,1))) (RN (RL (3,2)) (RL (3,6))))) (RN (RN (RN (RN (RL (14,12)) (RL (5,0))) (RL (5,6))) (RN (RN (RL (14,6)) (RL (11,10))) (RL (3,10)))) (RN (RN (RN (RL (5,4)) (RL (3,0))) (RL (11,1))) (RN (RL (14,10)) (RL (9,10)))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w0,w1,w2,w179],[2,1,7,8,9,15,5,3]),([w0,w87,w2,w3],[2,1,7,5,6,10]),([w0,w1,w2,w177],[4,7,1,2,5,6]),([w0,w152,w2,w3],[2,1,4,9,5,6])]
noncomputable def s8_G3x1:=[([w78,w0,w1,w3],[7,1,2,3,6,5,4]),([w0,w1,w92,w3],[4,2,9,3,5,6,10,1]),([w104,w0,w1,w2],[9,2,1,4,5,6]),([w75,w0,w2,w3],[4,1,2,9,3,6,5]),([w0,w61,w62,w3],[4,5,6,9,10,2,13])]
noncomputable def s8_G3x2:=[([w0,w1,w2,w178],[4,2,9,3,8,10,5,1]),([w123,w0,w2,w3],[4,1,2,9,3,6,5]),([w0,w84,w2,w63],[4,3,8,7,16,2,12]),([w0,w157,w2,w3],[4,16,1,2,3,8]),([w0,w147,w2,w3],[4,1,2,9,3,8]),([w0,w1,w2,w91],[4,1,2,9,3,6,5]),([w0,w144,w2,w3],[4,1,2,9,3,6,5]),([w68,w0,w1,w3],[4,2,1,3,5,6,7]),([w0,w1,w172,w3],[4,6,7,1,2,14,3,5])]
noncomputable def s8_G3x3:=[([w0,w1,w168,w3],[4,1,2,3,9,7,6,5]),([w0,w1,w86,w3],[7,1,3,8,9,6,5]),([w72,w0,w2,w3],[2,1,4,5,6,7]),([w124,w0,w1,w3],[7,1,2,3,6,5,4]),([w116,w0,w2,w3],[2,1,7,3,8,9]),([w0,w153,w2,w3],[4,9,1,2,3,8]),([w0,w1,w2,w93],[4,5,6,7,1,2])]
noncomputable def s8_G3x4:=[([w0,w1,w2,w176],[4,7,3,8,2,5,1]),([w0,w1,w167,w3],[4,3,2,9,5,6,7,1]),([w0,w83,w2,w3],[4,1,2,9,3,6,5]),([w0,w1,w161,w3],[4,1,2,9,3,8])]
noncomputable def s8_G3x5:=[([w0,w1,w162,w3],[2,1,7,3,8,9]),([w0,w1,w90,w64],[4,1,2,7,19,11]),([w0,w145,w1,w3],[7,1,8,3,9,6,5]),([w79,w0,w1,w2],[4,1,2,9,3,6,5]),([w77,w0,w1,w2],[4,1,2,9,3,6,5]),([w109,w0,w1,w3],[4,3,1,2,5,6,7]),([w0,w1,w85,w2],[4,1,9,6,8,3,7,2]),([w0,w146,w2,w3],[4,1,2,9,3,8]),([w0,w1,w88,w2],[4,5,6,7,1,8,3]),([w102,w0,w1,w2],[9,2,1,5,6,3,8])]
noncomputable def s8_D3:=(BN (BL s8_G3x0) (BN (BN (BL s8_G3x1) (BN (BL s8_G3x2) (BL s8_G3x3))) (BN (BL s8_G3x4) (BL s8_G3x5))))
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C3x1 : K true s8_T s8_t 2 s8_D2 s8_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C3x2 : K true s8_T s8_t 2 s8_D2 s8_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C3x3 : K true s8_T s8_t 2 s8_D2 s8_G3x3 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C3x4 : K true s8_T s8_t 2 s8_D2 s8_G3x4 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C3x5 : K true s8_T s8_t 2 s8_D2 s8_G3x5 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LN (LL s8_B s8_W s8_I2 s8_C3x0) (LN (LN (LL s8_B s8_W s8_I2 s8_C3x1) (LN (LL s8_B s8_W s8_I2 s8_C3x2) (LL s8_B s8_W s8_I2 s8_C3x3))) (LN (LL s8_B s8_W s8_I2 s8_C3x4) (LL s8_B s8_W s8_I2 s8_C3x5))))
noncomputable def s8_G4x0:=[([w0,w1,w2,w3,w64],[4,1,2,7,9,8,6,3,5,0]),([w0,w1,w2,w62,w3],[4,5,6,7,9,2,8,1,3,0]),([w81,w0,w1,w2,w3],[2,5,1,6,4,3,7,15,8,0]),([w66,w0,w1,w2,w3],[2,1,6,5,7,3,8,4,18]),([w71,w0,w1,w2,w3],[7,5,4,6,2,3,1,8,13,0]),([w103,w0,w1,w2,w3],[7,2,4,1,9,3,6,5,8,11,0])]
noncomputable def s8_G4x1:=[([w80,w0,w1,w2,w3],[3,5,8,6,7,1,10,2,4,0]),([w0,w1,w89,w2,w3],[3,5,8,6,10,7,1,4,2,0]),([w70,w0,w1,w2,w3],[8,3,6,5,4,1,2,7,20]),([w74,w0,w1,w2,w3],[3,8,5,6,7,2,4,1,20]),([w0,w1,w90,w2,w3],[4,1,2,19,7,8,6,5,3,0]),([w82,w0,w1,w2,w3],[2,3,1,8,9,5,7,14,6,0]),([w65,w0,w1,w2,w3],[2,1,8,3,4,5,6,9,17]),([w0,w84,w1,w2,w3],[4,22,3,8,2,6,5,1,0]),([w101,w0,w1,w2,w3],[4,3,7,8,9,1,6,2,5,12,0])]
noncomputable def s8_G4x2:=[([w73,w0,w1,w2,w3],[4,3,9,8,7,2,5,1,6,12,0]),([w125,w0,w1,w2,w3],[1,2,3,8,9,6,4,5,17]),([w0,w1,w2,w94,w3],[1,5,2,6,4,15,3,7,8,0]),([w69,w0,w1,w2,w3],[4,2,9,1,8,5,3,6,11,0])]
noncomputable def s8_G4x3:=[([w0,w61,w1,w2,w3],[4,5,6,21,7,2,8,3,1,0]),([w76,w0,w1,w2,w3],[1,2,5,6,4,8,7,3,18]),([w67,w0,w1,w2,w3],[4,5,7,6,1,8,3,2,13,0]),([w0,w1,w2,w3,w63],[4,3,8,7,9,2,6,1,5,0]),([w0,w1,w2,w3,w180],[2,3,1,8,9,14,5,4,6,0])]
noncomputable def s8_D4:=(BN (BL s8_G4x0) (BN (BN (BL []) (BN (BL s8_G4x1) (BL s8_G4x2))) (BL s8_G4x3)))
set_option maxHeartbeats 0 in theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C4x1 : K true s8_T s8_t 3 s8_D3 s8_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C4x2 : K true s8_T s8_t 3 s8_D3 s8_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C4x3 : K true s8_T s8_t 3 s8_D3 s8_G4x3 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LN (LL s8_B s8_W s8_I3 s8_C4x0) (LN (LN levelEmpty (LN (LL s8_B s8_W s8_I3 s8_C4x1) (LL s8_B s8_W s8_I3 s8_C4x2))) (LL s8_B s8_W s8_I3 s8_C4x3)))
noncomputable def s8_G5x0:=[([w0,w1,w2,w3],[4,2,1,8,3,6,5,7,9,0])]
noncomputable def s8_D5:=(BL s8_G5x0)
theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearchT s8_B s8_I5 5 (rfl)
def s9_T : Nat := 0xeaa8e8a8eaa8e8a8eaa8e8a8eaa8e8a8
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,9,25)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s9_B s8_B s8_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D5 : BTree StP := BL []
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := levelEmpty
noncomputable def s9_G6x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s9_D6:=(BL s9_G6x0)
theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LL s9_B s9_W s9_I5 s9_C6x0)
theorem s9_L : LowN true s9_R s9_T 7 := lowSearchT s9_B s9_I6 48 (rfl)
def s10_T : Nat := 0xeaaaeaa8eaaaeaa8eaaaeaa8eaaaeaa8
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,6,[0,1,2,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s8_B s8_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D5 : BTree StP := BL []
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := levelEmpty
noncomputable def s10_G6x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s10_D6:=(BL s10_G6x0)
theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := rfl
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LL s10_B s10_W s10_I5 s10_C6x0)
theorem s10_L : LowN true s10_R s10_T 7 := lowSearchT s10_B s10_I6 48 (rfl)
def s11_T : Nat := 0xeaaaeaa8eaaae8a8eaaaeaa8eaaae8a8
def s11_R : List Nat := [0,1,2,3,4,5]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,1,17),(5,9,41)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=32) s11_B s10_B s10_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D6 : BTree StP := BL []
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := levelEmpty
noncomputable def s11_G7x0:=[([w0,w1,w2,w3,w4,w5],[1])]
noncomputable def s11_D7:=(BL s11_G7x0)
theorem s11_C7x0 : K true s11_T s11_t 6 s11_D6 s11_G7x0 = true := rfl
theorem s11_I7 : LevelNT true s11_T 7 s11_D7 := (LL s11_B s11_W s11_I6 s11_C7x0)
theorem s11_L : LowN true s11_R s11_T 8 := lowSearchT s11_B s11_I7 47 (rfl)
def s12_T : Nat := 0xeaa8e8a8e8a8e8a8eaa8e8a8e8a8e8a8
def s12_R : List Nat := [0,1,2,3,4,5]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,41,57),(5,25,57)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=32) s12_B s9_B s9_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s12_t : Tabs := (1,0,s12_C.map (mkCut true s12_Z),RE,RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D6 : BTree StP := BL []
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := levelEmpty
noncomputable def s12_G7x0:=[([w0,w1,w2,w3,w4,w5],[1])]
noncomputable def s12_D7:=(BL s12_G7x0)
theorem s12_C7x0 : K true s12_T s12_t 6 s12_D6 s12_G7x0 = true := rfl
theorem s12_I7 : LevelNT true s12_T 7 s12_D7 := (LL s12_B s12_W s12_I6 s12_C7x0)
theorem s12_L : LowN true s12_R s12_T 8 := lowSearchT s12_B s12_I7 47 (rfl)
def s13_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s13_B s1_B s1_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,0,s13_C.map (mkCut true s13_Z),RE,RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D3 : BTree StP := BL []
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := levelEmpty
noncomputable def s13_G4x0:=[([w0,w1,w2,w3],[1])]
noncomputable def s13_D4:=(BL s13_G4x0)
theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
theorem s13_L : LowN true s13_R s13_T 5 := lowSearchT s13_B s13_I4 5 (rfl)
def s14_T : Nat := 0xeaaae8a8eaaae8a8eaaae8a8eaaae8a8
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,1,17)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s13_B s13_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D4 : BTree StP := BL []
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := levelEmpty
noncomputable def s14_G5x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s14_D5:=(BL s14_G5x0)
theorem s14_C5x0 : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_C5x0)
theorem s14_L : LowN true s14_R s14_T 6 := lowSearchT s14_B s14_I5 48 (rfl)
def s15_T : Nat := 0xeaaaeaaaeaaae8a8eaaaeaaaeaaae8a8
def s15_R : List Nat := [0,1,2,3,4,5]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,1,17),(5,1,33)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4,5])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s15_B s3_B s3_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s15_t : Tabs := (1,0,s15_C.map (mkCut true s15_Z),RE,RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D5 : BTree StP := BL []
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := levelEmpty
noncomputable def s15_G6x0:=[([w0,w1,w2,w3,w4,w5],[1])]
noncomputable def s15_D6:=(BL s15_G6x0)
theorem s15_C6x0 : K true s15_T s15_t 5 s15_D5 s15_G6x0 = true := rfl
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := (LL s15_B s15_W s15_I5 s15_C6x0)
theorem s15_L : LowN true s15_R s15_T 7 := lowSearchT s15_B s15_I6 47 (rfl)
def s16_T : Nat := 0xeaaae8a8e8a8e8a8eaaae8a8e8a8e8a8
def s16_R : List Nat := [0,1,2,3,4,5]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,33,49),(5,17,49)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4,5])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s16_B s4_B s4_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s16_t : Tabs := (1,0,s16_C.map (mkCut true s16_Z),RE,RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D5 : BTree StP := BL []
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := levelEmpty
noncomputable def s16_G6x0:=[([w0,w1,w2,w3,w4,w5],[1])]
noncomputable def s16_D6:=(BL s16_G6x0)
theorem s16_C6x0 : K true s16_T s16_t 5 s16_D5 s16_G6x0 = true := rfl
theorem s16_I6 : LevelNT true s16_T 6 s16_D6 := (LL s16_B s16_W s16_I5 s16_C6x0)
theorem s16_L : LowN true s16_R s16_T 7 := lowSearchT s16_B s16_I6 47 (rfl)
def s17_T : Nat := 0xfeeaeeeafeeaeeeafeeaeeeafeeaeeea
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,12,28)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s17_B s5_B s5_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D4 : BTree StP := BL []
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := levelEmpty
noncomputable def s17_G5x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s17_D5:=(BL s17_G5x0)
theorem s17_C5x0 : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := rfl
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_C5x0)
theorem s17_L : LowN true s17_R s17_T 6 := lowSearchT s17_B s17_I5 48 (rfl)
def s18_T : Nat := 0xaaa8a888aaa8a888aaa8a888aaa8a888
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s6_B s6_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D4 : BTree StP := BL []
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := levelEmpty
noncomputable def s18_G5x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s18_D5:=(BL s18_G5x0)
theorem s18_C5x0 : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LL s18_B s18_W s18_I4 s18_C5x0)
theorem s18_L : LowN true s18_R s18_T 6 := lowSearchT s18_B s18_I5 48 (rfl)
def s19_T : Nat := 0xfffefeeefffefeeefffefeeefffefeee
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,4,20)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s19_B s5_B s5_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,0,s19_C.map (mkCut true s19_Z),RE,RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D4 : BTree StP := BL []
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := levelEmpty
noncomputable def s19_G5x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s19_D5:=(BL s19_G5x0)
theorem s19_C5x0 : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := rfl
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LL s19_B s19_W s19_I4 s19_C5x0)
theorem s19_L : LowN true s19_R s19_T 6 := lowSearchT s19_B s19_I5 48 (rfl)
def s20_T : Nat := 0xa8808880a8808880a8808880a8808880
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,13,29)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s20_B s6_B s6_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D4 : BTree StP := BL []
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := levelEmpty
noncomputable def s20_G5x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s20_D5:=(BL s20_G5x0)
theorem s20_C5x0 : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LL s20_B s20_W s20_I4 s20_C5x0)
theorem s20_L : LowN true s20_R s20_T 6 := lowSearchT s20_B s20_I5 48 (rfl)
def s21_T : Nat := 0xfffefeeefefefeeefffefeeefefefeee
def s21_R : List Nat := [0,1,2,3,4,5]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,4,20),(5,24,56)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,2,3,4,5])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s21_B s17_B s17_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s21_t : Tabs := (1,0,s21_C.map (mkCut true s21_Z),RE,RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D5 : BTree StP := BL []
theorem s21_I5 : LevelNT true s21_T 5 s21_D5 := levelEmpty
noncomputable def s21_G6x0:=[([w0,w1,w2,w3,w4,w5],[1])]
noncomputable def s21_D6:=(BL s21_G6x0)
theorem s21_C6x0 : K true s21_T s21_t 5 s21_D5 s21_G6x0 = true := rfl
theorem s21_I6 : LevelNT true s21_T 6 s21_D6 := (LL s21_B s21_W s21_I5 s21_C6x0)
theorem s21_L : LowN true s21_R s21_T 7 := lowSearchT s21_B s21_I6 47 (rfl)
def s22_T : Nat := 0xaaa8a888a8a8a888aaa8a888a8a8a888
def s22_R : List Nat := [0,1,2,3,4,5]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21),(5,25,57)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,2,3,4,5])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s22_B s20_B s20_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D5 : BTree StP := BL []
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := levelEmpty
noncomputable def s22_G6x0:=[([w0,w1,w2,w3,w4,w5],[1])]
noncomputable def s22_D6:=(BL s22_G6x0)
theorem s22_C6x0 : K true s22_T s22_t 5 s22_D5 s22_G6x0 = true := rfl
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := (LL s22_B s22_W s22_I5 s22_C6x0)
theorem s22_L : LowN true s22_R s22_T 7 := lowSearchT s22_B s22_I6 47 (rfl)
def stop_T : Nat := 0xeaaaeaa8eaaae8a8eaaae8a8e8a8e8a8
def stop_R : List Nat := [0,1,2,3,4,5,6]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,33,49),(5,17,49),(6,17,81)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,9,[0,1,2,4,5,6]),(0xffff000000000000ffff00000000,7,[0,1,2,3,6]),(0xffff0000ffff0000000000000000,7,[0,1,2,3,5]),(0xffffffff000000000000000000000000,7,[0,1,2,3,4]),(0xffffffffffffffff0000000000000000,8,[0,1,2,3,4,5]),(0xffffffff00000000ffffffff00000000,8,[0,1,2,3,4,6]),(0xffff0000ffff0000ffff0000ffff,8,[0,1,2,3,5,6]),(0xffff0000ffff0000,6,[0,1,2,3,5]),(0x2020202020202020202020202020202,5,[4,5,6,3]),(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3,5,6]),(0xffff000000000000ffff0000,6,[0,1,2,3,6]),(0xffffffff00000000ffffffff,7,[0,1,2,3,4,6]),(0xffffffffffffffff,7,[0,1,2,3,4,5]),(0x22222222222222222222222222222222,6,[2,4,5,6,3]),(0xffff0000,5,[0,1,2,3]),(0xf000f000f000f000f000f000f000f00,6,[0,1,4,5,6]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,6,[1,2,4,5,6]),(0x33003300330033003300330033003300,6,[0,2,4,5,6]),(0x3030303030303030303030303030303,6,[0,4,5,6,3]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,6,[1,4,5,6,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,2,4,5,6,3]),(0x33333333333333333333333333333333,7,[0,2,4,5,6,3])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) stop_B s7_B s7_L rfl,mkSlice (w:=32) stop_B s9_B s9_L rfl,mkSlice (w:=64) stop_B s9_B s9_L rfl,mkSlice (w:=96) stop_B s10_B s10_L rfl,mkSlice (w:=64) stop_B s11_B s11_L rfl,mkSlice (w:=32) stop_B s11_B s11_L rfl,mkSlice (w:=0) stop_B s12_B s12_L rfl,mkSlice (w:=16) stop_B s14_B s14_L rfl,mkSlice (w:=1) stop_B s13_B s13_L rfl,mkSlice (w:=16) stop_B s15_B s15_L rfl,mkSlice (w:=16) stop_B s14_B s14_L rfl,mkSlice (w:=0) stop_B s16_B s16_L rfl,mkSlice (w:=0) stop_B s16_B s16_L rfl,mkSlice (w:=1) stop_B s17_B s17_L rfl,mkSlice (w:=16) stop_B s13_B s13_L rfl,mkSlice (w:=8) stop_B s18_B s18_L rfl,mkSlice (w:=9) stop_B s19_B s19_L rfl,mkSlice (w:=8) stop_B s18_B s18_L rfl,mkSlice (w:=0) stop_B s20_B s20_L rfl,mkSlice (w:=1) stop_B s17_B s17_L rfl,mkSlice (w:=1) stop_B s21_B s21_L rfl,mkSlice (w:=0) stop_B s22_B s22_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (3,[(1,1,4),(3,5,0)]))) (RL (4,[(1,1,4),(3,2,5),(1,7,1),(0,3,8)]))) (RN (RL (2,[(0,0,2),(3,5,3)])) (RL (0,[(2,0,5),(1,6,2)])))) (RN (RN (RN (RL (3,[(2,0,4)])) (RL (2,[(0,0,4),(2,5,1)]))) (RL (6,[(0,0,1),(3,6,3)]))) (RN (RL (2,[(1,0,1),(0,5,3)])) (RL (0,[(2,0,3),(1,1,4)]))))) (RN (RN (RN (RN (RL (17,[])) (RL (0,[(2,0,3),(3,1,5)]))) (RL (3,[(0,1,2),(1,1,2)]))) (RN (RL (0,[(3,1,4),(1,6,2),(1,2,3)])) (RL (2,[(3,1,4)])))) (RN (RN (RL (0,[(0,0,4),(1,6,1),(1,1,3)])) (RL (0,[(1,2,5)]))) (RN (RL (5,[(1,0,2),(0,6,3)])) (RL (3,[(3,0,2)])))))) (RN (RN (RN (RN (RN (RL (12,[])) (RL (2,[(1,0,1),(0,5,4)]))) (RL (3,[(0,1,2)]))) (RN (RL (2,[(1,0,2)])) (RL (0,[(1,1,5),(2,6,2)])))) (RN (RN (RL (0,[(3,1,4),(3,6,0)])) (RL (0,[(3,2,3)]))) (RN (RL (2,[(3,1,2),(3,5,3)])) (RL (1,[(2,0,2)]))))) (RN (RN (RN (RN (RL (7,[(0,2,3)])) (RL (4,[(0,0,5),(1,6,1),(1,1,4),(0,3,7)]))) (RL (5,[(2,1,2),(3,6,3)]))) (RN (RL (1,[(2,1,2)])) (RL (3,[(0,0,2),(1,5,1)])))) (RN (RN (RL (0,[(3,2,4),(3,6,0)])) (RL (0,[(1,1,4),(0,6,0)]))) (RN (RL (2,[(1,0,1),(2,5,2)])) (RL (3,[(0,0,2),(1,5,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(0,0,4),(1,2,5)]))) (RL (0,[(3,1,3),(3,6,0)]))) (RN (RL (1,[(1,0,2)])) (RL (0,[(1,1,5)])))) (RN (RN (RN (RL (0,[(2,0,3),(1,6,2)])) (RL (0,[(0,0,4),(3,2,3)]))) (RL (2,[(0,0,1),(3,5,2)]))) (RN (RL (2,[(0,0,1)])) (RL (0,[(0,0,4),(2,6,2)]))))) (RN (RN (RN (RN (RL (8,[(0,2,3)])) (RL (0,[(2,0,3),(3,2,5)]))) (RL (0,[(1,1,2)]))) (RN (RL (0,[(0,0,4),(1,6,1)])) (RL (2,[(3,2,4)])))) (RN (RN (RL (2,[(0,0,1),(3,5,3)])) (RL (1,[(1,0,2),(0,5,1)]))) (RN (RL (4,[(3,1,2),(3,6,3)])) (RL (0,[(0,0,3),(1,6,1)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(0,0,5),(3,2,3)]))) (RL (0,[(2,0,5),(1,2,3)]))) (RN (RL (0,[(3,2,4),(1,6,1)])) (RL (5,[(0,0,2),(3,6,3)])))) (RN (RN (RL (0,[(3,1,5),(3,6,0)])) (RL (0,[(1,2,4),(2,6,1)]))) (RN (RL (1,[(2,1,2),(3,5,3)])) (RL (2,[(3,0,2),(3,5,4)]))))) (RN (RN (RN (RN (RL (12,[(3,0,3)])) (RL (1,[(2,0,1)]))) (RL (2,[(0,0,2),(3,5,4)]))) (RN (RL (2,[(0,0,2)])) (RL (3,[(3,0,1)])))) (RN (RN (RL (0,[(1,2,3)])) (RL (2,[(1,0,2),(0,5,1)]))) (RN (RL (0,[(3,1,3),(3,2,4)])) (RL (0,[(2,0,4),(1,1,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (4,[(0,0,2),(3,6,3)]))) (RL (1,[(1,0,2),(2,5,1)]))) (RN (RL (1,[(0,0,2),(3,5,3)])) (RL (0,[(3,1,4),(1,2,5)])))) (RN (RN (RN (RL (20,[])) (RL (0,[(0,0,4),(3,1,3)]))) (RL (0,[(3,1,5),(1,2,4)]))) (RN (RL (1,[(0,0,2)])) (RL (1,[(3,0,2),(3,5,4)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,0,3),(3,2,4)]))) (RL (2,[(0,1,2)]))) (RN (RL (0,[(1,1,3),(3,2,4),(1,7,1)])) (RL (1,[(3,1,4)])))) (RN (RN (RL (0,[(0,0,4)])) (RL (0,[(1,2,5),(2,6,1)]))) (RN (RL (6,[(1,0,2),(0,6,3)])) (RL (3,[(0,0,2),(3,5,1)])))))) (RN (RN (RN (RN (RN (RL (13,[])) (RL (0,[(0,0,5),(3,1,3)]))) (RL (0,[(2,0,5),(1,1,3)]))) (RN (RL (3,[(1,0,2)])) (RL (4,[(0,0,1),(3,6,3)])))) (RN (RN (RL (3,[(1,0,2),(0,5,3)])) (RL (5,[(0,0,1),(3,6,3)]))) (RN (RL (4,[(1,0,1),(0,6,3)])) (RL (3,[(2,0,2)]))))) (RN (RN (RN (RN (RL (10,[(0,1,3)])) (RL (0,[(2,0,2),(2,6,3)]))) (RL (4,[(2,1,2),(3,6,3)]))) (RN (RL (0,[(0,0,5),(1,6,1)])) (RL (1,[(0,0,2),(1,5,1)])))) (RN (RN (RL (0,[(1,2,3),(2,6,1)])) (RL (0,[(1,1,4),(2,6,2)]))) (RN (RL (0,[(1,0,1),(2,6,2)])) (RL (0,[(2,0,4),(1,6,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (1,[(1,0,1),(0,5,4)]))) (RL (0,[(3,1,3)]))) (RN (RL (1,[(1,0,2),(0,5,3)])) (RL (0,[(1,1,5),(1,2,3)])))) (RN (RN (RL (3,[(2,1,2),(3,5,3)])) (RL (0,[(3,2,3),(3,6,0)]))) (RN (RL (1,[(3,1,2),(3,5,3)])) (RL (0,[(2,0,2),(0,6,5)]))))) (RN (RN (RN (RN (RL (8,[(3,0,3)])) (RL (3,[(3,0,1),(1,5,4)]))) (RL (2,[(1,1,2)]))) (RN (RL (3,[(2,1,2)])) (RL (1,[(3,2,4)])))) (RN (RN (RL (0,[(3,2,5),(3,6,0)])) (RL (3,[(1,0,2),(0,5,1)]))) (RN (RL (2,[(1,0,2),(2,5,1)])) (RL (1,[(0,0,2),(3,5,1)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(2,0,5),(1,6,1)]))) (RL (1,[(0,1,2),(1,1,2)]))) (RN (RL (0,[(3,1,5),(1,6,2),(1,2,3)])) (RL (0,[(0,0,3)])))) (RN (RN (RL (0,[(1,1,3),(2,6,2)])) (RL (2,[(0,0,1),(1,5,2)]))) (RN (RL (12,[(0,0,4)])) (RL (1,[(3,0,2)]))))) (RN (RN (RN (RN (RL (11,[(3,0,3)])) (RL (0,[(2,0,1),(0,6,5)]))) (RL (0,[(1,2,4)]))) (RN (RL (2,[(1,0,1)])) (RL (1,[(3,0,1)])))) (RN (RN (RL (0,[(3,1,5)])) (RL (6,[(0,0,1),(3,6,5)]))) (RN (RL (0,[(1,1,3),(1,2,4)])) (RL (0,[(2,0,4),(1,2,3)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (14,[])) (RL (0,[(1,1,3),(3,6,0)]))) (RL (0,[(1,1,3),(1,2,5)]))) (RN (RL (0,[(1,1,3)])) (RL (0,[(3,1,4),(3,2,3)])))) (RN (RN (RN (RL (3,[(0,0,2),(3,5,3)])) (RL (0,[(3,1,4),(0,6,0)]))) (RL (0,[(3,1,5),(3,2,3)]))) (RN (RL (1,[(1,0,1),(0,5,3)])) (RL (0,[(2,0,3),(3,1,4)]))))) (RN (RN (RN (RN (RL (16,[])) (RL (0,[(2,0,3),(1,2,4)]))) (RL (1,[(0,1,2)]))) (RN (RL (0,[(1,1,3),(3,2,5),(1,7,1)])) (RL (0,[(0,0,3),(3,1,5)])))) (RN (RN (RL (0,[(0,0,5),(1,6,1),(1,1,3)])) (RL (0,[(1,2,5),(0,6,0)]))) (RN (RL (4,[(1,0,2),(0,6,3)])) (RL (6,[(0,0,2),(3,6,3)])))))) (RN (RN (RN (RN (RN (RL (18,[])) (RL (3,[(1,0,1),(2,5,4)]))) (RL (0,[(2,0,5)]))) (RN (RL (0,[(3,2,5),(1,6,1)])) (RL (3,[(0,0,1),(1,5,4)])))) (RN (RN (RL (0,[(2,0,3),(1,6,1)])) (RL (0,[(0,0,1),(3,6,2)]))) (RN (RL (6,[(1,0,1),(0,6,3)])) (RL (2,[(2,0,2)]))))) (RN (RN (RN (RN (RL (7,[(0,1,3)])) (RL (7,[(0,0,4),(1,5,1)]))) (RL (2,[(1,0,2),(0,5,4)]))) (RN (RL (0,[(0,0,5),(1,6,2)])) (RL (2,[(0,0,2),(1,5,1)])))) (RN (RN (RL (0,[(3,2,4)])) (RL (0,[(1,1,4),(1,2,3)]))) (RN (RL (1,[(1,0,1),(2,5,2)])) (RL (0,[(2,0,4),(1,6,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(1,0,2),(0,5,4)]))) (RL (0,[(3,1,3),(1,6,2)]))) (RN (RL (2,[(1,0,2),(0,5,3)])) (RL (0,[(1,1,5),(0,6,0)])))) (RN (RN (RL (0,[(1,1,3),(0,6,0)])) (RL (1,[(0,0,1),(3,5,2)]))) (RN (RL (1,[(0,0,1)])) (RL (2,[(3,2,4),(0,5,0)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (2,[(3,0,1),(3,5,4)]))) (RL (1,[(1,1,2)]))) (RN (RL (1,[(3,1,2)])) (RL (0,[(0,0,3),(3,2,5)])))) (RN (RN (RL (21,[])) (RL (2,[(0,0,1),(3,5,4)]))) (RN (RL (3,[(1,0,2),(2,5,1)])) (RL (0,[(0,0,3),(1,6,2)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(0,0,5),(1,2,4)]))) (RL (0,[(2,0,5),(3,2,4)]))) (RN (RL (0,[(3,1,5),(1,6,2)])) (RL (1,[(0,0,4)])))) (RN (RN (RL (3,[(0,0,1),(3,5,3)])) (RL (3,[(0,0,1),(1,5,2)]))) (RN (RL (0,[(2,0,1)])) (RL (0,[(2,0,3),(1,1,5)]))))) (RN (RN (RN (RN (RL (9,[(0,1,3)])) (RL (1,[(2,0,1),(0,5,4)]))) (RL (1,[(0,0,2),(3,5,4)]))) (RN (RL (3,[(1,0,1)])) (RL (2,[(3,0,1)])))) (RN (RN (RL (0,[(0,0,5)])) (RL (1,[(0,0,1),(3,5,4)]))) (RN (RL (1,[(1,0,1),(0,5,2)])) (RL (0,[(2,0,4),(3,1,5)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (5,[(0,0,5),(1,6,1),(1,1,4),(0,3,7)]))) (RL (5,[(1,1,4),(3,2,5),(1,7,1),(0,3,8)]))) (RN (RL (0,[(2,0,3)])) (RL (6,[(0,0,1),(3,6,4)])))) (RN (RN (RN (RL (3,[(3,1,2),(3,5,3)])) (RL (0,[(0,0,4),(1,1,5)]))) (RL (3,[(0,0,1),(3,5,2)]))) (RN (RL (3,[(0,0,1)])) (RL (3,[(1,2,4),(3,5,0)]))))) (RN (RN (RN (RN (RL (8,[(0,1,3)])) (RL (0,[(2,0,3),(1,2,5)]))) (RL (5,[(3,1,2),(3,6,3)]))) (RN (RL (3,[(3,1,2)])) (RL (0,[(0,0,3),(3,2,4)])))) (RN (RN (RL (0,[(0,0,4),(1,6,2),(1,2,3)])) (RL (0,[(0,0,1),(1,6,2)]))) (RN (RL (2,[(1,0,1),(0,5,2)])) (RL (2,[(0,0,2),(3,5,1)])))))) (RN (RN (RN (RN (RN (RL (19,[])) (RL (0,[(0,0,5),(1,1,4)]))) (RL (0,[(2,0,5),(3,1,4)]))) (RN (RL (2,[(3,1,2)])) (RL (13,[(3,1,4)])))) (RN (RN (RL (1,[(0,0,1),(3,5,3)])) (RL (0,[(1,2,4),(0,6,0)]))) (RN (RL (2,[(2,1,2),(3,5,3)])) (RL (3,[(3,0,2),(1,5,4)]))))) (RN (RN (RN (RN (RL (9,[(0,2,3)])) (RL (2,[(2,0,1)]))) (RL (3,[(1,0,2),(2,5,4)]))) (RN (RL (0,[(0,0,4),(1,6,2)])) (RL (0,[(0,0,2),(1,6,1)])))) (RN (RN (RL (0,[(1,2,3),(0,6,0)])) (RL (0,[(1,1,4),(3,2,5)]))) (RN (RL (3,[(1,0,1),(0,5,2)])) (RL (0,[(2,0,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (5,[(0,0,5),(1,6,2),(1,2,4),(0,3,7)]))) (RL (0,[(3,1,3),(3,2,5)]))) (RN (RL (3,[(0,0,2)])) (RL (0,[(1,1,5),(3,2,4)])))) (RN (RN (RL (3,[(1,0,1),(0,5,3)])) (RL (0,[(3,2,3),(1,6,1)]))) (RN (RL (5,[(1,0,1),(0,6,3)])) (RL (1,[(3,2,4),(0,5,0)]))))) (RN (RN (RN (RN (RL (10,[(0,2,3)])) (RL (3,[(2,0,1)]))) (RL (3,[(1,1,2)]))) (RN (RL (2,[(2,1,2)])) (RL (2,[(0,0,4)])))) (RN (RN (RL (0,[(3,2,5)])) (RL (0,[(1,1,4)]))) (RN (RL (3,[(1,0,1),(2,5,2)])) (RL (0,[(2,0,2)])))))) (RN (RN (RN (RN (RN (RL (15,[])) (RL (4,[(0,0,5),(1,6,1),(1,1,4)]))) (RL (2,[(0,1,2),(1,1,2)]))) (RN (RL (0,[(3,1,4),(1,6,2)])) (RL (0,[(0,0,3),(3,1,4)])))) (RN (RN (RL (0,[(0,0,5),(1,6,2),(1,2,3)])) (RL (1,[(0,0,1),(1,5,2)]))) (RN (RL (11,[(0,0,4)])) (RL (2,[(3,0,2)]))))) (RN (RN (RN (RN (RL (9,[(3,0,3)])) (RL (4,[(0,0,5),(1,6,2),(1,2,4),(0,3,7)]))) (RL (5,[(3,1,5),(1,6,2),(1,2,4),(0,3,7)]))) (RN (RL (1,[(1,0,1)])) (RL (1,[(3,0,1),(3,5,4)])))) (RN (RN (RL (0,[(3,1,4)])) (RL (4,[(3,1,5),(1,6,2),(1,2,4),(0,3,7)]))) (RN (RL (0,[(1,0,1),(0,6,2)])) (RL (0,[(2,0,4),(3,2,5)]))))))))))
def stop_t : Tabs := (293,90,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (14,6)) (RL (43,41))) (RL (3,65))) (RN (RN (RL (5,33)) (RL (13,25))) (RL (46,58)))) (RN (RN (RN (RL (81,65)) (RL (46,38))) (RL (14,42))) (RN (RN (RL (14,28)) (RL (5,20))) (RL (21,20))))) (RN (RN (RN (RN (RL (81,17)) (RL (13,73))) (RL (19,18))) (RN (RN (RL (5,17)) (RL (29,28))) (RL (37,97)))) (RN (RN (RN (RL (105,41)) (RL (3,6))) (RL (89,73))) (RN (RL (3,33)) (RL (30,26)))))) (RN (RN (RN (RN (RN (RL (49,17)) (RL (45,41))) (RL (30,22))) (RN (RN (RL (14,44)) (RL (5,0))) (RL (78,90)))) (RN (RN (RN (RL (5,4)) (RL (7,1))) (RL (11,10))) (RN (RL (30,28)) (RL (13,9))))) (RN (RN (RN (RN (RL (105,97)) (RL (78,74))) (RL (19,17))) (RN (RN (RL (37,33)) (RL (27,26))) (RL (101,100)))) (RN (RN (RN (RL (3,2)) (RL (110,124))) (RL (37,36))) (RN (RL (46,44)) (RL (11,9))))))) (RN (RN (RN (RN (RN (RN (RL (49,33)) (RL (75,73))) (RL (3,17))) (RN (RN (RL (5,65)) (RL (11,25))) (RL (78,92)))) (RN (RN (RN (RL (105,73)) (RL (105,104))) (RL (14,74))) (RN (RN (RL (67,66)) (RL (3,18))) (RL (14,26))))) (RN (RN (RN (RN (RL (14,10)) (RL (46,42))) (RL (57,41))) (RN (RN (RL (69,65)) (RL (21,1))) (RL (69,97)))) (RN (RN (RN (RL (3,1)) (RL (110,122))) (RL (99,98))) (RN (RL (78,76)) (RL (5,6)))))) (RN (RN (RN (RN (RN (RL (49,48)) (RL (11,41))) (RL (35,33))) (RN (RN (RL (14,76)) (RL (19,1))) (RL (67,97)))) (RN (RN (RN (RL (69,68)) (RL (78,70))) (RL (35,34))) (RN (RL (13,12)) (RL (11,73))))) (RN (RN (RN (RN (RL (14,12)) (RL (13,41))) (RL (81,80))) (RN (RN (RL (21,17)) (RL (7,6))) (RL (35,97)))) (RN (RN (RN (RL (5,1)) (RL (3,0))) (RL (46,60))) (RN (RL (67,65)) (RL (77,73)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D5 : BTree StP := BL []
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := levelEmpty
noncomputable def stop_G6x0:=[([w0,w43,w21,w2,w7,w5],[111,1,2,60,11,3,10,6,43,16,7,5,4,172,222,17,116]),([w0,w42,w20,w2,w7,w6],[110,1,2,5,13,11,6,43,9,16,7,3,12,38,173,219,18,117]),([w0,w1,w48,w25,w8,w5],[111,1,2,45,11,3,10,8,14,15,7,21,4,31,28,169,115,250]),([w0,w45,w23,w2,w7,w5],[111,1,2,60,11,3,10,16,43,6,7,5,4,140,350,17,116]),([w0,w1,w47,w24,w8,w6],[110,1,2,5,13,11,8,14,9,7,15,21,12,30,38,28,171,114,282]),([w0,w44,w22,w2,w7,w6],[110,1,2,5,13,11,16,43,9,6,7,3,12,38,139,371,18,117]),([w0,w1,w49,w26,w8,w6],[110,1,2,5,13,11,8,14,9,7,15,21,12,30,38,28,142,114,378]),([w0,w1,w50,w27,w8,w5],[111,1,2,45,11,3,10,8,14,15,7,21,4,31,28,138,115,354])]
noncomputable def stop_D6:=(BL stop_G6x0)
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LL stop_B stop_W stop_I5 stop_C6x0)
noncomputable def stop_G7x0:=[([w52,w39,w0,w1,w2,w7,w5,w6],[6,10,13,1,7,25,34,3,24,5,11,16,15,2,89,47,12,8,48,50,17,18,107,122]),([w0,w21,w2,w3,w7,w5],[91,92,172,11,16,9,3,15,10,6,5,4,1,17,99,0]),([w12,w0,w1,w44,w2,w4,w6],[110,1,14,9,38,6,5,13,11,23,3,130,37,65,39,24,43,12,33,18,188,97,139]),([w34,w0,w57,w1,w2,w8,w5,w6],[15,10,13,58,1,12,3,21,5,14,91,39,2,4,29,33,6,49,51,120,106]),([w0,w1,w2,w49,w26,w4,w6],[110,1,11,2,8,5,13,37,72,9,14,3,54,38,12,27,30,7,114,28,142,161,133,0]),([w0,w1,w27,w3,w8,w5],[91,92,138,15,14,18,3,11,10,8,21,4,19,1,99,0]),([w34,w0,w57,w1,w2,w4,w5,w6],[15,6,10,13,24,3,4,5,14,1,113,39,12,29,33,41,42,120,109]),([w10,w0,w1,w42,w20,w2,w4,w6],[11,9,13,1,6,7,4,36,2,5,16,117,3,41,15,12,56,18,106])]
noncomputable def stop_G7x1:=[([w0,w1,w44,w22,w2,w4,w6],[110,1,11,2,6,5,13,37,68,9,16,3,52,38,12,117,7,43,139,130,21,18,188,0]),([w11,w55,w0,w1,w2,w4,w6],[110,11,9,38,6,5,13,8,23,3,4,136,14,92,27,24,134,12,20,18,131]),([w10,w53,w38,w0,w1,w2,w4,w6],[36,2,13,6,1,7,4,9,8,5,16,14,46,3,121,41,25,20,21,18,106,97]),([w0,w1,w2,w47,w24,w4,w6],[110,1,11,2,8,5,13,72,9,14,3,15,54,38,114,12,30,7,28,4,25,171,199,129,0]),([w33,w0,w1,w59,w2,w5,w6],[113,11,10,3,34,13,5,31,23,4,9,2,7,22,28,12,30,137,21,97,96,118]),([w55,w36,w0,w1,w2,w4,w6],[110,1,14,2,16,5,13,27,4,9,55,3,6,38,7,24,131,136,11,20,18,97,134,121]),([w0,w1,w25,w3,w8,w5],[91,92,169,15,14,18,3,11,10,8,21,4,19,1,99,0])]
noncomputable def stop_G7x2:=[([w54,w37,w0,w1,w2,w4,w5],[111,1,14,2,45,16,3,10,27,26,6,5,124,40,24,145,11,46,19,17,96,155,119]),([w13,w54,w0,w1,w2,w4,w5],[111,1,26,9,10,8,3,6,4,5,24,124,45,119,27,33,14,19,17,96,155]),([w0,w1,w42,w20,w2,w4,w5,w6],[11,16,2,5,1,36,4,7,9,13,6,117,15,12,56,110,41,18,109]),([w0,w1,w43,w21,w2,w4,w5,w6],[11,16,2,3,1,32,7,9,15,10,6,116,12,4,52,111,17,42,109]),([w0,w58,w1,w41,w2,w4,w5,w6],[15,16,5,3,1,14,4,10,13,24,6,120,7,26,29,33,2,17,18,109,196]),([w0,w1,w44,w2,w4,w5,w6],[110,117,1,11,65,13,6,22,2,5,9,43,12,32,194,38,104]),([w52,w39,w0,w1,w2,w4,w5,w6],[8,6,10,13,39,24,3,5,11,1,294,15,47,12,19,20,17,18,122,109]),([w9,w0,w58,w1,w41,w2,w5,w6],[16,10,13,4,1,7,14,3,37,6,5,24,15,84,2,40,29,33,17,18,120,108]),([w55,w0,w1,w2,w4,w5,w6],[110,134,1,14,16,5,15,2,30,74,13,9,6,38,22,3,4,25,21,121,104]),([w13,w0,w1,w43,w2,w4,w5],[111,116,26,1,32,10,6,2,45,4,16,3,126,5,43,29,17])]
noncomputable def stop_G7x3:=[([w0,w1,w60,w2,w46,w5,w6],[113,1,11,3,10,8,5,13,59,4,39,7,9,2,23,12,31,30,22,28,127,21,118]),([w51,w40,w0,w1,w2,w4,w5,w6],[8,6,10,13,39,24,3,5,15,1,113,11,44,26,19,20,41,42,122,109]),([w0,w1,w43,w21,w2,w4,w5],[111,1,11,2,45,6,3,10,60,43,4,16,5,56,116,7,172,126,21,17,195,0]),([w51,w40,w0,w1,w2,w8,w5,w6],[8,10,13,1,7,58,14,3,21,5,15,39,11,2,90,44,26,19,20,6,49,51,106,122]),([w53,w38,w0,w1,w2,w4,w5,w6],[8,6,2,13,1,7,44,9,14,5,16,110,11,4,46,25,20,21,18,295,109,97,121]),([w54,w37,w0,w1,w2,w4,w5,w6],[8,6,9,10,1,7,26,2,14,3,16,111,11,40,46,25,19,21,17,349,109,96,119])]
noncomputable def stop_G7x4:=[([w0,w1,w59,w2,w7,w5,w6],[113,1,11,3,10,16,5,13,25,4,9,2,34,12,48,50,23,22,118,28,8,93,94]),([w9,w0,w1,w60,w2,w46,w5,w6],[8,10,13,4,1,7,14,57,3,5,16,39,11,86,2,40,19,20,17,18,118,108]),([w56,w35,w0,w1,w2,w4,w5],[111,1,14,2,45,16,3,10,27,12,6,5,136,40,24,135,11,55,19,17,96,143,119]),([w0,w1,w42,w20,w2,w4,w6],[110,1,11,2,6,5,13,68,9,43,16,3,52,38,117,12,7,4,173,126,21,18,193,0]),([w0,w1,w44,w22,w2,w4,w5,w6],[11,2,16,5,1,44,7,36,9,13,6,117,194,12,56,18,109])]
noncomputable def stop_G7x5:=[([w0,w58,w1,w41,w2,w5,w6],[113,1,15,3,10,6,5,13,63,4,24,7,9,2,36,26,32,23,22,43,132,34,120]),([w15,w0,w1,w45,w23,w2,w4,w5],[22,2,10,11,1,7,32,9,15,16,3,116,26,5,4,6,52,17,108]),([w52,w39,w0,w1,w2,w5,w6],[113,1,34,3,10,16,5,13,31,11,7,2,9,6,24,47,12,30,23,22,128,15,122]),([w52,w0,w1,w2,w7,w5,w6],[113,1,11,3,10,16,5,13,34,6,2,4,48,9,12,50,23,22,28,8,93,94,128,251]),([w11,w0,w1,w2,w47,w4,w6],[110,114,11,13,14,9,8,38,16,5,129,4,28,17,3,12,20,18,92]),([w0,w1,w2,w47,w24,w4,w5,w6],[11,14,2,5,31,23,13,1,4,7,9,114,15,12,20,53,110,109]),([w14,w56,w0,w1,w2,w4,w5],[111,11,2,45,6,3,10,8,22,5,4,14,136,135,27,24,143,92,19,17]),([w0,w1,w2,w48,w25,w4,w5,w6],[11,14,2,3,30,22,10,4,1,7,9,115,12,19,54,111,109])]
noncomputable def stop_G7x6:=[([w0,w1,w45,w23,w2,w4,w5],[111,1,11,2,45,6,3,10,60,43,4,16,5,56,116,7,140,130,21,17,187,0]),([w15,w0,w1,w45,w2,w4,w5],[111,1,14,2,45,6,3,10,11,22,5,4,66,130,43,39,24,29,17,187,96,140]),([w33,w0,w1,w59,w2,w4,w5,w6],[11,8,10,13,39,3,4,5,16,113,118,28,12,19,20,17,18,109]),([w55,w36,w0,w1,w2,w4,w5,w6],[8,6,2,13,1,7,47,9,14,5,16,3,261,121,4,55,25,20,21,18,109,97]),([w14,w56,w35,w0,w1,w2,w4,w5],[22,9,10,8,1,7,12,2,14,16,3,40,5,119,20,55,25,19,21,17,107,96])]
noncomputable def stop_G7x7:=[([w53,w38,w0,w1,w2,w4,w6],[110,1,14,2,16,5,13,27,4,9,6,3,46,38,7,24,147,124,11,20,18,97,157,121]),([w10,w53,w0,w1,w2,w4,w6],[110,1,4,2,13,8,5,12,6,3,24,124,38,121,14,27,29,20,18,97,157]),([w12,w0,w1,w2,w49,w4,w6],[110,8,9,38,23,5,13,15,36,3,24,133,28,92,37,27,161,12,20,67,18,142]),([w0,w1,w2,w49,w26,w4,w5,w6],[11,2,14,5,31,23,13,1,37,7,9,114,47,12,20,53,203,109]),([w0,w23,w2,w3,w7,w5],[91,92,25,1,9,140,11,3,15,10,16,4,6,5,17,99,0]),([w0,w1,w2,w50,w27,w4,w5,w6],[11,14,2,3,30,22,10,4,1,7,9,115,12,19,54,204,109]),([w0,w1,w2,w47,w4,w5,w6],[110,114,31,11,13,67,2,14,5,9,28,4,12,30,22,38,99,104,243]),([w0,w1,w2,w48,w4,w5,w6],[111,115,12,30,10,64,2,45,14,3,4,28,31,23,98,105,245]),([w51,w40,w0,w1,w2,w5,w6],[113,1,14,3,10,21,5,13,70,15,7,9,2,31,39,44,26,30,71,150,11,122]),([w10,w0,w1,w42,w2,w4,w6],[110,117,1,11,36,13,6,9,38,43,5,126,16,4,3,12,33,18]),([w0,w1,w2,w49,w4,w5,w6],[110,114,31,11,13,67,2,14,5,9,28,4,12,30,22,38,99,104,203]),([w0,w1,w2,w50,w4,w5,w6],[111,115,12,30,10,64,2,45,14,3,4,28,31,23,98,105,204])]
noncomputable def stop_G7x8:=[([w0,w1,w45,w2,w4,w5,w6],[111,116,1,12,66,10,6,23,2,45,3,43,4,36,18,105,197]),([w0,w1,w60,w2,w4,w5,w6],[113,1,11,3,10,8,59,5,13,4,118,14,12,31,30,23,22,9,2,28,105,104]),([w0,w1,w45,w23,w2,w4,w5,w6],[11,16,2,3,1,26,7,32,9,10,6,116,197,4,52,17,109]),([w0,w1,w59,w2,w4,w5,w6],[113,1,11,3,10,8,59,5,13,4,118,14,12,31,30,23,22,9,2,28,105,104]),([w11,w55,w36,w0,w1,w2,w4,w6],[23,2,13,8,1,7,4,9,14,16,5,55,3,121,19,25,20,21,18,107,97]),([w14,w0,w1,w2,w48,w25,w4,w5],[11,2,10,8,1,7,4,9,14,3,22,12,115,20,5,19,54,107]),([w13,w54,w37,w0,w1,w2,w4,w5],[32,9,10,6,1,7,26,2,8,3,16,14,5,119,42,40,46,25,19,21,17,106,96]),([w51,w0,w1,w2,w8,w5,w6],[113,1,11,3,10,14,5,13,31,21,43,2,9,49,4,12,30,51,6,122,93,94]),([w0,w58,w1,w2,w4,w5,w6],[113,1,11,3,10,63,16,5,13,4,120,43,12,6,36,32,23,22,9,2,105,104]),([w12,w0,w1,w2,w49,w26,w4,w6],[8,9,13,15,1,7,12,2,36,5,23,114,14,47,3,20,53,108]),([w0,w57,w1,w2,w4,w5,w6],[113,1,11,3,10,63,6,5,13,4,120,23,43,12,36,32,22,9,2,105,104])]
noncomputable def stop_G7x9:=[([w9,w0,w58,w1,w2,w5,w6],[113,1,39,3,10,6,5,13,23,4,2,9,87,36,40,32,22,11,132,93,94,196]),([w33,w0,w1,w59,w2,w7,w5,w6],[11,10,13,25,15,3,34,5,16,28,118,2,91,4,12,8,48,50,17,18,107]),([w56,w0,w1,w2,w4,w5,w6],[111,143,1,14,16,3,15,2,45,31,74,10,6,23,5,4,25,21,105,119]),([w56,w35,w0,w1,w2,w4,w5,w6],[8,6,9,10,1,7,12,2,14,3,16,5,293,119,40,55,25,19,21,17,109,96]),([w53,w0,w1,w2,w4,w5,w6],[110,157,1,11,14,5,16,2,30,13,9,38,12,22,121,6,4,25,21,104]),([w0,w1,w42,w2,w4,w5,w6],[110,117,1,11,65,13,6,22,2,5,9,43,12,32,238,38,104]),([w54,w0,w1,w2,w4,w5,w6],[111,155,1,11,14,3,16,2,45,31,10,4,23,119,6,25,21,105]),([w0,w1,w43,w2,w4,w5,w6],[111,116,1,12,66,10,6,23,2,45,3,43,4,36,18,105,207]),([w9,w0,w1,w60,w2,w5,w6],[113,1,8,3,10,24,5,13,4,14,2,9,85,23,40,31,30,22,11,127,93,94,205]),([w11,w0,w1,w2,w47,w24,w4,w6],[11,9,13,8,1,7,4,2,14,5,23,114,15,19,3,12,20,53,107]),([w0,w57,w1,w2,w8,w5,w6],[113,1,11,3,10,63,5,13,58,43,9,2,36,4,12,21,32,49,51,120,6,93,94])]
noncomputable def stop_G7x10:=[([w0,w1,w2,w48,w25,w4,w5],[111,1,11,2,45,8,3,10,4,14,69,5,53,27,31,7,115,28,169,198,129,0]),([w0,w1,w60,w2,w46,w4,w5,w6],[11,14,3,5,7,4,16,10,13,39,31,118,28,12,20,17,18,2,109,205]),([w52,w0,w1,w2,w4,w5,w6],[113,134,1,14,16,5,15,3,10,30,13,12,122,22,6,104]),([w0,w1,w24,w3,w8,w6],[91,92,171,15,12,2,14,5,13,8,21,20,1,98,0]),([w51,w0,w1,w2,w4,w5,w6],[113,1,11,3,10,14,16,5,13,4,31,2,122,12,30,23,22,6,332,105,104])]
noncomputable def stop_G7x11:=[([w34,w0,w57,w1,w2,w5,w6],[113,1,15,10,3,21,13,5,70,4,36,9,2,7,32,12,71,149,34,43,120]),([w0,w20,w2,w3,w7,w6],[91,92,12,173,16,2,5,15,13,6,3,1,18,98,0]),([w0,w22,w2,w3,w7,w6],[91,25,1,97,139,11,16,2,5,13,362,15,12,6,3,18,98,372,0]),([w0,w1,w2,w50,w27,w4,w5],[111,1,11,2,45,8,3,10,4,14,69,5,53,27,31,7,115,28,138,160,133,0]),([w15,w0,w1,w2,w50,w4,w5],[111,8,2,45,22,3,10,15,32,5,4,24,28,133,92,27,160,19,64,17,138]),([w14,w0,w1,w2,w48,w4,w5],[111,115,12,10,14,2,8,45,4,3,16,129,28,18,5,19,17,92]),([w12,w0,w1,w44,w22,w2,w4,w6],[23,9,13,11,1,7,36,2,15,16,5,117,44,3,12,6,56,18,108]),([w0,w1,w26,w3,w8,w6],[91,92,142,15,12,2,14,5,13,8,21,20,1,98,0]),([w15,w0,w1,w2,w50,w27,w4,w5],[8,2,10,15,1,7,32,9,22,3,11,115,14,12,5,4,19,54,108]),([w13,w0,w1,w43,w21,w2,w4,w5],[11,2,10,1,26,7,6,9,32,3,16,116,5,42,4,52,17,106])]
noncomputable def stop_D7:=(BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BN (BN (BL stop_G7x4) (BN (BL stop_G7x5) (BL stop_G7x6))) (BL stop_G7x7)) (BN (BN (BL stop_G7x8) (BN (BL stop_G7x9) (BL stop_G7x10))) (BL stop_G7x11))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x4) (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LL stop_B stop_W stop_I6 stop_C7x6))) (LL stop_B stop_W stop_I6 stop_C7x7)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LL stop_B stop_W stop_I6 stop_C7x10))) (LL stop_B stop_W stop_I6 stop_C7x11))))
noncomputable def stop_G8x0:=[([w0,w1,w2,w165,w3,w4,w5],[91,1,95,94,57,8,5,32,283,26,9,25,59,21,7,2,10,3]),([w14,w0,w1,w2,w3,w4,w29],[91,1,95,15,253,54,5,9,12,92,14,2,10,17,7,4,8,25,49,3,93]),([w0,w1,w154,w2,w3,w5,w6],[91,1,93,94,15,16,28,258,6,2,3,82,10,7,13,5]),([w118,w0,w1,w2,w3,w4,w6],[91,1,95,93,4,17,3,6,263,15,2,7,9,5,13,34,14,58]),([w17,w12,w0,w1,w2,w3,w6],[91,1,93,383,36,30,3,23,2,37,22,7,13,12,97,34,94,95,92]),([w17,w14,w0,w1,w2,w3,w5],[91,1,94,4,252,22,5,12,9,6,7,10,31,92,23,34,93,15,8,96,95])]
noncomputable def stop_G8x1:=[([w0,w1,w2,w46,w3,w5,w6],[91,1,127,11,8,2,3,10,4,5,39,13,59,163,97,31,23,159,12,20,18,96,0]),([w0,w1,w2,w26,w3,w4,w6],[91,1,182,11,8,3,9,37,2,5,72,13,92,14,165,159,12,25,20,54,0]),([w112,w0,w1,w2,w3,w4,w5],[91,1,95,94,11,33,5,8,291,15,9,7,2,3,10,4,25,21,16]),([w13,w19,w0,w1,w2,w3,w5],[91,305,1,11,32,5,8,304,9,26,10,7,4,34,21,6,94,201,95]),([w9,w0,w1,w2,w3,w29,w6],[91,123,1,14,8,364,17,3,41,10,2,37,7,13,93,97]),([w13,w12,w0,w1,w2,w3,w4],[92,91,26,1,10,3,28,5,8,14,6,2,33,7,29,17,16,38,95,108,93]),([w113,w0,w1,w2,w3,w4,w5],[102,96,8,1,95,12,100,106,6,20,7,99,98,103,112])]
noncomputable def stop_G8x2:=[([w9,w13,w0,w1,w2,w3,w5],[91,96,1,14,7,16,40,9,31,367,5,4,23,33,6,94,95,93,99]),([w16,w13,w0,w1,w2,w3,w4],[91,95,346,14,5,4,9,16,46,92,2,10,32,7,6,3,25,21,93]),([w17,w15,w0,w1,w2,w3,w5],[91,1,94,359,32,31,5,22,9,4,23,7,10,11,96,34,93,95,92]),([w13,w0,w1,w2,w3,w8,w5],[92,102,7,26,100,1,9,49,106,96,33,94,11,4,8,14,19,97,93,95]),([w39,w0,w1,w2,w3,w7,w5,w6],[91,1,97,13,48,16,3,10,5,34,47,128,96,24,6,12,8,50,17,18,7,0]),([w0,w1,w2,w3,w8,w29,w6],[100,1,102,93,106,8,11,3,2,15,14,7,13,12,30,78,49,97,94,95,92]),([w110,w0,w1,w2,w3,w4,w6],[102,96,8,1,100,98,106,11,95,4,19,7,6,99,112]),([w15,w0,w1,w2,w3,w4,w29],[91,1,95,32,360,54,5,9,8,92,15,2,10,17,7,11,4,25,49,3,93]),([w133,w0,w1,w2,w3,w5,w6],[91,1,93,94,14,16,8,257,6,2,3,10,37,7,5,13]),([w136,w0,w1,w2,w3,w4,w6],[91,1,95,93,36,8,3,17,262,6,2,37,7,9,5,13,25,58]),([w10,w38,w0,w1,w2,w3,w4,w6],[91,92,36,7,16,2,6,13,5,46,147,9,14,41,8,20,18,0])]
noncomputable def stop_G8x3:=[([w13,w18,w0,w1,w2,w3,w5],[91,1,94,4,226,32,5,31,9,11,7,10,92,26,23,93,21,6,96,95]),([w13,w11,w0,w1,w2,w3,w4],[92,91,26,1,10,3,28,5,14,8,6,2,33,7,4,17,16,38,95,107,93]),([w10,w0,w1,w20,w2,w3,w4,w6],[91,92,1,12,13,5,16,6,2,167,15,9,4,41,7,36,56,18,0]),([w17,w11,w0,w1,w2,w3,w6],[91,1,93,4,284,23,3,6,2,15,7,13,92,12,30,22,34,94,8,97,95]),([w0,w1,w2,w24,w3,w4,w6],[91,1,170,15,14,3,9,12,2,30,5,92,13,54,177,179,4,25,72,0])]
noncomputable def stop_G8x4:=[([w0,w87,w2,w3,w4,w5,w6],[100,62,1,102,310,2,8,9,3,6,10,309,5,4,308,61,26,41,42,35,103,105,104,307]),([w0,w1,w41,w2,w3,w4,w5,w6],[91,97,1,13,15,6,10,3,5,14,24,4,96,132,26,29,33,17,18,0]),([w0,w1,w22,w2,w3,w4,w5,w6],[91,92,1,44,13,5,23,28,9,175,2,65,16,12,6,56,18,7,0]),([w108,w0,w1,w2,w3,w4,w5],[91,1,99,321,8,15,9,16,4,10,3,5,322,27,24,2,26,33,18,14,19,17,35]),([w11,w36,w0,w1,w2,w3,w4,w6],[91,92,23,7,14,2,8,13,5,55,131,9,16,19,6,20,18,0]),([w34,w0,w1,w2,w3,w8,w5,w6],[91,1,97,13,15,49,3,10,5,12,21,149,96,4,29,33,6,51,7,0]),([w37,w0,w1,w2,w3,w4,w5],[91,1,145,14,16,5,9,2,3,26,10,92,8,162,183,6,40,46,25,19,21,17,0]),([w0,w1,w20,w2,w3,w4,w5,w6],[91,92,1,12,13,5,16,6,9,167,15,2,65,4,56,41,18,7,0]),([w0,w1,w21,w2,w3,w4,w5,w6],[91,92,1,12,10,3,16,6,2,164,15,9,66,4,52,17,42,7,0])]
noncomputable def stop_G8x5:=[([w17,w10,w0,w1,w2,w3,w6],[102,8,1,93,100,106,3,11,2,4,7,13,92,36,12,30,22,34,94,6,97,95]),([w34,w0,w1,w2,w3,w4,w5,w6],[91,97,1,13,15,6,3,10,5,12,24,149,96,4,14,29,33,41,42,0]),([w39,w0,w1,w2,w3,w4,w5,w6],[91,97,1,13,8,6,3,10,5,47,39,24,96,128,12,19,20,17,18,0]),([w36,w0,w1,w2,w3,w4,w5,w6],[91,92,1,23,5,13,14,8,2,55,131,9,16,6,19,20,18,7,0]),([w129,w0,w1,w2,w3,w4,w5],[102,8,1,99,100,106,9,11,10,4,6,3,248,27,24,2,26,20,7,19,17,35,104,103,98])]
noncomputable def stop_G8x6:=[([w0,w1,w2,w3,w7,w29,w6],[91,1,93,15,217,12,9,17,34,2,3,50,7,10,41,54,13,97,92]),([w13,w0,w1,w2,w3,w7,w5],[91,92,26,28,7,5,16,9,6,48,10,3,34,4,17,94,107,99,106,0]),([w13,w0,w1,w2,w3,w4,w28],[91,1,95,11,278,52,5,9,26,19,92,2,16,10,7,4,48,21,3,93]),([w33,w0,w1,w2,w3,w5,w6],[91,1,137,11,34,2,3,10,5,4,8,13,16,178,97,179,12,19,20,17,18,96,0]),([w10,w13,w0,w1,w2,w3,w4],[92,102,7,8,100,11,1,106,95,4,29,94,96,26,33,6,93,97]),([w106,w0,w1,w2,w3,w4,w5],[91,92,1,40,5,14,10,3,28,8,6,2,33,18,7,4,19,16,17,38,109,112]),([w40,w0,w1,w2,w3,w8,w5,w6],[91,1,97,13,14,49,3,10,5,21,44,150,96,39,8,26,19,20,6,51,7,0])]
noncomputable def stop_G8x7:=[([w0,w1,w156,w2,w3,w4,w5],[92,100,26,7,106,6,9,2,102,8,1,11,4,33,19,17,99,104,105,98]),([w40,w0,w1,w2,w3,w4,w5,w6],[91,97,1,13,8,6,3,10,5,44,39,24,96,150,26,19,20,41,42,0]),([w38,w0,w1,w2,w3,w4,w5,w6],[91,92,1,14,5,13,8,16,6,2,147,9,46,19,20,41,18,7,0]),([w37,w0,w1,w2,w3,w4,w5,w6],[91,92,1,14,3,10,8,16,6,9,145,2,46,19,20,17,42,7,0]),([w9,w0,w1,w41,w2,w3,w5,w6],[91,97,7,16,13,4,96,132,10,37,6,24,3,5,15,14,40,29,33,17,18,0]),([w12,w0,w1,w22,w2,w3,w4,w6],[91,92,1,23,13,12,5,175,15,2,9,6,16,44,7,36,56,18,0]),([w0,w1,w21,w2,w3,w4,w5],[91,1,164,15,16,5,4,2,9,3,6,10,92,56,174,166,60,21,17,0])]
noncomputable def stop_G8x8:=[([w0,w1,w92,w3,w4,w5,w6],[101,6,1,100,270,2,9,8,3,4,12,5,266,10,27,30,24,22,265,62,19,17,35,264]),([w96,w0,w1,w2,w3,w5,w6],[91,1,103,16,7,8,10,15,13,348,347,3,4,6,5,11,14,2,26,19,20,17,18,98]),([w114,w0,w1,w2,w3,w4,w6],[91,1,98,380,11,8,2,6,13,37,5,379,3,24,27,9,4,29,17,12,20,18,35]),([w0,w1,w2,w3,w4,w194,w5],[101,1,6,103,99,102,108,8,11,7,4,31,94,23,33,18,105,98]),([w122,w0,w1,w2,w3,w4,w5],[92,101,106,12,7,9,2,8,1,4,14,19,6,17,99,104,105,98]),([w39,w0,w1,w2,w3,w5,w6],[91,1,128,34,24,2,3,10,5,11,13,8,191,6,97,192,47,12,19,20,17,18,96,0]),([w132,w0,w1,w2,w3,w5,w6],[91,1,93,94,14,16,8,223,6,2,3,10,57,7,5,13]),([w135,w0,w1,w2,w3,w4,w6],[91,1,95,93,29,8,3,23,275,6,2,57,7,9,5,13,25,21]),([w36,w0,w1,w2,w3,w4,w6],[91,1,131,14,16,3,2,9,5,47,13,92,8,6,190,192,4,55,25,20,21,18,0])]
noncomputable def stop_G8x9:=[([w75,w0,w2,w3,w4,w5,w6],[100,1,101,107,6,2,9,8,3,11,10,337,5,4,334,24,14,12,17,18,35,103,105,104,333]),([w18,w15,w0,w1,w2,w3,w5],[91,1,94,357,32,31,5,22,9,4,23,7,10,11,96,21,93,95,92]),([w11,w15,w0,w1,w2,w3,w4],[92,91,1,10,4,3,8,5,28,14,6,2,17,7,33,18,16,38,95,107,93]),([w18,w11,w0,w1,w2,w3,w6],[101,6,1,93,100,107,3,15,2,4,7,13,92,23,12,30,22,21,94,8,97,95]),([w14,w0,w1,w2,w3,w4,w28],[101,6,1,95,100,107,9,15,2,3,12,22,92,7,19,4,48,21,94,93,97])]
noncomputable def stop_G8x10:=[([w0,w1,w2,w3,w191,w5,w6],[101,6,1,103,100,107,8,10,11,3,292,13,5,62,4,12,19,20,17,18,2,9]),([w0,w1,w2,w170,w3,w4,w6],[92,101,1,6,100,2,15,7,9,107,4,12,8,20,17,18,98,105,104,99]),([w10,w0,w1,w2,w3,w7,w6],[91,92,12,7,16,3,6,2,50,34,13,5,28,4,18,93,107,98,106,0]),([w0,w61,w62,w3,w4,w5,w6],[100,1,101,106,2,9,8,11,3,24,10,233,5,4,22,12,27,30,234,62,75,19,17,35,235]),([w105,w0,w1,w2,w3,w4,w6],[91,92,12,1,3,14,13,5,8,4,6,2,29,17,7,28,20,16,18,38,98,109]),([w11,w0,w1,w2,w3,w8,w6],[91,92,4,7,14,3,8,2,28,51,13,5,21,15,12,20,93,106,98,107,0]),([w34,w0,w1,w2,w3,w5,w6],[91,1,149,15,21,2,3,10,12,5,13,14,166,97,176,6,4,29,33,41,42,96,0])]
noncomputable def stop_G8x11:=[([w33,w0,w1,w2,w3,w7,w5,w6],[91,1,97,13,11,48,3,10,5,34,4,137,96,12,8,50,17,18,7,0]),([w11,w0,w1,w2,w3,w4,w32],[91,1,95,4,285,53,3,2,15,14,92,9,13,11,18,7,8,25,51,5,94]),([w0,w1,w2,w24,w3,w4,w5,w6],[91,92,1,12,13,5,14,8,9,170,15,2,67,4,19,20,53,7,0]),([w0,w1,w2,w25,w3,w4,w5,w6],[91,92,1,12,10,3,14,8,4,2,168,9,64,19,20,54,7,0]),([w0,w141,w1,w2,w3,w4,w5],[100,108,99,1,8,9,11,24,10,4,7,23,2,317,27,3,33,14,19,35,104,103,98]),([w0,w1,w2,w3,w7,w28,w6],[101,6,1,93,22,107,100,15,12,3,2,7,13,79,48,97,94,95,92]),([w11,w0,w1,w2,w3,w4,w31],[101,6,1,95,100,107,2,15,4,9,5,23,92,7,20,50,21,93,94,96]),([w0,w1,w20,w2,w3,w4,w6],[91,1,167,15,16,3,9,12,2,5,68,13,92,6,174,176,4,52,21,18,0])]
noncomputable def stop_G8x12:=[([w78,w0,w1,w3,w4,w5,w6],[100,1,101,260,2,8,9,11,3,16,10,256,5,4,255,24,14,27,12,19,20,35,105,104,254]),([w19,w12,w0,w1,w2,w3,w6],[306,101,6,1,3,102,108,8,2,36,23,5,13,37,34,21,7,11,93,98]),([w9,w12,w0,w1,w2,w3,w6],[97,101,102,1,7,108,8,2,6,22,37,40,30,93,14,29,17,96,95,94]),([w16,w9,w0,w1,w2,w3,w6],[123,101,6,1,102,108,3,8,14,16,2,13,94,7,4,93,97]),([w15,w0,w1,w2,w3,w4,w28],[91,1,95,22,358,52,5,9,19,6,92,2,11,10,7,4,48,21,3,93]),([w0,w1,w158,w2,w3,w5,w6],[91,1,93,94,11,6,16,335,15,2,3,82,10,7,13,5]),([w0,w1,w41,w2,w3,w5,w6],[91,1,132,15,6,2,3,10,14,5,4,13,24,185,97,36,186,26,33,17,18,96,0]),([w0,w1,w22,w2,w3,w4,w6],[91,1,175,11,6,3,9,37,2,5,68,13,92,16,184,186,12,52,21,18,0]),([w0,w1,w151,w2,w3,w4,w6],[91,1,95,93,4,6,3,23,340,15,2,14,34,7,9,13,5,21]),([w18,w14,w0,w1,w2,w3,w5],[101,6,1,94,100,107,3,15,2,10,4,9,7,12,22,92,31,23,21,8,97,93]),([w11,w14,w0,w1,w2,w3,w4],[92,101,7,6,100,15,1,107,95,4,17,94,96,12,18,8,93,97])]
noncomputable def stop_G8x13:=[([w9,w0,w1,w2,w3,w5,w31],[91,123,1,16,33,328,20,5,6,13,9,7,10,37,4,94,96]),([w12,w0,w1,w2,w3,w4,w31],[91,1,95,23,382,56,3,2,20,6,92,9,11,13,7,37,50,21,5,94]),([w0,w1,w23,w2,w3,w4,w5,w6],[91,92,1,26,10,3,22,28,2,181,9,66,16,4,6,52,17,7,0]),([w35,w0,w1,w2,w3,w4,w5,w6],[91,92,1,22,3,10,14,8,9,55,135,2,16,6,19,20,17,7,0]),([w68,w0,w1,w3,w4,w5,w6],[101,1,102,213,8,2,9,11,3,16,10,212,5,37,211,27,44,12,19,20,35,103,105,104,210]),([w0,w1,w2,w3,w192,w5,w6],[100,1,102,103,106,8,6,10,15,3,339,13,5,21,4,26,19,20,41,42,98,99]),([w9,w14,w0,w1,w2,w3,w5],[91,96,1,14,7,16,40,9,31,363,5,4,23,18,6,94,95,93,99]),([w9,w0,w1,w2,w3,w5,w32],[91,123,1,14,8,366,18,5,42,13,9,37,7,10,94,96]),([w12,w0,w1,w2,w3,w4,w32],[91,1,95,36,351,53,3,2,8,92,15,9,13,18,7,11,37,25,51,5,94]),([w16,w14,w0,w1,w2,w3,w4],[91,95,344,16,5,4,9,14,55,92,2,10,22,7,8,3,25,21,93])]
noncomputable def stop_G8x14:=[([w95,w0,w1,w2,w3,w5,w6],[91,1,103,14,7,11,10,6,13,373,31,318,3,4,5,15,16,2,12,20,41,42,98]),([w107,w0,w1,w2,w3,w4,w6],[91,1,98,319,11,8,2,6,13,37,5,320,3,24,27,9,4,29,17,12,20,18,35]),([w9,w11,w0,w1,w2,w3,w6],[91,97,1,14,7,16,4,2,30,316,3,40,22,17,6,93,95,94,98]),([w0,w1,w2,w3,w196,w5,w6],[102,97,107,15,7,96,12,1,10,4,25,14,29,33,17,18,112,99,104]),([w0,w1,w2,w91,w4,w5,w6],[101,107,100,9,15,3,8,5,24,10,199,2,4,12,22,14,27,30,198,19,17,103,98,99,129]),([w14,w0,w1,w2,w3,w7,w5],[92,101,7,12,100,1,9,48,107,96,94,18,15,4,6,16,17,97,93,95]),([w40,w0,w1,w2,w3,w5,w6],[91,1,150,39,21,2,3,10,5,15,13,8,183,97,189,6,44,26,19,20,41,42,96,0]),([w38,w0,w1,w2,w3,w4,w6],[91,1,147,14,16,3,2,9,5,44,13,92,8,162,189,6,4,46,25,20,21,18,0]),([w30,w10,w0,w1,w2,w3,w4],[91,95,232,14,3,12,2,16,92,46,9,13,36,7,5,40,8,25,21,94]),([w0,w1,w2,w3,w4,w186,w5],[101,97,1,100,99,107,15,12,8,7,94,4,14,19,18,17,103,105])]
noncomputable def stop_G8x15:=[([w100,w0,w1,w2,w3,w5,w6],[101,1,102,103,108,8,11,10,16,3,246,13,5,4,12,19,20,17,18,98,99]),([w19,w15,w0,w1,w2,w3,w5],[296,101,6,1,5,102,108,8,2,9,32,22,4,34,21,7,3,10,11,94]),([w9,w15,w0,w1,w2,w3,w5],[96,101,102,1,7,108,8,9,6,23,4,37,31,94,14,33,18,97,95,93]),([w12,w15,w0,w1,w2,w3,w4],[92,101,7,6,102,8,1,108,95,29,17,94,96,33,18,11,93,97]),([w12,w0,w1,w2,w3,w8,w6],[91,92,15,7,28,3,14,2,8,51,13,5,21,29,12,20,93,106,98,108,0]),([w16,w15,w0,w1,w2,w3,w4],[101,1,6,95,102,108,9,8,3,2,92,32,22,7,44,94,4,25,21,93,97]),([w16,w0,w1,w2,w3,w8,w6],[91,1,93,14,345,30,9,4,21,3,46,2,10,51,7,13,97,92]),([w15,w0,w1,w2,w3,w7,w5],[91,92,11,7,48,5,34,9,16,6,10,3,28,18,4,17,94,107,99,108,0]),([w30,w0,w1,w2,w3,w7,w5],[91,1,94,16,229,2,12,46,34,5,9,13,6,7,48,23,10,96,92]),([w0,w1,w2,w3,w8,w5,w32],[100,1,102,94,106,8,11,5,9,15,14,7,10,4,31,78,51,96,93,95,92]),([w17,w13,w0,w1,w2,w3,w5],[102,8,1,94,100,106,3,11,2,10,4,9,7,26,32,92,31,23,34,6,97,93]),([w0,w1,w2,w3,w199,w5,w6],[100,96,12,1,93,102,8,106,20,6,18,7,103,98,99,104]),([w0,w1,w2,w3,w200,w5,w6],[100,97,1,102,94,8,11,106,4,19,6,17,7,103,99,98,105])]
noncomputable def stop_G8x16:=[([w0,w1,w86,w3,w4,w5,w6],[100,1,125,218,6,2,9,15,63,3,10,216,5,4,206,39,26,29,33,16,35,103,105,104,214]),([w72,w0,w2,w3,w4,w5,w6],[101,1,6,102,108,2,8,9,3,15,10,221,5,209,37,24,44,12,17,18,35,103,105,104,208]),([w0,w140,w1,w2,w3,w4,w6],[100,108,98,1,8,2,11,24,13,7,22,4,9,327,27,5,12,29,14,20,35,105,103,99]),([w11,w19,w0,w1,w2,w3,w6],[91,299,1,11,23,3,6,298,2,47,13,15,7,4,34,21,8,93,202,95]),([w18,w12,w0,w1,w2,w3,w6],[91,1,93,381,36,30,3,23,2,57,22,7,13,97,12,21,6,94,95,92]),([w0,w1,w2,w3,w184,w5,w6],[100,97,1,102,96,10,106,12,27,7,15,4,6,14,29,33,41,42,99,104]),([w0,w1,w2,w3,w8,w5,w31],[91,1,94,11,289,20,56,2,15,5,9,21,7,13,4,49,10,96,92])]
noncomputable def stop_G8x17:=[([w0,w1,w2,w3,w188,w5,w6],[100,1,125,103,106,8,10,58,15,7,13,326,3,23,5,4,26,14,19,20,18,98,99]),([w0,w1,w2,w93,w4,w5,w6],[101,102,108,9,11,3,8,5,24,10,161,2,4,22,12,27,30,160,14,19,17,109,103,98,99,133]),([w0,w1,w2,w174,w3,w4,w6],[101,1,6,98,102,108,2,8,13,11,5,244,37,27,24,9,12,19,20,17,18,7,35,105,103,99]),([w0,w1,w2,w46,w3,w4,w5,w6],[91,97,1,13,11,8,10,3,5,39,4,96,127,12,19,20,59,17,18,0]),([w0,w1,w2,w26,w3,w4,w5,w6],[91,92,1,47,13,5,8,14,9,182,15,2,67,12,19,20,53,7,0]),([w0,w1,w2,w27,w3,w4,w5,w6],[91,92,1,12,10,3,8,14,4,2,180,9,64,19,20,54,7,0]),([w0,w1,w2,w3,w4,w182,w6],[100,96,12,1,102,8,106,98,7,93,4,29,20,18,103,104])]
noncomputable def stop_G8x18:=[([w0,w1,w88,w2,w4,w5,w6],[101,1,6,102,108,2,9,11,3,63,5,188,10,4,187,39,24,15,12,29,33,17,18,103,130]),([w0,w1,w2,w3,w189,w5,w6],[101,96,1,6,93,102,8,108,12,20,18,7,103,98,99,104]),([w0,w1,w2,w3,w190,w5,w6],[101,97,1,6,94,102,8,108,4,19,17,7,103,99,98,105]),([w0,w1,w2,w3,w4,w185,w6],[101,96,1,100,98,107,15,12,8,7,93,4,14,20,17,18,103,104]),([w9,w0,w1,w2,w3,w28,w6],[91,123,1,16,29,315,19,3,6,10,2,57,7,13,93,97]),([w12,w0,w1,w2,w3,w7,w6],[91,92,12,7,50,3,34,2,16,6,13,5,28,17,18,93,107,98,108,0]),([w16,w0,w1,w2,w3,w7,w6],[91,1,93,16,343,9,4,34,3,6,2,10,46,7,47,50,22,13,97,92]),([w0,w1,w2,w3,w187,w5,w6],[100,1,102,103,107,11,25,10,16,7,13,369,3,36,5,4,12,33,17,18,98,99]),([w10,w18,w0,w1,w2,w3,w6],[91,1,93,4,215,36,3,30,12,2,7,13,92,22,94,21,6,97,95]),([w13,w0,w1,w21,w2,w3,w4,w5],[91,92,1,26,10,3,16,6,9,4,164,2,42,7,32,52,17,0]),([w14,w0,w1,w2,w25,w3,w4,w5],[91,92,1,12,10,3,14,8,9,4,168,2,20,7,19,22,54,0])]
noncomputable def stop_G8x19:=[([w79,w0,w1,w2,w4,w5,w6],[101,6,1,100,107,2,9,8,3,11,5,134,10,4,143,27,24,14,35,12,19,20,17,18,136]),([w77,w0,w1,w2,w4,w5,w6],[102,1,8,100,106,2,11,9,3,16,5,157,10,4,155,27,24,12,19,20,17,18,103,124]),([w30,w11,w0,w1,w2,w3,w4],[91,95,230,16,3,12,2,14,92,9,13,55,23,7,8,40,5,25,21,94]),([w0,w1,w85,w2,w4,w5,w6],[100,102,106,9,11,3,6,5,39,10,193,2,24,4,32,12,22,195,15,29,17,103,98,99,126]),([w33,w0,w1,w2,w3,w4,w5,w6],[91,97,1,13,11,8,3,10,5,39,4,96,137,12,19,20,16,17,18,0]),([w130,w0,w1,w2,w3,w4,w6],[101,6,1,98,100,107,2,31,4,9,3,12,5,272,27,24,17,15,20,18,35,286,104]),([w0,w1,w2,w171,w3,w4,w5],[92,101,1,6,100,9,15,7,2,107,12,4,8,19,18,17,96,104,105,98]),([w0,w1,w2,w3,w8,w28,w6],[91,1,93,11,276,19,52,9,15,2,3,21,7,10,12,51,13,97,92]),([w0,w1,w2,w25,w3,w4,w5],[91,1,168,15,14,5,2,31,9,3,69,10,92,11,4,53,177,178,25,0])]
noncomputable def stop_G8x20:=[([w0,w1,w2,w173,w3,w5,w6],[91,1,93,94,11,8,14,336,15,2,3,81,10,7,13,5]),([w14,w19,w0,w1,w2,w3,w5],[91,301,1,11,22,5,6,300,9,12,10,15,7,4,34,21,8,94,201,95]),([w14,w12,w0,w1,w2,w3,w4],[92,91,12,1,10,3,8,5,14,6,16,2,18,7,29,17,28,38,95,108,93]),([w0,w1,w2,w166,w3,w4,w6],[91,1,95,93,4,8,3,36,341,11,2,25,59,21,7,9,13,5]),([w0,w1,w2,w3,w201,w5,w6],[91,97,74,1,7,96,21,6,10,15,13,8,34,14,19,20,16,41,42,2,3,5,109]),([w14,w35,w0,w1,w2,w3,w4,w5],[91,92,22,7,14,9,8,10,3,55,135,2,16,20,6,19,17,0]),([w119,w0,w1,w2,w3,w4,w5],[91,1,95,94,15,18,5,6,269,11,9,7,2,3,10,4,34,14,58]),([w131,w0,w1,w2,w3,w4,w5],[101,6,1,99,100,107,9,30,12,2,4,7,280,27,24,3,18,15,19,17,35,281,98,103,105]),([w98,w0,w1,w2,w3,w5,w6],[101,6,1,103,102,108,15,10,14,3,356,13,5,4,26,29,33,17,18,98,99]),([w15,w0,w1,w2,w27,w3,w4,w5],[91,92,1,32,10,3,11,180,15,9,2,8,14,12,7,4,19,22,54,0]),([w120,w0,w1,w2,w3,w4,w5],[101,96,1,6,95,12,100,8,107,18,7,15,99,98,103,112])]
noncomputable def stop_G8x21:=[([w0,w1,w2,w175,w3,w4,w5],[101,1,6,99,102,108,9,8,10,11,4,3,352,27,24,2,20,19,18,17,7,35,104,103,98]),([w9,w0,w1,w2,w46,w3,w5,w6],[91,97,7,14,13,4,96,127,10,57,8,39,3,5,11,16,40,19,20,17,18,0]),([w12,w0,w1,w2,w26,w3,w4,w6],[91,92,1,36,13,12,5,182,15,2,9,8,14,47,7,20,23,53,0]),([w0,w139,w1,w2,w3,w4,w5],[101,96,1,6,95,102,8,108,11,20,18,7,99,98,103,112]),([w0,w1,w2,w27,w3,w4,w5],[91,1,180,11,8,5,4,2,9,3,14,10,92,53,31,165,163,25,69,0]),([w15,w0,w1,w2,w3,w8,w5],[91,92,15,7,28,5,14,9,8,49,10,3,21,33,4,19,94,106,99,108,0]),([w30,w0,w1,w2,w3,w8,w5],[91,1,94,14,231,31,2,26,21,5,9,13,12,7,46,49,10,96,92]),([w111,w0,w1,w2,w3,w4,w6],[91,1,95,93,4,29,3,8,277,11,2,7,9,5,13,25,21,16]),([w10,w0,w1,w2,w3,w4,w31],[91,1,95,11,290,56,3,4,2,20,92,9,16,13,7,50,21,5,94])]
noncomputable def stop_G8x22:=[([w0,w143,w1,w2,w3,w4,w5],[100,1,102,99,107,9,8,11,10,4,24,23,3,314,27,2,18,7,19,35,104,103,98]),([w10,w19,w0,w1,w2,w3,w6],[91,303,1,11,36,3,8,302,2,44,13,7,4,34,21,6,93,202,95]),([w10,w14,w0,w1,w2,w3,w4],[92,91,12,1,10,3,14,5,8,4,6,2,29,7,18,28,16,38,95,106,93]),([w13,w0,w1,w2,w3,w4,w29],[102,8,1,95,100,106,9,11,2,3,26,32,92,7,17,4,25,49,94,93,97]),([w10,w0,w1,w2,w3,w4,w32],[102,8,1,95,100,106,2,11,4,9,5,36,92,7,18,25,51,93,94,96])]
noncomputable def stop_G8x23:=[([w0,w142,w1,w2,w3,w4,w6],[100,1,102,98,107,2,8,11,13,24,22,5,4,368,27,9,12,17,7,20,35,105,103,99]),([w9,w10,w0,w1,w2,w3,w6],[91,97,1,14,7,16,4,2,30,365,3,40,22,29,6,93,95,94,98]),([w15,w0,w1,w23,w2,w3,w4,w5],[91,92,1,22,10,3,11,181,15,9,2,6,16,26,7,4,32,52,17,0]),([w10,w15,w0,w1,w2,w3,w4],[92,91,1,10,4,3,8,5,28,14,6,2,29,7,33,18,16,38,95,106,93]),([w121,w0,w1,w2,w3,w4,w6],[92,101,106,12,7,2,9,8,1,4,14,20,6,18,98,105,104,99]),([w0,w1,w2,w3,w7,w5,w32],[91,1,94,15,220,18,2,11,34,5,9,48,7,13,4,42,53,10,96,92]),([w14,w0,w1,w2,w3,w8,w5],[91,92,12,7,14,5,8,9,49,21,10,3,28,15,4,19,94,106,99,107,0]),([w10,w0,w1,w2,w3,w8,w6],[92,102,7,100,1,2,8,12,106,97,4,29,93,15,14,20,51,96,94,95]),([w0,w1,w2,w3,w4,w183,w5],[100,97,1,102,99,8,106,11,7,94,26,4,33,19,17,103,105])]
noncomputable def stop_G8x24:=[([w0,w1,w159,w2,w3,w4,w6],[101,1,6,98,102,108,2,8,13,11,5,355,37,27,24,9,12,29,20,17,7,18,35,105,103,99]),([w30,w9,w0,w1,w2,w3,w5],[123,101,6,1,102,108,5,8,14,16,9,10,93,7,40,94,96]),([w30,w12,w0,w1,w2,w3,w4],[101,1,6,95,102,108,2,8,5,9,92,36,23,7,12,93,40,25,21,94,96]),([w134,w0,w1,w2,w3,w4,w6],[101,96,1,6,102,98,108,8,95,19,17,7,11,99,112]),([w0,w1,w2,w3,w181,w5,w6],[101,97,1,100,96,10,107,12,8,34,7,4,19,20,16,17,18,99,104]),([w11,w0,w1,w2,w3,w7,w6],[92,101,7,100,1,2,12,50,107,97,4,93,17,15,6,16,18,96,94,95]),([w0,w1,w2,w3,w7,w5,w31],[101,6,1,94,23,107,100,15,5,9,11,7,10,4,79,50,96,93,95,92]),([w0,w1,w2,w169,w3,w5,w6],[91,1,93,94,15,14,28,224,8,2,3,81,10,7,13,5]),([w0,w1,w2,w3,w197,w5,w6],[101,96,1,6,93,12,100,107,15,8,20,18,7,103,98,99,104]),([w0,w1,w2,w3,w198,w5,w6],[101,97,1,6,94,100,15,107,4,8,19,17,7,103,99,98,105]),([w117,w0,w1,w2,w3,w4,w6],[101,96,1,6,100,98,107,15,95,4,17,7,8,99,112])]
noncomputable def stop_G8x25:=[([w0,w1,w160,w2,w3,w4,w5],[101,1,6,99,102,108,9,8,10,11,4,3,353,27,24,2,33,19,18,7,17,35,104,103,98]),([w128,w0,w1,w2,w3,w4,w6],[102,8,1,98,100,106,2,11,13,6,5,247,4,27,24,9,19,7,12,20,18,35,105,103,99]),([w0,w83,w2,w3,w4,w5,w6],[100,1,125,107,2,8,9,11,3,24,10,271,5,4,22,12,279,14,17,35,103,105,104,273]),([w0,w1,w155,w2,w3,w4,w6],[92,100,12,7,102,8,2,1,9,106,4,29,20,6,18,98,105,104,99])]
noncomputable def stop_G8x26:=[([w115,w0,w1,w2,w3,w4,w5],[91,1,99,377,11,14,9,4,6,10,3,5,27,376,24,2,12,33,18,19,17,35]),([w0,w1,w2,w3,w4,w193,w6],[101,1,6,103,98,102,108,8,11,7,12,30,93,22,29,17,104,99]),([w0,w1,w23,w2,w3,w4,w5],[91,1,181,11,6,5,2,9,60,3,4,10,92,15,16,184,185,52,21,17,0]),([w0,w1,w150,w2,w3,w4,w5],[91,1,95,94,37,6,5,22,361,12,9,14,34,7,2,10,3,21]),([w11,w0,w1,w2,w24,w3,w4,w6],[91,92,1,12,13,5,14,8,2,170,15,9,4,19,7,20,23,53,0]),([w137,w0,w1,w2,w3,w4,w5],[91,1,95,94,33,8,5,22,288,6,9,7,2,3,10,4,11,25,21]),([w35,w0,w1,w2,w3,w4,w5],[91,1,135,14,16,5,9,2,3,12,10,92,8,6,190,191,40,55,25,19,21,17,0]),([w138,w0,w1,w2,w3,w4,w5],[91,1,95,94,32,8,5,18,268,6,9,7,2,3,10,4,15,25,58]),([w13,w37,w0,w1,w2,w3,w4,w5],[91,92,1,32,10,3,16,6,9,145,2,46,14,42,7,8,19,17,0])]
noncomputable def stop_D8:=(BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BL stop_G8x2)) (BL stop_G8x3)) (BN (BN (BL stop_G8x4) (BL stop_G8x5)) (BN (BL stop_G8x6) (BL stop_G8x7)))) (BN (BN (BN (BN (BN (BL stop_G8x8) (BL stop_G8x9)) (BL stop_G8x10)) (BN (BL stop_G8x11) (BL stop_G8x12))) (BN (BN (BL stop_G8x13) (BL stop_G8x14)) (BN (BN (BL stop_G8x15) (BL stop_G8x16)) (BL stop_G8x17)))) (BN (BN (BL stop_G8x18) (BL stop_G8x19)) (BN (BN (BL stop_G8x20) (BN (BL stop_G8x21) (BL stop_G8x22))) (BN (BN (BL stop_G8x23) (BL stop_G8x24)) (BN (BL stop_G8x25) (BL stop_G8x26)))))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x15 : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x16 : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x17 : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x18 : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x19 : K true stop_T stop_t 7 stop_D7 stop_G8x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x20 : K true stop_T stop_t 7 stop_D7 stop_G8x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x21 : K true stop_T stop_t 7 stop_D7 stop_G8x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x22 : K true stop_T stop_t 7 stop_D7 stop_G8x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x23 : K true stop_T stop_t 7 stop_D7 stop_G8x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x24 : K true stop_T stop_t 7 stop_D7 stop_G8x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x25 : K true stop_T stop_t 7 stop_D7 stop_G8x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x26 : K true stop_T stop_t 7 stop_D7 stop_G8x26 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LL stop_B stop_W stop_I7 stop_C8x2)) (LL stop_B stop_W stop_I7 stop_C8x3)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x4) (LL stop_B stop_W stop_I7 stop_C8x5)) (LN (LL stop_B stop_W stop_I7 stop_C8x6) (LL stop_B stop_W stop_I7 stop_C8x7)))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x8) (LL stop_B stop_W stop_I7 stop_C8x9)) (LL stop_B stop_W stop_I7 stop_C8x10)) (LN (LL stop_B stop_W stop_I7 stop_C8x11) (LL stop_B stop_W stop_I7 stop_C8x12))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x13) (LL stop_B stop_W stop_I7 stop_C8x14)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x15) (LL stop_B stop_W stop_I7 stop_C8x16)) (LL stop_B stop_W stop_I7 stop_C8x17)))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x18) (LL stop_B stop_W stop_I7 stop_C8x19)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x20) (LN (LL stop_B stop_W stop_I7 stop_C8x21) (LL stop_B stop_W stop_I7 stop_C8x22))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x23) (LL stop_B stop_W stop_I7 stop_C8x24)) (LN (LL stop_B stop_W stop_I7 stop_C8x25) (LL stop_B stop_W stop_I7 stop_C8x26)))))))
noncomputable def stop_G9x0:=[([w0,w1,w2,w3,w4,w29,w6],[93,95,15,14,249,17,27,91,11,41,1,2,3,4,49,6,148,112,104,0]),([w0,w1,w2,w3,w4,w7,w5,w6],[97,94,11,16,7,1,27,91,39,6,10,13,15,156,93,96,0]),([w17,w0,w1,w2,w3,w5,w6],[93,94,4,8,6,1,91,16,14,259,2,15,9,11,34,21,3,151,0]),([w10,w0,w1,w2,w3,w4,w5,w6],[92,7,36,4,13,148,2,16,8,91,6,95,15,1,98,11,93,0]),([w0,w1,w164,w2,w3,w4,w5,w6],[92,100,76,12,30,102,95,106,94,99,96,146,0]),([w13,w0,w1,w2,w3,w4,w5,w6],[92,7,26,32,10,146,9,16,11,91,8,95,6,1,99,94,0]),([w13,w0,w1,w2,w3,w4,w5],[11,146,32,9,10,5,16,92,26,91,8,95,1,6,2,7,4,94,96,25,19,21,17,105,0])]
noncomputable def stop_G9x1:=[([w71,w0,w1,w2,w3,w4,w5,w6],[100,11,1,102,106,2,9,6,3,176,39,10,5,4,32,166,61,8,15,12,75,29,41,42,35,144,109,103,112,105,98,104,99,174,0]),([w11,w0,w1,w2,w3,w4,w5,w6],[92,7,23,4,13,154,2,14,8,91,6,95,15,1,98,11,93,0]),([w0,w1,w2,w3,w4,w8,w5,w6],[97,94,15,14,7,1,61,91,8,24,10,13,11,151,93,96,0]),([w0,w1,w2,w62,w3,w4,w5,w6],[91,1,15,239,2,4,6,9,8,3,10,240,5,12,241,27,61,19,20,41,42,35,102,144,103,112,105,98,104,99,242,0]),([w81,w0,w1,w2,w3,w4,w5,w6],[102,8,1,100,106,2,9,6,3,189,10,15,5,4,183,27,61,11,77,26,19,20,41,42,35,125,109,103,112,105,98,104,99,162,0]),([w66,w0,w1,w2,w3,w4,w5,w6],[91,1,8,338,2,6,11,9,3,10,323,5,324,57,27,61,102,83,47,12,19,20,41,42,35,106,101,112,103,98,105,99,104,325,0]),([w9,w0,w1,w2,w3,w4,w5,w6],[97,94,14,16,7,4,1,91,8,6,10,13,158,96,37,57,93,0]),([w12,w0,w1,w2,w3,w4,w5,w6],[92,7,36,23,13,141,2,11,8,95,15,91,6,1,98,93,0])]
noncomputable def stop_G9x2:=[([w18,w0,w1,w2,w3,w5,w6],[93,94,4,8,6,1,91,14,16,225,2,15,9,11,25,21,3,156,0]),([w11,w0,w1,w2,w3,w4,w6],[11,154,23,2,13,3,14,92,91,4,6,95,1,8,9,7,15,93,97,12,25,20,21,18,104,0])]
noncomputable def stop_G9x3:=[([w15,w0,w1,w2,w3,w4,w5,w6],[92,7,32,22,10,152,9,11,8,95,15,91,6,1,99,94,0]),([w0,w149,w1,w2,w3,w4,w5,w6],[92,101,71,76,26,100,95,107,94,99,96,153,0]),([w0,w1,w2,w3,w4,w5,w31],[94,4,287,16,95,33,2,91,20,11,6,1,15,5,50,8,21,9,153,105,0]),([w19,w0,w1,w2,w3,w5,w6],[93,94,11,8,6,1,91,14,16,2,297,15,9,4,34,21,3,158,0]),([w9,w0,w1,w2,w3,w5,w6],[8,6,1,7,10,13,2,4,158,91,14,16,97,9,94,3,37,93,57,96,40,19,20,17,18,0]),([w12,w0,w1,w2,w3,w4,w6],[8,6,1,2,13,7,92,3,12,36,23,141,91,37,9,95,93,97,25,20,21,18,104,0]),([w16,w0,w1,w2,w3,w4,w6],[93,95,14,16,4,342,27,91,6,1,3,2,44,47,11,21,141,112,104,0]),([w80,w0,w1,w2,w3,w4,w5,w6],[101,6,1,100,107,2,9,8,3,192,10,11,5,4,191,27,24,15,14,62,12,19,20,17,18,35,200,103,112,105,98,104,99,190,0]),([w0,w1,w89,w2,w3,w4,w5,w6],[101,6,1,102,108,2,9,15,3,186,39,10,5,32,185,37,24,62,44,26,8,29,17,18,35,144,109,112,103,98,105,99,104,184,0]),([w70,w0,w1,w2,w3,w4,w5,w6],[91,1,6,200,2,8,15,9,3,24,10,375,5,374,37,27,80,44,26,19,20,17,18,35,144,125,112,103,98,105,99,104,370,0]),([w74,w0,w1,w2,w3,w4,w5,w6],[102,107,1,6,2,9,11,39,3,313,10,5,4,32,312,24,15,8,80,12,29,17,18,35,7,103,112,105,98,104,99,311,0]),([w0,w1,w2,w3,w4,w5,w32],[94,4,267,14,95,18,27,91,11,42,1,2,15,5,51,6,9,146,105,0])]
noncomputable def stop_G9x4:=[([w0,w1,w2,w94,w3,w4,w5,w6],[102,8,1,101,108,2,9,11,3,159,24,10,5,22,163,57,27,77,47,12,19,20,6,17,35,106,109,112,103,98,105,99,104,165,0]),([w0,w1,w2,w3,w8,w5,w6],[11,151,14,3,13,21,9,31,91,15,1,49,94,2,97,4,7,10,96,93,12,20,51,0]),([w99,w0,w1,w2,w3,w4,w5,w6],[102,93,96,8,1,11,100,106,94,97,151,0]),([w0,w1,w163,w2,w3,w4,w5,w6],[92,100,73,47,31,102,95,106,93,98,97,148,0]),([w14,w0,w1,w2,w3,w4,w5,w6],[92,7,12,22,10,153,9,14,8,91,15,95,6,1,99,94,0]),([w127,w0,w1,w2,w3,w4,w5,w6],[92,101,71,76,30,102,95,108,94,99,152,96,0])]
noncomputable def stop_G9x5:=[([w0,w1,w2,w3,w4,w195,w5,w6],[101,94,6,1,93,102,8,108,37,3,103,158,0]),([w67,w0,w1,w2,w3,w4,w5,w6],[100,15,1,101,107,2,9,8,3,179,24,10,5,4,12,22,27,30,178,6,75,19,17,35,106,109,103,112,105,98,104,99,177,0]),([w97,w0,w1,w2,w3,w4,w5,w6],[101,93,96,6,1,15,100,107,94,97,156,0]),([w0,w1,w2,w3,w4,w28,w6],[93,95,11,16,274,29,2,91,19,15,6,1,3,4,48,8,21,154,112,104,0])]
noncomputable def stop_G9x6:=[([w14,w0,w1,w2,w3,w4,w5],[11,153,22,9,10,5,14,92,91,6,95,1,8,15,2,12,7,4,94,96,25,19,21,17,105,0]),([w0,w1,w2,w3,w7,w5,w6],[11,156,16,3,13,34,9,91,15,6,1,48,94,2,97,4,23,7,10,96,93,12,50,18,0]),([w76,w0,w1,w2,w3,w4,w5,w6],[102,8,1,101,106,2,9,3,329,24,10,15,5,4,22,330,27,11,6,83,26,19,20,17,35,103,112,105,98,104,99,331,0]),([w126,w0,w1,w2,w3,w4,w5,w6],[92,101,70,73,31,102,95,108,93,98,141,97,0]),([w0,w61,w1,w2,w3,w4,w5,w6],[101,106,88,1,2,9,39,24,3,236,10,5,4,32,22,12,7,237,8,6,29,17,35,103,112,105,98,104,99,227,0]),([w0,w148,w1,w2,w3,w4,w5,w6],[92,101,70,73,44,100,95,107,93,98,97,154,0]),([w10,w0,w1,w2,w3,w4,w6],[11,148,36,2,13,3,16,92,91,4,8,95,1,6,9,7,15,93,97,12,25,20,21,18,104,0]),([w15,w0,w1,w2,w3,w4,w5],[8,6,1,9,10,7,92,5,32,22,11,152,95,91,15,2,4,94,96,25,19,21,17,105,0]),([w30,w0,w1,w2,w3,w4,w5],[94,95,14,16,40,228,2,91,8,6,1,5,12,26,11,25,21,9,152,105,0])]
noncomputable def stop_D9:=(BN (BN (BL stop_G9x0) (BL stop_G9x1)) (BN (BN (BL stop_G9x2) (BN (BL stop_G9x3) (BL stop_G9x4))) (BN (BL stop_G9x5) (BL stop_G9x6))))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
theorem stop_C9x2 : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x3 : K true stop_T stop_t 8 stop_D8 stop_G9x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x4 : K true stop_T stop_t 8 stop_D8 stop_G9x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x5 : K true stop_T stop_t 8 stop_D8 stop_G9x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x6 : K true stop_T stop_t 8 stop_D8 stop_G9x6 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LL stop_B stop_W stop_I8 stop_C9x1)) (LN (LN (LL stop_B stop_W stop_I8 stop_C9x2) (LN (LL stop_B stop_W stop_I8 stop_C9x3) (LL stop_B stop_W stop_I8 stop_C9x4))) (LN (LL stop_B stop_W stop_I8 stop_C9x5) (LL stop_B stop_W stop_I8 stop_C9x6))))
noncomputable def stop_G10x0:=[([w0,w1,w2,w3,w4,w5,w6],[11,109,14,16,2,3,5,95,27,4,1,10,93,6,7,24,9,15,12,19,20,17,18,35,94,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 53 (rfl)


def target (x : Fin 7 → Bool) : Bool := Nat.testBit 311926800946425900236144802599017179304 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stop_T
theorem graph_eq_T : stop_T = 311926800946425900236144802599017179304 := rfl
theorem graph_0 : bit ⟨0, by omega⟩ graph = false := by decide +kernel
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl

theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graph := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)

theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  have ng : nrm true graph = graph := by
    change (if true && bit ⟨0, by omega⟩ graph then neg graph else graph) = graph
    rw [graph_0]
    rfl
  rw [ng] at out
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

theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] stop_T L) :
    ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

open PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [16, 0]⟩, ⟨.and, [17, 15]⟩], 18⟩

theorem witnessMono : Monotone2 tableWitness := by
  simp [Monotone2, tableWitness]

set_option maxHeartbeats 0 in
theorem witnessEval : ∀ x : Fin 7 → Bool, tableWitness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem mainProof (s : ℕ) (h : HasCircuitSize 7 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  by_cases h0 : C.gates.countP isNot = 0
  · refine ⟨C, ?_, hs, correct⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := legal g hg
    refine ⟨?_, hlen⟩
    have hng : isNot g = false := by
      cases h' : isNot g
      · rfl
      · have : 0 < C.gates.countP isNot := List.countP_pos_iff.mpr ⟨g, hg, h'⟩
        omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    rcases hop with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · simp [isNot, h3] at hng
  · have hpart := countP_part isNot C.gates
    obtain ⟨k, hk, run⟩ := physical_true C legal correct
    have hge : 11 ≤ k := by
      by_contra hlt
      exact excludes (u:=true) (L:=11) stop_L k (by omega) run
    have hsz : tableWitness.size ≤ s := by
      have hlen : tableWitness.size = 12 := rfl
      have hcsz : C.size = C.gates.length := rfl
      omega
    exact ⟨tableWitness, witnessMono, hsz, witnessEval⟩

end PEqualNP.Outside.L_meta_114706

theorem PEqualNP.Outside.L_meta_114706 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311926800946425900236144802599017179304 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311926800946425900236144802599017179304 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) :=
  PEqualNP.Outside.L_meta_114706.mainProof

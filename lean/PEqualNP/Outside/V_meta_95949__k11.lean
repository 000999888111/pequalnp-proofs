import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95949__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x555377777777777055537777777777705553777777777770555377777777777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x757077707570777777777777777777707570777075707777777777777777777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x5550fff0f5f0fff0555ffffffffffff05550fff0f5f0fff0555ffffffffffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x777077707770777377737777777777707770777077707773777377777777777
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x555077707570777055537777777777705550777075707770555377777777777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (15, 13), (15, 14), (46, 14), (19, 17), (49, 17), (19, 18), (23, 21), (53, 21), (23, 22), (27, 25), (57, 25), (27, 26), (60, 28), (31, 29), (61, 29), (31, 30), (62, 30), (35, 33), (49, 33), (35, 34), (39, 37), (53, 37), (39, 38), (46, 38), (43, 41), (57, 41), (43, 42), (46, 42), (46, 44), (60, 44), (47, 45), (61, 45), (49, 48), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (57, 56), (60, 56), (59, 58), (62, 58)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 15, 15, 46, 19, 49, 19, 23, 53, 23, 27, 57, 27, 60, 31, 61, 31, 62, 35, 49, 35, 39, 53, 39, 46, 43, 57, 43, 46, 46, 60, 47, 61, 49, 51, 53, 60, 55, 62, 57, 60, 59, 62]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 13, 14, 14, 17, 17, 18, 21, 21, 22, 25, 25, 26, 28, 29, 29, 30, 30, 33, 33, 34, 37, 37, 38, 38, 41, 41, 42, 42, 44, 44, 45, 45, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa27aa65a
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00f0f0f0f0f0f0f0f0ffffffff00000000ffff0000ffff0000f000f000f000f000ccccccccccccccccaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23d486
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfa3fe07f81f0af3e3c7c71ccffffffd52500ffe8897ffe00aa3e207c01c0cc9776eadbff55f1dfbbfeff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc07f81f00f3c3c7c71ccffffff800000ffc0007ffe00003c007c01c0cc83326249aa0030cd99b655
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (76, 12), (15, 13), (77, 13), (15, 14), (78, 14), (19, 17), (19, 18), (23, 21), (85, 21), (23, 22), (27, 25), (27, 26), (92, 28), (31, 29), (93, 29), (31, 30), (94, 30), (67, 65), (67, 66), (76, 68), (71, 69), (77, 69), (85, 69), (71, 70), (78, 70), (76, 72), (75, 73), (77, 73), (75, 74), (78, 74), (83, 81), (85, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 76, 15, 77, 15, 78, 19, 19, 23, 85, 23, 27, 27, 92, 31, 93, 31, 94, 67, 67, 76, 71, 77, 85, 71, 78, 76, 75, 77, 75, 78, 83, 85, 83, 85, 92, 87, 94, 92, 91, 93, 91, 94]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 14, 14, 17, 18, 21, 21, 22, 25, 26, 28, 29, 29, 30, 30, 65, 66, 68, 69, 69, 69, 70, 70, 72, 73, 73, 74, 74, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 90, 90]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3ace65e2
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f0ffffffff0000000000000000ffff000000000000ffff0000ff00ff0000000000ff00ff00cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaf0f0f0f00000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23c8d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xafaafe7ce7ccffffffd44540fff0107ff800fd0fca7f07f0d65d65ebbebf72f73dbbfbbfafaafe544540
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7807e7ce7ccffffff800000fff0007ff800f80f807f07f0c64c6162962a30331c99699507807e000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(76, 12), (77, 13), (49, 17), (53, 21), (85, 21), (57, 25), (60, 28), (92, 28), (61, 29), (93, 29), (49, 33), (53, 37), (57, 41), (60, 44), (108, 44), (61, 45), (109, 45), (49, 48), (53, 52), (60, 52), (57, 56), (60, 56), (76, 68), (77, 69), (85, 69), (76, 72), (77, 73), (85, 81), (113, 81), (85, 84), (92, 84), (92, 88), (93, 89), (121, 89), (113, 97), (108, 100), (109, 101), (117, 101), (108, 104), (109, 105), (121, 105), (113, 112), (117, 116), (124, 116), (121, 120), (124, 120)]
def r1sG : List Nat := [76, 77, 49, 53, 85, 57, 60, 92, 61, 93, 49, 53, 57, 60, 108, 61, 109, 49, 53, 60, 57, 60, 76, 77, 85, 76, 77, 85, 113, 85, 92, 92, 93, 121, 113, 108, 109, 117, 108, 109, 121, 113, 117, 124, 121, 124]
def r2sG : List Nat := [12, 13, 17, 21, 21, 25, 28, 28, 29, 29, 33, 37, 41, 44, 44, 45, 45, 48, 52, 52, 56, 56, 68, 69, 69, 72, 73, 81, 81, 84, 84, 88, 89, 89, 97, 100, 101, 101, 104, 105, 105, 112, 116, 116, 120, 120]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [67333226499084]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x5493b732
  | 6, 0 => 0xc3e03a5073bf584e33d087b3328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c11111111111111111111111111111111cccccccccccccccc00000000000000033333333000000003333333300000000cccc0000cccc0000cccc0000cccc000300030003000300030003000300030008888888888888888888888888888888b0303030303030300000000000000000
  | 0, 1 => 0x3030303030303030303030303030303cccc000000000000cccc0000000000033003300330033003300330033003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x43871564381a5639871564387656
  | 7, 0, 0 => 0x4387156
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb3e7bfb7af6e848c26860c1ffffff050a4fffe103ffd6cfc9fe4fafff28d9c6e9e3c35edcf65e7cfacf9efc14293
  | 0, 1 => 0x130610121424fc9840faf5b39dbc6f9f3e3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30e18737af6fe48e27e60c1ffffff000003ffc003ffc00f80fe0f80ff00000001e3c306dc76067cf8c3861c00000
  | 0, 1 => 0x33c79e321424f80000f800031c38631f3e3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

def isoMv_111 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_iso isoMv_111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (76, 12), (15, 13), (77, 13), (15, 14), (46, 14), (78, 14), (19, 17), (49, 17), (19, 18), (23, 21), (53, 21), (85, 21), (23, 22), (27, 25), (57, 25), (27, 26), (60, 28), (92, 28), (31, 29), (61, 29), (93, 29), (31, 30), (62, 30), (94, 30), (35, 33), (49, 33), (35, 34), (39, 37), (53, 37), (39, 38), (46, 38), (43, 41), (57, 41), (43, 42), (46, 42), (46, 44), (60, 44), (108, 44), (47, 45), (61, 45), (109, 45), (49, 48), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (57, 56), (60, 56), (59, 58), (62, 58), (67, 65), (67, 66), (76, 68), (71, 69), (77, 69), (85, 69), (71, 70), (78, 70), (76, 72), (75, 73), (77, 73), (75, 74), (78, 74), (83, 81), (85, 81), (113, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (121, 89), (91, 90), (94, 90), (99, 97), (113, 97), (99, 98), (108, 100), (103, 101), (109, 101), (117, 101), (103, 102), (110, 102), (108, 104), (107, 105), (109, 105), (121, 105), (107, 106), (110, 106), (113, 112), (115, 114), (117, 116), (124, 116), (119, 118), (126, 118), (121, 120), (124, 120), (123, 122), (126, 122)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 76, 15, 77, 15, 46, 78, 19, 49, 19, 23, 53, 85, 23, 27, 57, 27, 60, 92, 31, 61, 93, 31, 62, 94, 35, 49, 35, 39, 53, 39, 46, 43, 57, 43, 46, 46, 60, 108, 47, 61, 109, 49, 51, 53, 60, 55, 62, 57, 60, 59, 62, 67, 67, 76, 71, 77, 85, 71, 78, 76, 75, 77, 75, 78, 83, 85, 113, 83, 85, 92, 87, 94, 92, 91, 93, 121, 91, 94, 99, 113, 99, 108, 103, 109, 117, 103, 110, 108, 107, 109, 121, 107, 110, 113, 115, 117, 124, 119, 126, 121, 124, 123, 126]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 14, 14, 14, 17, 17, 18, 21, 21, 21, 22, 25, 25, 26, 28, 28, 29, 29, 29, 30, 30, 30, 33, 33, 34, 37, 37, 38, 38, 41, 41, 42, 42, 44, 44, 44, 45, 45, 45, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 65, 66, 68, 69, 69, 69, 70, 70, 72, 73, 73, 74, 74, 81, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 89, 90, 90, 97, 97, 98, 100, 101, 101, 101, 102, 102, 104, 105, 105, 105, 106, 106, 112, 114, 116, 116, 118, 118, 120, 120, 122, 122]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [131354981368065]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 6
  | 5 => 30
  | 6 => 301
  | 7 => 1272
  | 8 => 879
  | 9 => 53
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf2dedd10d76ffa0fca5dd3a881e87a9e358997901d876a05
  | 5, 0 => 0xf1e5abd1e04271dde01956ffdf33b1f0d9d9a077c66b5ce4af843255a4e60ca4a4660edca14966c09c923b928d4b2e948abaf26c8004c9256cd977d5649b9cf261bb545c5bd3bbb5567c724e4af3c58a4aa07414493304053d5a0ea532aa85332ee170482659e1d325985ecc1929013513d1b7ce09471d3d
  | 6, 0 => 0x399af94c37b3e816378acd383701c37136adf5eb3677c24135f8d7a935a8f03d33f1865430d6b87e2f4b06692e6a66262c81572b2c0753bf2ba2eca82a7e3b092a70af6229e6342c293cd0a327d374e2275e69d927219b93270776a425c5d99d2557077e240c3ef223f0de3123afab3b21a5e808218f4e042015eada1f912f281f0084251c5dc969190f8dba1868d6c4182e929117f6bf5a17895ea5174d9f63165a22ca149a98191471549f133958aa12e73b9d12d3218a1219950b119ff85f1162a4900f084a8a0e4719da0dfcbf890cf95e9b0c88da480abebd790a6f7c3c07591e8e03ccde9202ebf57e0265172f01cea96701c6b5520093972600615be1
  | 6, 1 => 0x71fb1f466f8cf22c6f0c42f26eb4c2316e8f94926e794ea06d35a4856cbd70ba6afd541868e7011167e64d5c67635f41672082c9647f93ff643a088463a432ca620b9b7461e1661361ca3a3c606c24f6603661845e4ce9635e2c31db5e0cd01e5d4cfeba5d1ca47d5a86886b59229b65591270ca5834392855fb65e155bbacd755b6531655aaa5b4557bc2dd555f49e253e08d55537a9cea5351820c51bfabe351b3050a4e58bd554dfc07c54d1bba1d4a219f004a0941ff4a055ad64934f96548cbd6e945f8bd4a439f99a24339d7884205d4a241d209e3413e90f43e9ee6143e6ee3d23e26f28a3c6d37a63b7cfd013a59793b3a221e0b39e3f0e039b50e09
  | 6, 2 => 0xaad278b9a9ee280ba84f9600a78f783ca6960f86a64eed4aa64e11bda564b360a46d8f29a447695aa0f7a3e3a0a47a3ea04683b39e9ca4789da68dac9c7a7c559b082b189ae1b17699c75e4b95b51e5f95ac693795932e60951ba5a99358d8f290e378e890911f688f8f041e8f1381a88eefcc858cf978fa8cdb9e198c751f148c4673b38b72df238a66390d8a1bfb6c89aea80f8929bcf088a6d7628881c150879c83188756b36887405ad1860263378596156383e94b7483c4eab383adb06b8330e7f6803451688003c7d47ef2eae97cf13d297bf376b17a2c121779444e7078a0d85277d3ef5c7693e4cc75f58a6975c1df26746d00ce7427aa847353ede0
  | 6, 3 => 0xd87d8454d8397c1bd7c66029d619f600d6039372d2b86ff0d1d79339d12d4ba0d0c50966d0899043cff5ec56cf6a1735cd0ccd77cc151a8cc9ba3aafc9672347c8d963bdc81402f9c7cb0610c797fd3ec7611707c6ffbb24c65ac72cc391d627c2ae8254c24a76d3c0b042f1c0413afebf557c39bef7d7aabe765947bd6ee8dcbcd11f7dbc752b85bc6b2f12bc1dd613bb4b92d2bab807bab993056db96108cfb8b8ccfeb712ecb5b65c0daab56965c1b4831ad3b35d0ba9b2b15729b1b6fd72b0cdc632b0b35f9aafad2578af758686af682b3aaf3e0069af16ce87aec3dffaadb88472ad5401d0ace8297face76c66ac3685f1ab91bb91ab83590aaaf666ca
  | 6, 4 => 0xfed3f6a6fe72cd19fdfc59f3fcb55e38fba917aafacafd0afab8239ffaae2195fa01d6cef97d3e9af94e8d64f9277ad9f84eb5bcf83bd81bf7cfddcaf7473307f67969d6f490ecd5f3f014b7f38416b5f248ef08f21a4f18f1b466e6f01c0920efe25732eee14071ed040e66eb6ea8f7e885b9b8e86a3224e8271e1be7f35db4e7976429e704dad0e62fe16ce519edffe4c02f8de31093bde11f1158dfb27aa1df4548b4ddb586dadd6b305ad9e9d8e9d8eea3f2
  | 7, 0 => 0xdac49500d61f9050d16c5540cfbda060cd661dd0cd1af350ccb350e0cc30c690cbde4070c51f0e90c50b1400bfe21200b7efc6a0b3918cf0af3449f0ae7b09c0adc7d3b0ab011aa0a7bd84b0a788b8d0a6e173a0a43a2c80a35e04f09ec861709e9875309c381c909a77f170975d7d208ec67830891d3ec086627850822b4a307b3f6a506e6829306cc46b506702c4b064302cb06088b0005e344cc05af99e504fe885e04e6c9e204d91a4104c274a204bc7839046f8424046a124404264fdc0409a9b20407a16f0403415803c5e4de038a21240307533202d6b59702b8894002a8b1740220a75201db182601d09aaa01c0a2e700e3454100ddacaa00bd3370
  | 7, 1 => 0x1ae869901a64ce491a48036e1a420dc519feddde19b0e46b193520121931313f19233267190ee44f19011df918a97400184bb686182e9291182def231827dd8517f3691517a5ba361791d5471771e381171991a816f6879e166a7183166030cc164c7bca162cf8f715f386a315e1007b15c963171590fb7615568145152fb4ee14e9bf2214d616cd14bc4ede14a8a98514824db9147b83d4147650d0146ac20b1423d817137d159a12e27198127d75521268587c125300e0124f85dd12413e111217d2181216c99f1202fb401138383f11352a1410ffd79210c2f50510a3f0e51019c3b40feb943f0fbda5f70f4e2c5a0e99d5ab0e6fa2b50e4c1ac50e150fb0
  | 7, 2 => 0x26ef8f6226dc207426bde4b6267a268c266d1289260dfeb82604191425b8ea7e254d36b02546011d252bac0a25209d8b24fa888324f4c5d324b24da0249ed5922482285d2460eddc241b42532413eee123ee75f823daaaca232c10cd22b6e41b2290d0282240ad0f22324d6c221fe48121b0ac8821955250214d4358212bc77e20d44a1520d31e3f20a9d5a320a3afea2086e9f0207c9ad72014f6c61fde259f1ed7b4ba1ec5cdd51e99ebb21e3357a31e324d7f1df8bd821de90d781dd253aa1d59316e1d4786361d3c2d0e1caf01861c8b86761c463f541c1b4f211c0a08131bf5e1041be51b771bda33fb1b7bc6221b7574581b64bb391b503c711b129678
  | 7, 3 => 0x347ab70e34756476344a79b03437b0023422af8e33a2557d339ee5ab3397423e3374073f335a973e331534613300eb4d32f7a626328181fc313e1e96312a565330c1874830c0c03f309b521930773b9f2fa1bc442f89be502f45eb3b2f3605002f2ce4cc2f0fa6db2ed47f692ecdeb442ebc2b892ea2529b2e50538c2e44bd4a2d88abe32d59d1b12cfdc6012cdeb6c02cc663a72cc355ff2c9d4c3b2c7ea1cf2c5edd722bff948a2bc41b672bb7946e2b30777a2aaf75172a9d14172a994cca2a991a5d2a4e6ff52a3bebea29e3487529cee35129a8c95829947f062983d35f28e7344628c02a9c28ab0abf2891e9e2287b3a162766bed8274327e326fac46d
  | 7, 4 => 0x428bfec1427e15eb424d1e514243489a422a4e42421dfd1941e9cf8041d2ae974159779941353852407c88214062af3140383abf3ffabab13fdd0bb93f8b19773eb2c0243eab433c3e5784fc3e4b1ee13e43a00d3dfef4a93da1925e3d6d90453d60f7483d57ec1e3d5008e73d46296d3d4283243cabcc2d3c6fcc513c228b473c1db8d93c14db1f3c0edef13bec55933bdd40a63b472e163a5f4bcf3981c7e7395d73d239529d4538f011fe38e7f62038c9555638bc87af38a5bb7e386257c03816df63375336a036e85c4c36c2c610368252be367e3a47366f70bd36463192364414c635cd2ae73566df373524640d35001e8d34fd8f9434fbbb38347febe2
  | 7, 5 => 0x5135259f50642c95501468924fdeef984fdc9dd44fadfde44f95f2914f71f5624f4815b24f3dc68f4efcab694ef6cfcb4ebea1d94eab5d3f4e73590d4e6690584e1cfbd54deb8f024dc7df584d9065bf4cd6719a4cc8cfa34cbe08404ca853ad4c83a5fa4b88e3244b5109ff4b34d0164af02cde4ac5b9a74a5f063f4a0fa38049da3a1a4982a83a48eba98648d1af4748471d16483af84e4831d79c47dec64c47cde188477140ec47690df246d8366846c385fb4654c25f46087b5945f2502c45870c80452b12f544a572a6449cab7f446036eb43c3903843bf7c6a43ba12fe437bfa0f4361a93f4345535f42d1ef4d42aa1d8c42a1b503429ca7b4429b78f2
  | 7, 6 => 0x5e4e3aab5e2745f25e2680a25e21f32a5e0fe69e5e0501665da43b845d81b6995d3e69435d343a3d5d2738d75d19a6835d0f88c95ccfc7e25c8767fb5c23f9da5bf685265bf3cfaa5bc0aead5b5bdba75b2f385c5afa0c7f5a968c415a25d20559ff99ab59c7dc1a59b96e7759b50b98595f39e257efe95c57a1ecae5795859a577cac46573ac32c5710ed665691c8b05660ed8c5605882e55e8acb955e5f96d55da6e0c55cf86e755638c9654b7c9be548979ee5489188854357bce5428944e53fe502253e2c52953be1ef953ba0d83533f520a530a68ee52d7d2a452c24d4252b0354c5281be2b5252886e521644bd51991d10519206525155cf11513fe7ec
  | 7, 7 => 0x6cbd70ba6c3955c36bf6889f6bdbbe3f6bc734426b34f9f16b181bb96a42d5ae6a31dc946a1c891469bdf3a76983ba1369507cea68afb552689b9a466863a4fe682ad14c6806b26467dfe6db67daed8f679e9220679d2e7c6788b5196760805467607f7d674555e266e53e0866981f40662f67c7661f768865dba49165a3f96a65a1aa9e6524d4b46501cb2c6501abaa64eccd5a64e4a61b64b2fce3647e4f7463f6989a63c9abfd6357459a6356c69d6305415162f9242362e9a1cf62c01f2c629bae856293a9b2626b66f56214d49561f8f8dc61e40c2161b8fef361a56128617bcd02617088555fe8db155fad65a15f722f0b5f6258335f57bf115e7d1d82
  | 7, 8 => 0x77fb844e77e4a88d77a84a147791103577322ee876e5fd0376ba1dcf768497d9763607fb75fe789e75fc859075d861e675c2415d75ae762f75a260a675904a58758401bd7570a5497565c008753c5f71746f70fc7419139d73fad5ba73d184fe73a42ebe73a361e8737fd95e73691db5733726b0731dec597318b35072edbd6672882a87727fd650725cb801724f3936722e46e57215fc857205036b71f9328571f0a601713e2b82708c04e0705a60a270509656703ee753703d20ac701c65847001187e6fabdfc36f33a72b6e7d88a06e295eb96e1597c36e0dacae6e0811ec6dfd889e6def1a866de910696dbbe2b16d5bcc216d59ea0a6cf2899a6cda8383
  | 7, 9 => 0x83d8973a83d55b4e83c1538f8395fa128327345183134f6282af60f1829ee12382483f67822613d18216c63e81f99a1681e943e78112bd1980d97af480b0623380a9af2980a9088980980f6f805cd3f8803ec2fe803e318b802d20f97fefb15a7fd841517f7740317f480f877f47980f7ebd748f7e738c597e36f1407e0913087dc6b32f7d96e0037d6c15fc7d58310d7d4c2e8a7d24ddf47cc9d9287c9432f17c43f8007c0a59c07b8f630f7b6994847b5075fe7b3f20127b2fabfa7acbba4c79e783ce79bc33b479a807f8799316cc79919ed3795a81387959983a79459270793f96427907e91678804a33787ae267786ac26e784384be78324c66782b8e56
  | 7, 10 => 0x92857c2b9258b86491f3e75691e8810f91d10b0191b24d65918535209131ed279103144590faa97290e37b618fd9f7068fa5c91d8f9568fc8f156fc48e8686628e4a8ecf8e112fb38deb1aab8dbcef368db6af748db1fc998da15e9c8d74700b8cf3e6278cdeb5358cdb24c18c384a368c2d62ba8bc699bc8bb7e9f88ace89978acbce7e8a8ae99c89da4aa789a4f14a89457478893753b28881c1508822531b881f9cfd8811e9d5880cee8687ef607b87e64047876d5073875cc5a7875bae1686f2950e86d07f6f86a01717868e905285b8c62d85a3ed95854c6f8385325e8684b54a5f8496e31e848f919484798d2a847892e484554d61842f236c83e9d2f5
  | 7, 11 => 0x9df8ec069dbfc3e49d73891e9d405fc69d1992669d090d1a9ce38a169c8743729c542b6c9c2f45089bfd82819bcbe6119b08c4ca9b02a3d69a5a1d339a552cae9a4ca72e9a1ae87b99f0740999d9713899bf2c9199bba7e6993a63059934579e990027f898b6c5099865aac098617bec97ff7f5a97f641b797ed280797ed1a8297acbdb1979656a297457b0a9736a2a597047a5c96a4f5d996793e0b965daa89964e82d895cb0c1a958dde639564f45795513026954d96bb954796e2951e7c0494ef992d94b41c9b9441a4b7941c5565940bb4d0940b710d9400899193c53f13938c4e49937d20e093646bf09358d8f29347b7de92ee733a92ac29d2928f3749
  | 7, 12 => 0xaa1d5a1ca950abe9a93a1933a8bf5a80a8984b13a89574a1a890d603a87d2b2fa86871caa8564541a84eb3eaa815e587a7b02b46a79cf0cba78f783ca76f1c46a75b79efa73b2015a6c8a831a6bcdd1ba669b70fa658e28ba6240787a5c41861a583ab8da56799aba5131d6fa50c7fa5a4cde5cda46f8489a4655b54a454e127a406620da3daa2e6a398e659a2d4b0bba29e7d11a2939595a28b41fda1d88848a1c4a359a18251f9a17d8512a133486ea12ecd69a11191f4a10d89dca0c294faa0b6ecefa0801229a07ca705a044e1929f65b8af9f0ceef39ef5815a9ed45f539ed1e51f9ebf4db09eb96a409eb466349e5a14da9e57715f9e36c5729e1361a7
  | 7, 13 => 0xb5d53badb5c7e7f4b5a4d64fb55bb435b53f91e8b52170ecb4c0b705b45d2689b42830c0b39f7f8cb36ec44cb33ac233b332d2fdb2fb50d6b2f2f8aeb2df2d80b2de4f3db2cd8a91b218955db1c24a7fb1743c21b15d7dc9b1227ec1b11cd10cb10e4bb6b0f637fbb0e530d8b0b64e01b099d506b07fffe4b07dc9feb07466e9b06b73f1b03607c1b01b0840afef0e18afa095e0af153b88aef5e838aeb5280eaea20834ae9c01abae536968ae46bcf3adc0bf04ad6b499bad2f44b9aced902eace7d2ddacdeb50eaca10ca4ac9d4b7eac6a90f3ac5bd2c7ac52b293ab8d39dcab3b19a6ab1a4f76aafa63baaaf666caaaa44f9baa685ef1aa47e8fcaa336f99
  | 7, 14 => 0xc1ef4465c18a3427c18604b2c1609695c15dddcdc13f36dbc0c99b53c07bc497c06d72acc047c27ec01dacb4bffec577bfc77b96bfba1f23bfa157babf7493a8bf2271b4beb14a20bda6d551bd90129cbd899464bd816734bd3adb21bce886b5bcd11f7dbcc85856bcbd804ebc84606ebbb7422ebba6b01abb70eca8bb3418a8bb2bac97bac04667bab25457ba7e2584ba0329eab9ff00ceb9aa3b14b9a03e00b99cdd83b9877487b950e592b90a832ab8d0c4b4b89a4bd5b875c797b875425cb86cfbddb864182bb844ca78b7e3b7edb7d3b3b2b79657c8b78e6097b78cf8c6b777c4cfb754e947b73af671b6b87180b6535f64b6410378b5f12616b5eba6d0
  | 7, 15 => 0xd098286ad06dac55cfc1de9bcfa78bf2cf1008b0cf007eb0cec118a2ceb9b6ddce4fd9a5ce2a00c4ce0c4f03cdf7ca24cddbf9b7cd8eb026cd88a925cd2dcdf1ccfe52ceccf20270ccdcce42cc9c318dcc6544b9cc1c9d92cc0cfd6ccbb32b5bcbb0b154cb9926d4cb82671bcb214f4fcac95351cac62a48cab28e00ca9be243ca0713fec952a32ec945605bc8c84686c89102e4c861f688c85a0578c80901c9c7ff40e8c7ece1fcc7a849aac76dafaac7395af3c72e71cbc70007e1c6d4cfb4c68757acc639282cc579fc28c56630fac53da6e0c5148c02c50e01f8c4f38f82c45af3f8c4218c35c353c309c320d880c306eabcc2d5e48fc2885445c24e5a2f
  | 7, 16 => 0xdc5a6da3dbac1957dbaae278db8828b0db6edc8cdb6cb036db57c61adb3e52f8db35b465db2d59dedae8fa02da412c30da208f12da004dc7d9ec8cf9d9c529f5d969bdaed92f797bd923f88bd8db6425d8c49050d8c02ba6d85c3f6fd85bfd9ed83898e3d769e0c8d74b9fccd72631afd6e6c563d6cee20ad692a19ed68507a9d60f97a1d5fe0f03d5f4d95dd5966211d58334a3d5723b89d566f2d4d50e6281d4e71ac7d4ba787dd4a27a0dd46da0e1d4279398d40d082cd3e51f19d3a9f55cd3a10dfcd3558df2d354e00dd31e4cc9d317b4a8d30e7a80d2be95b4d2a0df49d281e777d1d79339d17874a3d151425bd144a0a0d11b6374d0fc6a4ad0f9b3c2
  | 7, 17 => 0xe9c03c40e97b99cce8bdf12de87bdcd7e87bc45be8653ce9e854c04ee83f0724e7e61875e7bdd7efe74256dbe6e9c486e6bd6bbce69c1567e651a75de63a60e5e630f8d6e615701ce60c1941e603d098e5f53b92e5d3c32de580e850e545992ee53031e4e52a800ee514bc35e51490e7e4d4099de485ba91e47ff537e43165f4e3fbb466e3bc4c74e35b4f87e329c42fe316a820e26077d7e243d4c0e1e899f6e1e65a62e16b748fe16874dae123dac1e1022bdfe0921612dfc789acdf752a01df572750df4ebc90df22e269df1ec6a3deea97d0de865fe5de6b731ade096a95ddf1c139ddc80034ddb1a165dd6ea5dadce70270dce27c65dc9f5b07dc8699b5
  | 7, 18 => 0xf62f689ef55246cef4dc82a0f4cad83af4a87c20f48dc47df481db33f43470a6f417d57ff3e928d1f35e7998f35013a3f2c5c2c0f2967310f287ca2ff264f621f21a4f18f1ee5b8bf1e9fe5bf1a5fa19f1750d29f14e522df1112eccf0efa983f0af8180f0a2ede2f09c7637f0804fb8ef4bc724ef1f004ceefdf988eee313f2ee9f484bee92d322ee5c41c7ee587d50ee37f45cee24ce34ee0f2c2aedb1d2a7ed4b5bdbecc677c4ecb57cdbecb31947eca73074ec6432b2ec5b0c38ec2b2944ebcbaa8ceba35667eb98e7c6eb8f734beb7f21f3eb477ce2eb44e9a6eaf3ab7deab89a10ea9f905bea4e0cccea3b138cea16fb97e9e1bdf7e9da227fe9d2a346
  | 7, 19 => 0xfff47b90ffd5c351ffd52eb8ffcfb59fff8203acff3f1500ff15231aff0e5f39feea63a9fecc8b55febb9e42feac9c54fe38290afe101df5fdda327ffdc5db20fd45c27dfd28e004fcc28c85fcb7da38fc6db308fc5978d2fc322f07fc18dc6ffbdf0562fbb3eaeffb7b65c8fb763187fb44f4a7fb3a3c78fa6b5027fa227f4ffa0eb0fff9f5ce4cf9e9b0ecf9deadd5f9882daaf97d3e9af9632c00f905cab7f8d8aad7f8b84f4ff8b4cf00f8aa079bf87c35dcf853768ff81f142af7aedcd5f7ae3510f78cb81cf778a92bf771dbe4f75b0d17f6f848edf6819ca5f6650233
  | 8, 0 => 0x12034bf411f2fca411aa665d118dea8810fb98ac10cf47f710c681c9105fae6e100673930fd78a7a0fc3b1df0f0eb80d0ebf39420e6d5e210e582bd30e0815b50d82bce40d3268a60c773f860c5d09e50c51f0e90bec28f30b0609310ab35a530a7b81a90a79ceff0a7263da0a6e173a0a1fa6d609de22d109d68ccf09a77f1708f35af20819403207fc0dbd07db97c807c4f17b078c2302072f7f9a069910f80630f1ee05dedabf05a2ea15053879fc04c0635403b7b653039fa6b503175a59030b9f2e02ca036002c61e3b029f3d0301bc888d01b58339012c952500e490f200e34df100ddf2a300cfb35b00be36b100a224cf0028e6e600274461002734cd
  | 8, 1 => 0x258b0893254a64ef25050bbd24ebbc0224582c842406283b23cd84de23c8f7f12365b7f722d155ac22a83ace22873e4e224ab559224177ba211ed87820d44a15207832042073dbac1fe8ef321f598dcd1f233dd11ec5cdd51dedaf2f1da88e9b1d29cf891cf51ab41cca14431cb620801c4397801bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51a7c35811a69146e1a64ce491a512f1a19adf713194af0fa19056fde18d249fc17f80b7217beeb921796d8b6176c4d79168f19c1166637bb15ecdf7b15d59321153db50e14e4c63813e03d4013b9b299137f559c13172ba712f6841612d340b412afea6012a47fcd127e084312413e11120d0f3e1203cd3d
  | 8, 2 => 0x37839df3375cae673758d8c136e85c4c36e56d9c36c21e2336b7a75736703f89360b263135758c3a353ad8eb351f28e73517af4534fd8f94345e83af3415ef4933c660013396ca933380ffa73320e7c332f7a626326090e2321af59831cd2cc2316461b03157935130f8a76830f503c130be63352ee480802ecb0af82eaf12402e8161812e5ad0f42dbc729b2d121e5d2c54b4db2c07c3d52b7606152b1fd4852adb030f2aaf2f8a2a92cbe42a709c152a4383fa2a2fc9032a23fcd82a134ad929cf964b29c14690298a64c92946da2729325548292cd5a028e43b1e28d33cda281f5435277001772753ef95263c19f42629e4ba2603f20d25eb3ab625b8ea7e
  | 8, 3 => 0x4982a83a48c49ed04881287347eda46b47aa8650479eb2bf4747e7a84729fcca466ebc01462e36a1460f732745e86f1a455186bb454ab35b451c491b44fac76444e8ce4a44bce07c44a1f912439fc80d431145a4430e0bad4273a13c4272782d4210a9cf419325d2416b83fa4129e34b40fbaa5140c7e70740bb7374404f1c0b3ff426a33f6bf1183ef803273ea9d6383e95daab3e70b6583e5133443dfef4a93dd5d1c13d9b02fb3d5b38783d421e443cead61c3c82caf53c1a0eb13c0edef13bef7fd43b6409d33ac240543a93fdb63a91b2743a5d6d8d3a2a281839ee1c6f39dce9fb3958a0f3394fb8b4392c4c5d38b598033820ffcc379bce513794f8c7
  | 8, 4 => 0x5c99a7b05c4f4d0e5c09abb45b104e755ad971495abc8ed05ab1743c5a6b94de5a659f515a3189ca5a079d6d58d9d41758afec9558804da158791bf5586cdc5d57897d185783654a5710ed665709eed656f6dacc55cccda3555817c95554c4da5530597054faa4b654b7c9be549db724547a381d53c3176a53064a7252f4ce4052d9dbb352c7434051b693ab5169f3c25155cf1150a5f51e5043b8ba4fd860234fb656414fadfde44f7dad274f3dc68f4f23b3f54f0792e54efcab694ef8d9b44ee79c974ee200f94ea4dd984e8732a74d8b8bdc4d625a1e4d24897f4d0926484c976bcf4c197ce34beff0934b8bd0864b7de2204b5109ff4a46c8134999d4f8
  | 8, 5 => 0x6c3fb0cc6c2af9786c21c35c6c0a6d8e6bdfc9916bc50eb06b6945db6b3ff81c6aad1ab56aa6156169a2686669a020e96990f250698745fb696c7d4d686b79bd67fd978d67c38335679d2e7c677d361f670c27f966d67f9366a00faf668492776673a3f36633c4bb661c891c65a9e55465a3f96a658d4dec6589e6d0657e3cb1653f837665241277648b31c7644ccdc1632cf89862d211796256236e623d59bb61c4ca0961b9fea861aab76f615fcb7161437d3a60e2837260de9ed75fe8db155faa0f485f42f66a5f0070025edd15ad5ed814615ec4e5225e76f40d5e48a0085e46c38d5e10b92b5df314645dd1ec855d9313835d220a4f5cf92bd15ccd1951
  | 8, 6 => 0x7e29b6107e29734e7df89e587dbe67387c6652a27be7163e7be224367be06ce07bc5fc4b7b6994847b4f81ea7b0689127b0410d47a72d5957a4a86af7a0189a879eed83c79eac4a4796de2c7796cd8a3781bbe887761408c775fe21d7703944876ce82737610422375d9148e75c2415d75ae762f75a33844757c98e97506df3b748f851c7433b9e773fe204f73f2d57473d6544573c806ee739aba4d73691db5723112c271a4fca77159ccc0712e11c770c409cc709007b36ffad12e6ff842d26fe72bac6fe334a96fbcd8dd6f96aa0c6efb5b9c6e9f6f316def1a866ddf9bf86ddf391b6dc9ac696d7021b16d3d86646ce1db266ccba2d86c6fb5386c5cbeca
  | 8, 7 => 0x90bb5efa903fc8419036465c9016997d8f7e85b78ef665cc8e6174548e51afca8e158a828d8d8c8c8d7d2b808cf9d90f8c619a108c564a1f8bf9ac1f8bd5dd3d8b313f378af104c38abc432d8a59084f8a087668898adeb0891d8b73890870db88c33707887fc317882cc929880458ec878f7c00873abcfc873a781286ca8c49869920c38679d8ee863e8dca85d3a58185618e778552cf1785096e7584fa6da484be5e83848e733984833e2e847d64f584554d6184515c628379858d8315e72a82d9afe982912c538245fc6c8216ab9881a96b4a81825f1680bf2f2980808c4180761e008059a252800a23d07fecd8c47fdacc907f3218677e66cd0b7e439ce0
  | 8, 8 => 0xa5b90342a5131d6fa3615ec1a2dc573ea22ad984a1893cd7a1532b36a1227608a11191f4a0580e3aa02f27bea01ea369a011c4b79fdffdca9fa8003b9f7083209f665d639efa078e9e6b37349e57715f9e3da5289ddc40279d7dd3be9d70ba859d5b548d9d4346a79cc887c49c702a6a9c5257c39b1796dd9af4a6149ac5a49b9a6fb1559a24df759a1ae87b99f3538199d58c1399a889eb9980045f98c4220c98a02c33988a940b9856c76d980b9786971b78fa971576b396d0746a96bfd52d96793e0b95f6170295beaa36958dde639575775e942285489403e07a93ef512a936e5d7d928f6a04924c0e4492251e769222e770916cbbed913ca0a891329477
  | 8, 9 => 0xb6e81122b6b87180b6ad522db5f3d32ab5665fceb38bd90ab36f1e86b359fd8cb34f9867b3294770b2eae545b2c58594b295fdaab2840b19b1c03c6db12b8a76b0e8a55db0ba412eb07988ffafe6373aafb0ccd5afa9f389af22ab5caedf1bd4ae96951fadeac070adb40031ad50cfe1ad3efc7bad2b887face500f9acd12ef0ac905a35ac857047ac0707d9ac03c689aba938e9aba72f48ab8dad2dab8d39dcab8343f3aaab0016aa84aba5aa83b7faa9950cc8a920f00ca912b9cca9026a7ca8e4b8cba854886da850758ba8249728a7d6ccb2a7a3524ca787170ba7325707a707e295a6ccf1cda6c36e48a69ea38aa68b9523a641cd3da6132c8fa5cea71a
  | 8, 10 => 0xc894752ec8056c20c7cdd10dc78ef939c78e6c5ac73eccd3c6d9260ec6961c3bc5be8018c5abd254c577fa23c4c3a943c423cc4ac401c7bcc3c94e1ec397ce49c35c2706c31a71ffc2838668c24a4dcbc1c961a3c1c7c6d9c1c2c016c1a239bcc1a17268c0eaf466c0df66a4c098f01dc05ae385c01f313fbffa6377bf77baedbf203be4bf043721beaa9bedbe91d0bebe91cc00be9151c1be46a967be3fcc75be3cff8dbe33af47bd29a123bceb6dddbcb2b5c1bc61b383bbe65413bb73ec4ebaf6b536bac7e909ba7e2584ba6412eaba5dd02cb9b7a8a6b988c5cfb94a71c2b9344ae2b917cd8fb91526ddb8c5c946b8a6039ab7f3667ab777c4cfb7304f88
  | 8, 11 => 0xde19c3cddd836026dd2676c2dcdb46dbdb9cc1d4db78bcafdb1f1e4fdaa5403eda3e4308da3bba91d9d7a6ccd980a4dad92f797bd909a4cbd8bf007fd8a058a1d83ae811d76b586dd7575791d744e4e4d726c598d7202886d70629ebd6d9413cd64c5e49d5c491f4d5bf3d22d5785759d54d50f2d5485fe5d4faffb6d4f48d21d4e71ac7d4e53f99d4cda1f0d4518c1cd4029aa7d3360f72d3261dd9d303e22ad2ef6187d292fa8ed1c8715bd134612bd11b6374d0cad57cd0a04b2ccf7e006acf539ec1cf2bfc21cf1ff9efcdd18bfbcd75390ecd3d5fe9ccaea0ebcbc2a3a1cb9ed109cb4cccc0cb0bf4d2caed98d6caea6e3dcaa8a944c95ae30ec8da1223
  | 8, 12 => 0xefced22eef879622ef7c4a35ef602a22ef56e089ef463ff4ef3b14b5ee9ef714ee936416ed2e727aec02065ceb9a0147eb8f734beb6e52dfea52f08fe9ca0d1ce9c11186e98d012ee98519f3e955a311e90c618ae8ec87bde81e9868e815afe5e7b46f4be7a23e5ee646e807e615701ce60659a2e5c574c0e5b9d19ce5b3348ae5439b84e4fa4eb6e4f1973be4ee52bee49af9b4e48b24f7e47ff537e3db6be9e3bc4c74e39c45fae2b31bb3e1daa23be1c2d238e1b418c1e145aa89e086faa7e052c65fe04b7191e02ff8c6dffc3c88dff6d8e6dfdbee33df7e4a35df752a01df632782df333469df3041e7def13f23deea97d0ded08536de6d29c0de3d5df5
  | 8, 13 => 0xff42f187ff3f1500ff1600c5febb9e42fea82cddfe1aa226fe02d276fcfd74c7fc959272fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb443382fb0f5a8dfa3b72c5fa227f4ff9305a69f89c7396f886cad6f7ee0caff7705476f6ba45b7f6b1a46cf65a6128f6434feef5fca222f5d284e5f589f083f4d53b27f4a87c20f43ab31cf3f7ad9df35ebae6f2d80fa1f2d2750bf2721ab8f2301733f1b3c92ff194385df1551f9cf110d2ecf0fd7c3cf0c94cbff08bbb4a
  | 9, 0 => 0xfaf0487bf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eac905a35aa83b7faa8e4b8cba68b9523a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffccccfcfcccccffffccccccccccccf000f000f000f000f000f00000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f00000000000000000ffffffffccccccccffffffffccccccccff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0c0c000000000aaaa8888aaaa8888aaaa8888aaaa8888
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000fffffcfcf0f0f0f0ffffcccc00000000ccccccccccccccccccccccccccccccccffffccccf0f0c0c0ffffcccc00000000f000f000f000f000f000f000f000f000fcfcfcfcfcfcfcfcccccccccccccccccffffccccccccccccffffcccccccccccc
  | 0, 2 => 0xffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000f0f00000ffff000000000000ffffcccc00000000ffffcccc00000000ffffccccffffccccffffccccffffccccf0f0f0f0f0f0f0f0f0f0f0f000000000fffffffff0f0f0f0ffffffff00000000ffffffffffffffffffffcccc00000000
  | 0, 3 => 0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0a0f000f0a0f000f0a0f000f0a0f000ffffccccaaaa8888ffffccccaaaa8888aaaaaaaa88888888aaaaaaaa88888888f0f0f0f000000000f0f0f0f000000000ff00ff00f000f000ff00ff0000000000f0a0f080f0a0f080f0a0f080f0a0f080
  | 0, 4 => 0xf0f0f000f0f0f000f0f0f000f0f0f00000003333000033330000333300003333f0f0f000f0f0f0000000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000fafafafa00000000fafafafa00000000fa00fa00fa00fa00fa00fa00fa00fa00
  | 0, 5 => 0xaaaaaaaa00000000aaaaaaaa0000000055555555555555555555555555555555ffffffffffffffffffff000000000000fffff0f0f0f0f0f00000000000000000ffff0000f0f00000ffff0000f0f00000fffffffff0f0f0f0000000000000000033333333333333333333333333333333ffaa0000ffaa0000ffaa0000ffaa0000
  | 0, 6 => 0xfff0fff0fff0fff00000000000000000ffffccccffffccccffffcccc00000000ff00ff00ff00ff00f000f000f000f000cc88cc88cc88cc88cc88cc88cc88cc880ff00ff00ff00ff00ff00ff00ff00ff0faf0faf0faf0faf00000000000000000ffffffffffffffffffffffff00000000ffaaffaa00000000ffaaffaa00000000
  | 0, 7 => 0xa000a000a000a000a000a000a000a0000f0f0f0f0f0f0f0f0fff0fff0fff0fffff00ff00ff00ff0000000000000000000f0f0f0f0f0f0f0fffffffffffffffffffffffffffff0000ffffffffffff0000ffff000000000000ffff00000000000000000000ffffffff00000000ffffffffff00ff0000ff00ffff00ff0000ff00ff
  | 0, 8 => 0xfff0fff0fff0fff0fff0fff0fff0fffffffff00ffffff000000000000000000fffff00000000000fffff00000000000f0f00000f0f00000f0f00000f0f0000000003333ffffffff00003333fffffffffafafafaf0f0f0f00000000000000000000000000f0f0f0f00000000fffffffffaaafaaafaaafaaafaaafaaafaaafaaa
  | 0, 9 => 0xffff0000ffff0000ffff0000ffffff00ff00f000f000ff00ff00f000f000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffeeee00000000ffffeeee00000000f0f0f0f0f0f0f0f0f000f000f000f000fa00f000fa00f000fa00f000fa00f000fcfcfcfcfcfcfcfc000000000000000055aa55aa55aa55aa55aa55aa55aa55aa
  | 0, 10 => 0xf000f000f000ffffffffffffffffffffffffffff0fff00000000000000000ffaaff88ffaaff88ffaaff88ffaaff88c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffff0000ffff00000000ffff0000ffffffff0000fcfc0000ffff0000fcfc0000aa00aa00aa00aa00aa00aa00aa00aa00aa55aa55aa55aa55aa55aa55aa55aa55
  | 0, 11 => 0xaaaa0000aaaa0000aaaa0000aaaa0000fafa0000f0f00000fafa0000f0f000000303030303030303fffffffffffffffffffffffffcfcfcfcffffffff00000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffafac8c8fafac8c8fafac8c8fafac8c8ffffffff00000000ffffcccc00000000fffff0f000000000fffff0f000000000
  | 0, 12 => 0xffffffff00000000ffff000000000000f0f0f0f0f0f0f0f0f0f0000000000000ffaaff00ffaaff000000000000000000aaaaaaaa55555555aaaaaaaa55555555f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffffffffccccccccccccccccccccccccf00ff00ff00ff00ff00ff00ff00ff00fffffaaaaffffaaaaffffaaaaffffaaaa
  | 0, 13 => 0xf0000000f0000000f0000000f0000000fffffffffcfcfcfc0000000000000000aaaaaaaaaaaa8888aaaaaaaaaaaa8888ff00f000ff00f000ff00f000ff00f000fafafafaf0f0f0f0fafafafa00000000c888c888c888c888c888c888c888c888fff0f0f0fff0f0f00000000000000000ffffffff00000000fafafafa00000000
  | 0, 14 => 0xffaaff0000000000ffaaff0000000000ff00ff00ff00ff00fa00fa00fa00fa00ffffff0000000000ffffff0000000000ff000000ff000000ff000000ff000000fafa0000fafa0000fafa0000fafa0000fff0fff0f0f0f0f00000000000000000fffcfffcfffcfffc0000000000000000fffff000fffff000fffff000fffff000
  | 0, 15 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8000000000f0f0f0fffffffffffffffffffff0000aaaa0000ffff0000aaaa00000000ffff0f0fffff0000ffff0f0ffffff0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555faaafaaa00000000faaafaaa00000000
  | 1, 0 => 0xff00ff00ff00ff00ff00cc00ff00cc00f0a0f0a0f0a0f0a00000000000000000cccccccc88888888cccccccc88888888faaa0000faaa0000faaa0000faaa0000ccccffffccccffffccccffffccccfffffffff0f0fffff0f0ffff0000ffff00000f5f0fff0f5f0fff0f5f0fff0f5f0fff00ff00ff00ff00ff00ff00ff00ff00ff
  | 1, 1 => 0xff00ff00ff00ff0000ff00ff00ff00ffaaaaaa88aaaaaa88aaaaaa88aaaaaa88ffffffffffffffffffff0000ffff0000f0f0f0f0f0f0f0f0f000f000000000005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0000000000000000ffffffffffffffff05050505ffffffff05050505ffffffffffffccccf0f0c0c0ffffccccf0f0c0c0
  | 1, 2 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000055557777555577775555777755557777fffffffff000f000fffffffff000f000f000f00000000000f000f00000000000f0a0f000f0a0f0000000000000000000fffff0f0fffff0f00000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaf5f5f5f5f5f5f5f50000000000000000
  | 1, 3 => 0xffffffffffffffffccccccccccccccccfa00fa00f000f000fa00fa00f000f000fafaf0f000000000fafaf0f000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0ffffffff00000000fffffffffaaafaaaaaaaaaaafaaafaaaaaaaaaaaffa0ffa0ffa0ffa00000000000000000ffaaff00ffaaff00ffaaff00ffaaff00
  | 1, 4 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0faaaf000faaaf000faaaf000faaaf000ff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff0fff0fff0fff0ffffff0ff00fff0ff00000000000000000005ff05ff05ff05ff05ff05ff05ff05ffffffffff0000000000000000fffffffffffff0f0f0f0f0f0ffff000000000000
  | 1, 5 => 0xaaaa5555aaaa5555aaaa5555aaaa5555ffffccccfcfcccccffffccccfcfcccccffff0000a0a00000ffff0000a0a00000ffffffccffffffcc0000000000000000ff00ff00ff00ff00f000f00000000000ffffcccc88888888ffffcccc888888880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0000fff00000ffff0000fff00000
  | 1, 6 => 0xffffffff0000ffffffffffff00000000fafafafafafafafa0000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffffffffffffff00ff00ff00ff0003030303030303030303030303030303ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000fffffffffffffffff0f0f0f0f0f0f0f0
  | 1, 7 => 0xfff0fff0fff0fff0fff0fff0fff0fff0fc00fc00fc00fc00fc00fc00fc00fc00ffaaffaaffaaffaa0000000000000000ffffffff55555555ffffffff00000000fffffffff0f0f0f0fffffffff0f0f0f0aaaaaaaaaaaaaaaaaaaa8888aaaa8888ddddddddddddddddddddddddddddddddffffffff00000000f0f0f0f000000000
  | 1, 8 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffffffffff0f0f00000f0f0000ff0fff0fff0fff0fff0fff0fff0fff0fa0a00000a0a00000a0a00000a0a000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0f000ffffffffffffffff0f0f0f0f0f0f0f0f
  | 1, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000ffffffffffffffffffffccccffffccccffff0000ffffff00ffff0000ffffff0000f000f000f000f000f000f000f000f0fcfcccccfcfcccccfcfcccccfcfcccccf0fff0fff0fff0fff0fff0fff0fff0fffffffffff000f000ffffffff00000000ffffff00ffffff00ffffff00ffffff00
  | 1, 10 => 0xffff0000ffff00000000000000000000ffffffffffffffff00ff00ff0000000000ff0fff00ff0fff00ff0fff00ff0fffffff0505ffff0505ffff0505ffff0505ffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0f0f00000ff00ff0fff00ff0fff00ff0fff00ff0ff500f500f500f500f500f500f500f500
  | 1, 11 => 0x5050505050505050505050505050505ff00fc00ff00fc00ff00fc00ff00fc00fa00fa00fa00fa00f000f000f000f000ffaaffaaffaaffaaffaaffaaffaaffaaffffffffff00ff00ffffffffff00ff00ffff555500000000ffff555500000000ff00ff0000000000ff00ff00000000000000000000000000fffffffff0f0f0f0
  | 1, 12 => 0xffff5555ffff5555ffff5555ffff555555550000555500005555000055550000ccccccccddddddddccccccccddddddddffccffccffccffccffccffccffccffcc0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffafaf0f0fafaf0f0fafaf0f0fafaf0f0fff0fff0fff0fff0ff00ff00ff00ff0055554444555544445555444455554444
  | 1, 13 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0fafafafafafafafafafafafafafafafa000000000000000000ff00ff00ff00ff0000000000000000fcfcfcfcfcfcfcfcfff00000fff00000fff00000fff00000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8eeeeeeeecccccccceeeeeeeeccccccccfe00fe00fe00fe00fe00fe00fe00fe00
  | 1, 14 => 0x50505050505050505050505050505050ff00fa00ff00fa00ff00fa00ff00fa00fcccfcccfcccfccccccccccccccccccc0000ffaa0000ffaa0000ffaa0000ffaaf0fff0fff0fff0ff0000000000000000fffff0f0fffff0f0fffff0f0fffff0f000005555000055550000555500005555f0f0f0f0f0f0f0f0fafafafafafafafa
  | 1, 15 => 0x55555555555555550000000000000000f0f0f0f0f000f000f0f0f0f0f000f00000ff00ff0fff0fff00ff00ff0fff0ffffffffffff0f00000fffffffff0f00000ffffffccffffffccffffffccffffffccff00cc00ff00cc00ff00cc00ff00cc00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf00ff00f000ff00f000ff00f000ff00f0
  | 2, 0 => 0xffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffff000f000f000f000f00000000000000005555555555555555aaaaaaaaaaaaaaaa0000000000000000ffffffffffffffff0f000f000f000f00ffff0000ffff0f0fffff0000ffff0f0f00000000f0f0f0f000000000f0f0f0f0ffffffffffffffff5555555555555555
  | 2, 1 => 0xff00f000f000f000ff00f000f000f000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffeeeeffffeeeeffffeeeeffffeeeeffffccccffffccccffffcccccccccccc0000fafa0000fafa0000fafa0000fafaaa88aa88aa88aa88aa88aa88aa88aa88ff00ff00ff00f000ff00ff00ff00f000ff0aff0aff0aff0aff0aff0aff0aff0a
  | 2, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaa88888888ffccffccccccccccffccffccccccccccffff0055ffff0055ffff0055ffff0055ffffffff55555555ffffffff555555555555555500000000555555550000000000000000ffffcccc00000000ffffcccc00fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc00
  | 2, 3 => 0xf0f0f0f0f0f0f0f0000000000000000ff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ececececececececececececececececfffffffffffffffff000f000f000f000ff00ff00ff00ff00ffaaffaaffaaffaacdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd
  | 2, 4 => 0xfffffffff0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000f0a0f0a0f0a0f0a0f000f000f000f0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0afcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0f000f0f0f000faaafaaafaaafaaa0000000000000000
  | 2, 5 => 0xfaf0faf0faf0faf0faf0faf0faf0faf0f0f0f000f0f0f000f000f000f000f00000000f0f00000f0f00000f0f00000f0f0000000000000000ffaaffaaffaaffaa0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f000f0f00000f0f00000f0f00000f0f000000fa00fa00fa00fa00fa00fa00fa00fa
  | 2, 6 => 0xffff0000f0f00000ffff0000f0f000003333333333330000333333333333ffffffff00003333ffffffff00003333ffffffffffffffff0a0a0a0a0a0a0a0affffffffffffffff0f0f0f0f0000000000ff00ff00ff00ff00ff00ffffffffff0f0f0fff0f0f0fff0f0f0fff0f0f0ffff000f000f000f0000000000000000000
  | 2, 7 => 0xffffffffffffffff000000ff000000ffffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000ff00f000ff00f000f000f000f000f000fffffffffcfcfcfcfffffffffcfcfcfcff00ff00ff00ff00fc00fc00fc00fc00fffff000fffff000ffff0000ffff0000ffffffffffffffff0505050505050505
  | 2, 8 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffaaff00ffaaff00ffaaff00ffaaff00ff33223322332233223322332233223322afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aff0fff0fff0fff0fff00ff00ff00ff000000ffff0000aaaa0000ffff0000aaaa
  | 2, 9 => 0xffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0fffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fafafafafafafafaaaaaaaaaaaaaaaaaffffffffa0a0a0a0ffffffffa0a0a0a0f0f0f0f0f0f0f0f05050505050505050fffff0f0f0f0f0f0fffff0f0f0f0f0f000000000000000000000ffffffffffff
  | 2, 10 => 0xffeeccccffeeccccffeeccccffeeccccff00ff00ff00ff005500550055005500f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fffffcfcfffffcfc0000000000000000ffffffffffffffff000000000f0f0f0faaaabbbbaaaabbbbaaaabbbbaaaabbbbfff0ff00fff0ff00fff0ff00fff0ff000f0f0f0f0f0f0f0f0f0f0f0fffffffff
  | 2, 11 => 0xffff0f0fffff0f0fffff0f0fffff0f0ffafafafaaaaaaaaafafafafaaaaaaaaa3232323232323232323232323232323200ff00ff00f000f000ff00ff00f000f0faaafaaafaaafaaaaaaaaaaaaaaaaaaa00000000fafafafa00000000fafafafaff00ff00ff00ff00ff00ff00cc00cc00ffff5555ffff5555ffff0000ffff0000
  | 2, 12 => 0xff000000ff000000ff000000fff0f0f0f0f0f0f0f0f0f00000f0f000000000000033333333000000003333333355ff55ff55ff55ff55ff55ff55ff55ffffffffff0000aaaaffffffff0000aaaafffffcfcfffffcfcfffffcfcfffffcfcf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 2, 13 => 0x555555550000000055555555fffcfffcfffcfffcfffcfffcfffcfffc00000000ffffff0000000000ffffff0000000000ffaaffaa00000000ffaaffaa0000000000000000fff0fff0fff0fff0ffffffcc00000000ffffffcc00000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ffffccccffffcccc0000000000000000
  | 2, 14 => 0xffffffff05050505ffffffff05050505ff0fff0fff00ff00ff0fff0fff00ff00ff00ff00ff00ff00ff00f000ff00f0005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f005500ff005500ff005500ff005500fffafafafaf0f0f0f0fafafafaf0f0f0f0ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000
  | 2, 15 => 0xddddddddddddddddccccccccccccccccffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000f0f0f0f0f000000000f0f0f0f00000000ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffff0055005500550055f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffaacc88ffaacc88ffaacc88ffaacc88
  | 3, 0 => 0xf000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0ffffff000fffff0000000000000000000ff00ff00ff00ff00ff0fff0fff0fff0fffffffffffffffff00000f0f00000f0fff00ff00f000f000f000f000f000f0000000000000000000fafafafafafafafa
  | 3, 1 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8fffffcfc00000000fffffcfc00000000ccddccddccddccddccddccddccddccddffffffffffffccccffffffffffffccccddddccccddddccccddddccccddddccccf0fff0fff0f0f0f0f0fff0fff0f0f0f0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fcfc0000fcfc0000fcfc0000fcfc0000
  | 3, 2 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0fcfcfcfcccccccccfcfcfcfccccccccc0000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa0033333333222222223333333322222222ffffffffffffffffff00ff0000000000
  | 3, 3 => 0xffff0000fffffffffffffff0fff0fffffffffff0fff00000000000ff00ff0000000000ff00ffffffcccceeeeccccffffcccceeeeccccffff0000ffff5555ffff0000ffff5555f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffff000000ff0000ffff000000ff0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 3, 4 => 0xff00ff00ff00ff00ff00ff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0fffffffffffffffffafafafafafafafaff0fff00ff0fff00ff0fff00ff0fff00ff00ff00fa00fa00ff00ff00fa00fa00fefeccccfefeccccfefeccccfefeccccffffffff00550055ffffffff00550055
  | 3, 5 => 0x3ff03ff03ff03ff03ff03ff03ff03fff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000ffffffffffffffff03030303030303030000ffff0000ffff0000ffff00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 3, 6 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff0fff0fff00ff00ff0fff0fff03ff03ff03ff03ff03ff03ff03ff03fcccfcccfcccfcccfcccfcccfcccfccc00550055005500550055005500550055
  | 3, 7 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0000ff00ff00ff00ff00f000f000f000f0000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f500000000fffff0f000000000fffff0f0aaaaaaaaaaaaaaaa8888888888888888
  | 3, 8 => 0xffffffffeeeeeeeeffffffffeeeeeeee0000aaaa0000aaaa0000aaaa0000aaaaeeeecccceeeecccceeeecccceeeecccc0000ffff000000000000ffff00000000eecceecceecceecceecceecceecceeccffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffaa00ffffaa00ffffaa00ffffaa00ff05ff05ff05ff05ff05ff05ff05ff05
  | 3, 9 => 0xffffffffffffffffffffaaaaffffaaaa00000000aaaaaaaa00000000aaaaaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000ffffccccffffcccccccccccccccccccc0000000000000000ffffffff00000000ffffffffff000000ffffffffff0000000000000000000000ff00ff00ff00ff00
  | 3, 10 => 0xffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeeff00ff00ff00ff00aa00aa00aa00aa0000000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaa00aa00aa00aa000000000000000000ffff0000ffff0000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa
  | 3, 11 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefeffffffffaa00aa00ffffffffaa00aa00aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffffccffccffffffffffccffcc0000000000000000aaaaaaaaaaaaaaaa
  | 3, 12 => 0xfffff0f0ffff0000fffff0f0ffff0000ee00ee00ee00ee00ee00ee00ee00ee00ffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffff000000ff000000ccffccffccffccffccffccffccffccff
  | 3, 13 => 0xffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00ffffffffaaaaaaaaffffffff0000000000330033003300330033003300330033ffaaffaaaaaaaaaaffaaffaaaaaaaaaa0000ff000000ff000000ff000000ff0000000000ffffffff0000000000000000ff00ff00ff00ff00cc00cc00cc00cc00
  | 3, 14 => 0xffffffffffffffffffffffffaaaaaaaaffffffffff00ff00ff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaaaaaa00000000ff00aa00ff00aa00ff00aa00ff00aa00fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafa
  | 3, 15 => 0xffff0000ffff0000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000ffffaaaaffff0000ffffaaaaffff0000fffffafafffffafafffffafafffffafa
  | 4, 0 => 0xffaaffaaff00ff00ffaaffaaff00ff0011111111111111111111111111111111ffffffffffffffffaa00aa00aa00aa00ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffffaaaaaaaa00000000fffffff0fffffff0fffffff0fffffff0ffaaffaaffaaffaaff00ff00ff00ff00ffffaaaaffffaaaaffff0000ffff0000
  | 4, 1 => 0xffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00fafafafafafafafaf0f0f0f0f0f0f0f0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ff00ff00ff00ff00ff000000ff000000ffffff00ff00ff00ffffff00ff00ff00
  | 4, 2 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0ff00ff00ff000000ff00ff00ff000000ffffffffffffffffa0a0a0a0a0a0a0a0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffff0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 4, 3 => 0xffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00aaaaaaaaaaaa0000aaaaaaaaaaaa0000fffffffffffff0f0fffffffffffff0f0aaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaaeeeeeeeeeeeeeeeeccccccccccccccccfffafffafffafffafffafffafffafffa
  | 4, 4 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1c060140e40340a03000402c0a0240540200200400401c0601404400c02004004
  | 5, 0, 0 => 0x2c0a030050394070081a01404501c1903c050394070081201404504407028050114140600c0000e505c070280503940d0580a030055054060300503940d0080f0300050500a0300001140304c0200405502c0203c09015407008120140e504407028050394080400203c005
  | 5, 0, 1 => 0x50020040c0014130340a030055034020780c0154140740c0140e5050180300503941104c0a02405502c0a030050114030400203c00501c1903c0501141c0080f06c0e505c020040c00141701c0a01404504c08008010154150180c014045
  | 6, 0, 0 => 0x700203c0c0bc0e6044160280c0b80e605c2d0080f03000605c160280c0142c60ac020680c0142a605c16080050a404602c0203c0c01404605c2809c0c0140e605c0a0300509804605c130740c0140e605c130280901404605c160280c01425600c130081a0140460902303c0c014226058210800c0140460500207c0c0140e6
  | 6, 0, 1 => 0x5c161000c0fc04605c16030050f83d60f017058200300560ec3a0280c0140460580a030050e40460583803c0c0140e60500209c0c0140e605c130280c01437600c360080f0140e605c160d40c0b804605c160283401404605c16030050cc0e605c160280c0143260c42b0280c0140e604c080400203c056058300280c014046
  | 6, 0, 2 => 0xc4160280c0142a605c1612c0c0b83d605c161280c01404605c160800c01449605c1603c0c1200e605c160d4050a404605c160300511c3760500203c0c014466114440280c0140e60080f0300010c0e605c100080f03000605c160280c014426044130080f02405604416028050a40e60580a0300510404605c130280c0b8046
  | 6, 0, 3 => 0x581d030050e40e604c140280c014046050020780c01404605c0203c0c01453605c0a0302e13c04605c280280c01404605c520280c0140e605c2b0280c0142a605c161000c14404605c1603c0c1400e605c160302e11c04605c0a0300513c3760ac4e0680c0140e605c160080c1340e61300203c0c0000e600c1704c0a014046
  | 6, 0, 4 => 0x441602809030056160440280c0140e6160021100c01404615c170580a03005605c130280c0142a605c160142911c046044160180c0140e60f01704c0a03005605c160280c0145660505503c0c0000e605c1612c050a43d604c0d0080f03005605c160805401404605c2b0300511c0e60501e0280c0140e6050440280c0140e6
  | 6, 0, 5 => 0x174170580a03005605c1e0280c0000e605c440280c0000e60580a0302e0e404605c130800c01404605c130280c00004605c020780c00004605c160300511c2a6044160280c0b80460f0170580c014476170160280c0140e60580a030050e43760580216c0c0140e605c021680c0140461640203c0c0000e605c0a0142913c046
  | 6, 0, 6 => 0x58021a00c0140460ac020480c0140e6058670081203005605c161980a0300560ac0a030050e40e6044150280c0140e605c160740c0146560580203c0c1900e605c0218c0c0000e605c160300511c4960c4130080f18805605c0a0300513c2a605c161840c0140e605c600280c17c04605c5e0280c0140e60f0170280c0144f6
  | 6, 0, 7 => 0x1606c1100c0140e605c130600c0000e6044070080f0140e605c08008270140e6058021ac0c01404605c130d40c01404605c160286a01404605c160740c0140e605c200300513c046044130280c0140e60580a014290e404605c160600c0140e605c160280c01469605c0a0300513c49604416028050a4046054020480c0140e6
  | 6, 0, 8 => 0x580a030050e449605c730280c0140460440a0300513c0e6008211cc0c01404605c080080f01446605c160280c01472605c160280c014716040140080f030006044160300511c0e60580a030050e42a605c701bc0c01404605c160280c0146e605c240280c0140460f0160280c014396044160280c0142a60500203c0c1b40e6
  | 6, 0, 9 => 0x114160280c01404605c160080f030796058021e00c0140460500203c0c00004605820030050e404605c130300511c046058770740c0140e605c160280c0b804605c161d80c0140461d47409c0c0140e6058020840c0b8046044160800c01404605c350300513c046044160180c01404605c1312c0c0143d602016008120140e6
  | 6, 0, 10 => 0x500f030002000e605c4b0300513c3d605802084050a404605c160280c1fc0e61f8170580a0300561d47403c0c01446605c150280c0140e605c2b0280c0140e60201608c0f0140e605c7d0280c01404600c140080f0000e6058210280c01404605c0a030051f00e605c021ec0c0140e61e80203c0c0140e60500f0280c0000e6
  | 6, 0, 11 => 0x5c840280c01404605c160740c0b80e605c0a20c0c0140460f0170580a030056044820580a030056054020480c0140460f0160082103005605c1300801030056034160080f03005605835030050e4046044150280c014046050160280c01404605c0c0144713c04605c080080f0000e6058210300520004605c16030052040e6
  | 6, 0, 12 => 0x228140080f03000605802030052240460ac1a0280c0140e605c880280c0140e605c160740c01404604c0a030050e4046054020680c01404605c8703c0c0000e600c130400203c0560ac020680c014046160160280c01404605c160280c0148660541903c0c0140e6044130280c0140461f40203c850bc0e605c160280c0142a6
  | 6, 0, 13 => 0x5c160800c01404605c16074050a40e605c160280c00004605c160280c014906044160300511c04605c160180c0140460584b030050e43d605c1603c0c0148f605c021cc540140460500203c0c2380e600c13008120140e60448d0580a03005605c160288501404605c162300c0143d605c160080c22c0e6044070080f014046
  | 6, 0, 14 => 0x5c160285401404602c0203c0c0140e60509803c0c0140e605802084540140460e80225c0c0140460500203c0c2580e60280c0144f0e404600c1308c0f0140e60440a0300513c046254162500c01404605c160740c01493605c13028090140e6160021100c0149260580c014470e4046244160280c0bc04605c160280c0b8376
  | 6, 0, 15 => 0x5c160600c0000e605c160282e0a404605c150280c014046228170581d03005605c2b0280c014046058022740c014046044160280c0140e605c160080c0149c60580a0300526c04605c2b0280c0b80e605c16028050a4376058780280c0140460505503c0c0140e605c162680a0300460e8970280c0140e605c160280c014996
  | 6, 1, 0 => 0x5c1629c0c01446605c160280c0b82a605c162980c0140461d4160280c01404605ca503c0c0140e605c160300529004605c160280c014a360f0170580a0302e605c2b028050a40e604c020840c01404605c16030052880460580203c0c014a1605c162800a0300560580a030051040e6044160289f03005605c162780c014046
  | 6, 1, 1 => 0x8210300513c04605c080580a0140460f0170580a0142960500203c0c014ac6090020480c014226020140080f0000e605c160280c0b849605c162ac0c01404605c160300511c04605c730800c0140462a8160080f0140e605002030002a40e60541903c0c01404605ca80280c0140e60587703c0c01465605c070080f014046
  | 6, 1, 2 => 0x5c0203c0c2bc0e605c130600c0140e6244130080f06c0e6228170ac0a030056170160280c01449605cae0280c0140e604c140080103005605c16028050a42a605c160800c0b804605c0a0300513c04605c160280c0b890600c1c0080f0140e605cad0280c0140e6
  | 7, 0, 0 => 0x5c16008b803005011cb70080f0300513c0e705c021cc0f030052d9c160280c014b50e40e705c0203c8303005011c170580203c050a446705c162d00c014a90f5c170580a030052cc0e7160160080f0302e039c8a05c021cc0f0300570580f0d40c01439039c11208160080f03005705cb203c0c014b1039c17058022c0050a404705c160080f0306d039c310900203c0c014227
  | 7, 0, 1 => 0x22817058020480c015c170580f03005200467044130080f03005011c17058bf028050a40e705c162f80c014a9039c17058020280c01437705c0f0288303005039c170080f0300513cbd704c0203c0c0b839039cbc0580203c0c0b80e72ec130081a03005039c17058b00300520004705c160080f030ba039c17058440280c0b80e705c130080f2e42e039c17058400280c014047
  | 7, 0, 2 => 0x58c4030052a439039c172200203c0c0140e71601603c0a03005039c130080f030050e4047228170580203c0c0b9c170580203c850b80e705c02014292a44f039c170a00229c0c0140e705c161100a03005011c170580a0300530c0e705c160080f3080c015c17058023040c0140e70580203c0c014c00e5c172d00f0300513c3d705c8403c0a03005039c580580203c0c014047
  | 7, 0, 3 => 0x5c700580a03005011cc90580f0280c0140e7058020840c0140e011c170580f0740c0140e7320751d00f03005039c1303c0a030050e40e70501603c0c01480039c17058c70280c0140e72281704c02030052a5c1705802030052a40e705c160080f0302e2d9c172f80f0300513c0e705c162f80f03005125c170580a030053180e705c160080c014a9315c2b0080f0680c0140e7
  | 7, 0, 4 => 0x5c161b00f0302e039c170580f028850140e705cc80580a03005011c17058020840c01404705c1632c0a03005039c8a058020840f0300570c4160081203005089c11234160080f0300572ec160081a030050a9c0304c0203c050e40e705c160080f21405011c17058ca0300520004705c140080f03000039c8a05c160082703005705c160080a0302e011c17030052a48013c0e7
  | 7, 0, 5 => 0x228170582303c0c015c173380203c0c0000e73340203c0c01439039c17058970280c0140e7000110580a0300501181704c02030002a40e705c0f20c0c01480039c17058ca030053300e705c1603c0a030052d9c310580203c0c0b8227058020840f030052d9c8a05c7d0080f03005705c16008a7030052f5c171f40203c850140e705c160089703005011c8a05c1603c0a030057
  | 7, 0, 6 => 0x5c163440f03005039c170580203c0c00004705c161b00f03005011c17058d003c0c0b80e705c130b40203c0c015c1705844028050a40e705c160289f03005011c160080c0b8a90e40e705c021cc0f15005039c17058c403005300a972ec310580a03005039c17058020300533c0e705c0212c0c0144f039c140080f0300517c0e70c0280080f03005039c580580203c050a40e7
  | 7, 0, 7 => 0x5c1603c0c014d5039c170582003c0c0140e705cd40080f03005039cd305c160280c0140e705c1603c0a03000039c910580203c0c0bc04705c600080c17ca9039c17058023480c0140e705c2b0080a03005039c580580f030052000e705cc81d00c014a9039c170580203c0c0b837705c1603c0603005039c000580a030050e4046044160080c014a9011c170a00203c340140e7
  | 7, 0, 8 => 0x368160080f0302e039c0304c023640f0140e7360170580203c0c015c172340203c0c0b8d770580f0300511c39039c911f40203c0c0bc0e70080f0302e13c39039c910580f0280c0bc0e72ec020680c0144f039c280080f030050e40e705802030052a439011c1704c0203c090140e705c1603c0c01480359c1303c0c014800e40e70c41603c0a03005089c1704c0203c0c014ac7
  | 7, 0, 9 => 0x228170580f03005201c1705802028050a404705c1603c8501480039c170580203c34014bd705c1621c0f03005039c170580f0280c01437722817058bf0280c015c950580f2500c0140e705c160080f014292d9c170580229c0c0140e705c160080f1502e039c160280c014a90e40e736c170580a03005011c310582303c0c0142270440203c0c0144f011c160c00203c0c014bd7
  | 7, 0, 10 => 0x5c8d03c0a0300535dc160080f030050e4bd705c1603cdd03005039c170580203c5401404703c0a0300513c39039c8a05c02030052a44f7244080580203c05039c170580f03005200b67228140580203c0c015cdb04cd903c0c0140e70589803c0c01439039c17058dc03c0c14404705c160080c0b8c02a5c0203c0c0144f0e404705c3a0082703005039cbb05c2b0280c0140e7
  | 7, 0, 11 => 0x5c16008e203005011c17058e10280c014047244160080f0bc29039c170580203c0c3800e705c1603c0a15005039c17058dc09c0c0140e70c4160080f01429089c170584e03c0c0140e705c160080c2d4df039c9105c160280c014047058020840f15005039c1704cde03c0c0140e705c130081f03005039c3a0080f25c0c0140e705c160280c01480011c170586c03c050a40e7
  | 7, 0, 12 => 0x5c163900a03005011c140580203c0c0000e7228170080f20c0c015c310580f0300520022705c160280c014cc039c170589a03c0a0300e705c160640f03005011c170580a03005300a9705802014292a439039c170580f0280c0b804705c160080c014e3039c170580f030002000e705c160b402030052a5c170580a2500c014047058b403c0c014390f5c17058020680c0b8047
  | 7, 0, 13 => 0x2ec1704c0a03005039c3c05c160080a0300570587803c0a03005039c130080f0300510c0e70580c014a920039039c1704c100080f03005705c133100f03005039c1704c0203ce90140e705c163a00f03005039c160080f0300526c04705c2b0080f0302e039c1739c0203c0c3980e705c160080f014290ddc162f80f030050e40e72441603c0c0bc80039c170580203ce50140e7
  | 7, 0, 14 => 0x5c1603c0c014ed0f5c17058020280c0142a722817058440280c015c17058023b00f0300572ec161381a03005039c170e80203c0c01446705c163ac0a03005039c172340203c050a4d7705c163700f14429039c170580f03005200377228580580203c0c015c170581a0280c01404705c130080f030ea039c0203c050a44f0e40e705c162fc0a030050ddc17058022300c0140e7
  | 7, 0, 15 => 0x580212c0c01439039c4c04c0203c0c0140e705c163700f03005119c170580201429300a9722817058023c00c015cdb058d9030052a40e705c023b87303005011c170ac0f0280c0140e705c160080f0b829011c17058023bc0c0140e705c8d03c0c0148035dc170540203c0c01404705c16008ee030b5039c0f030052004f0e40e705c2b0080f03005011c8a04c0203c0c014397
  | 7, 1, 0 => 0x5c1603005300a9201c170580f0302e20004705c160280c014b5039c1709002030052a40e705c162780f03005039c580586c03c0c0140e7228170580203c85015c160e8020480c0140e705c1603c0c014803cdc170580f0282e0a40e705c130081203005039c110580203c9f03005705c1603c5401480039c170580f0d40c0140e705cf20580a03005011c170080f0305f3c40e7
  | 7, 1, 1 => 0x5c160080a03005125c1705802030053dc04705c160080f03005301c17058023b80c0b804705c163d80f03005039c170580f028050a404705c1603c0a3d405039c1705802068050a404736cd903c0c0144f039c170080f030053d00e705c162800203c0c015c130080f030000e40e72ec170580a030050a9c03058020480c0140e70580203c0c01441039c17058400280c2d40e7
  | 7, 1, 2 => 0x4c020840f03005039c173ecfa03c0c0140e7228170580203c0c001c170ac0203c050a40e7228170586c03c0c015c17058c4030052a40e71800203c0c17c39039cc81d00f030050e40e705c160680c01480011c750580203c0c0b80e705c16028f903005039c170580f030052880e72ec170580c01447039c170580f030053e00e705c1603c0c0b8cc039c1704c0209c0c0140e7
  | 7, 1, 3 => 0x228160080c014a90e5c16008ee0840c01404705d020080f03005039c160280c014394040e705c2b03c0c01480039c170580203c0c400ff705c1603c0c014cc011c17058023f80c0140471d4160082703005039c1700873030052a40e705c1603c0c014fd039c8a244160080f0302f7244160080f2142f039c3c05c160080f0302e705c160280c0142e011cfc05c160280c0140e7
  | 7, 1, 4 => 0x5c162980f03005039c750580f0280c0140e72ec170280c0144f039c170580203c0c2380e705c1603c2e0a480039c170580f030052900e705c163b80a03005011c173100f0300513c0e70583a08c0f03005039c170580203c0c0b82a705c160280c0140e0ddc750580203c0c01404705c280080f030052f5c170580a0240c0140e705c1308c0f03005039c17058020800c014047
  | 7, 1, 5 => 0x5c1603c050a480011c17058020302e2a40e705c160080f03105411c8a05c163700f0305172280203c0c0144f0e5c1704c022c00c01404705c160080f0300540dc173340203c0c0140e70f0170580f0280c015c000500203c0c0000e605cf20084403005249c170580203cc20302e705c162600f03005195c170080f20c050980e70f017058020680c015c030582303c0c0140e7
  | 7, 1, 6 => 0x5c163700f0310a039c170590903c0c0140e705c132fc0a03005039c17020160080f0b80e705c164200c014a9039c170580f0280c41d04705c160080f03005419c170580203c54014b6705c020480c0144f039c170580a0302e038047000170580a030050118170580f0280c0142a705c1629c0c01451039c8a05c160080f15005705c130080f03005119c00058020840c014046
  | 7, 1, 7 => 0x5c3a0080f03000039c174300203c0c0140e7058020840c014a9039c750580203c050a40e705c1603cab03005039c170580f0300511c0e71d4160080f03005119c8a05c1603c0a0302e705c730800f03005039c170080f0302e13c0e705c160080c014a9011c170580f014293300e705c160080f0302e125c170580f3080a03005705c16008ee01429011c170080f0300542c0e7
  | 7, 1, 8 => 0x5c1608c0c014a9039c170591003c0c0140e71d41603c0c01480039c170590f03c0c0140e705c0209c0c0144f039c17020160080f01404704c590080f03005039c17058120180c0140e705c164380a03005039c3c05c160080f01429705c163b80c01480011c17058dc0280c01404705d0d0080f03000039c171f402030052a40e705c160280c014a9039c140080f03005038d77
  | 7, 1, 9 => 0x5c160080f41c29411c17320fa03c0c0140e705c0f0280c0144f039c170580f0280c0144970f0170580f03005201c172b80203c0c0140e705c160080f014290a9cf200844030050e40e700c9104c0203c05039c020840f0300513c0e705c080580f02805039c170080f0300513c04705c160080f03096039c170580203c0c0b89070580203c0c01512039c170580f030054440e7
  | 7, 1, 10 => 0x5c16008a70302e039c174540203c0c0140e705c160080c014a9119c170580f031072010470900203c0c01439039c3c05c16008ee03005705c161540f03005039c8a05c160080f0b829705c600080f03000039c170580f030052002a705c2303c0c0144f039d140580203c0c44c0e705c160080f308050a5c8a05c2b0080f030057044160080a03005039c170582003c0c0b80e7
  | 7, 1, 11 => 0x5c131100a03005039c160842003c0c0140e705c130080f02405011c17058b412c0c0143d705c16028050a40e011c8a05c1603c0c0b880705c160080f46005039c17058bf0300511c0e705c1603cc203005201c17058020d40c01404705c160080f03117039c170080f0302e0980e705c160800f03005011c1704d160080f0140e7160130080f03005039c1704c020780c014047
  | 7, 1, 12 => 0x5c1603d1a030050f5c170080f03005098047058c403c0c01439039c8a05c164640f030057228170580f028050a5c170580a1bc0c01404705c700084403005039c1405802030052a40e705c0203c0c0144f119c170580229c0c01404705c16030052a480039c173201629c0c0140e705c160080f0302e249c0304c0203c1a0140e705c022c00c0144f011c1704c1e0280c0140e7
  | 7, 1, 13 => 0x87303c0c01439039c170580f030052004972ec160081203005039c160e80203c850140e705c0f0280c01426039c172fc0a0300513c0e705c164780f0311d039c17058024700c0140e705c080580f01480039c17058a70280c0140e70ec170580a03005011cbb0580a030050e40e705c160280c0142f011c170580a46c0c0140e705c161380f0302e039c1704c5503c0c0000e7
  | 7, 1, 14 => 0x5c130080a03005011c0305c0203c050980e705c164880a0302e039c17008ee1cc0c2d40e705c160092103005039c170580212c0c0140e7044160081203005039c160c00203c0c0b80e70500203c0c0144f039c170580f0280c01492705c1629c0c0140e0f5c170580f0280c01520705c130080f030052d9c1704c0218c0c0140e705c160280c0140e47dc1703c0c0148013c0e7
  | 7, 1, 15 => 0x170581d030050398171c07403c0c0140e705c131b00f03005039c17058024980c0140e705c160092503005011c1600812030050e40e705c160092403005039c110580203c0c0b80e705c160080f0d02e039c170582003c050a40e705c16008ee03005125c8a1d4160080f03005705c0220c0c014a9039c17058020300548c0e7228170580f03005331c170584e03c0c014047
  | 7, 2, 0 => 0x5c1603c0c01528039c170580203c340140470583003c0a03005039c170580229c050a40e70ec3a0080f0302e039c9104c0203c0c0bc0e70c42b0080f03005039c17058440300511c0e705c160280c0140e0a9c160080f0302e0e40e7160160080c014a9039c17058c403c0c014c070c4130080f03005089c17059220280c0140470580203c0c01527089c160c00203c0c014047
  | 7, 2, 1 => 0x5c130080f030050ddc170580212c0c0143d705c1629c0c01480039c160c00f030050383d705c1603c350302e039c110580f0280c0140e705c1603c0a0d005039c170580203c050a49270580209c0c01439039c162607703c0c0140e7228170580f01429201c1705802030054ac0e7044160081a03005039c130080c014a90e40e705c160080c0152a039c170580a030054a40e7
  | 7, 2, 2 => 0x5c1600885014a9039c170584e03c050a40e705c160280c01501039c140080f030050980e705c1603c0c01532039c170580a030b50b80e705c160080c01531039c170580f4680c0153071600203c0c0144f039c3b0e80203c0c01404705c0f0300520026039c160080f030050e404705c160092f03005011c17058024b80c0140e705c021100c0152d039c170592c0080f030057
  | 7, 2, 3 => 0x5c163b80a030b5039c17058020300511c04705c1603c3503005011c1705802030052a4b6705c160080c014a94d1c1705802030052a5337058023b821030b5039c1704cdc03c0c1440e705c160ac0a03005039c7d0080f030050e40e70ec3a03c0a03005039c170580f030052009270580f0280c01439039c8a05c160080c014a9705c16008ee030b5011c170592f0280c0140e7
  | 7, 2, 4 => 0x58300080f01429039c8a05c080580203c05705c164e80f03005039c170580a030052d404705d3903c0a03005039c170580a0300503849705c160080f030054e1c17058020302e3dc04705c160080f0302e301c170080f030054dc0e705c160080f01536039d3504c0203c0c0140e70582303c0c01439039c17058e429c0c0140e705c1c0080f03005039c9505c160280c014047
  | 7, 2, 5 => 0x583003c0c01480039c170580f4f00c0140e705c160080c000a9039c170586c030052a40e705c0203c0c0144f2d9c1704c0f0280c0b80e7044160080f01429039c170584003c0c0fc0e705c16008ee15005011d3b05c160280c0140e705c130080c014c02a5c8a05c0203c0c0144f70580203c0c01441011c170080f2140513c0e705c163100c0b8a9039c1704c0203c0c0b8047
  | 7, 2, 6 => 0x5c163100c014a9011c110580f030052000e705c1603c3401480039c910580203c0c06c0e700c1704c0203c2e039c0005c160280c0143760580203c0c01439119c17058024680c01404705c160800c0140e011c91058020302f2a40e705c160080f030054fdc170080a0300513c0470c4160080c014a9089d3e0580203c0c0140e705c160093d03005039c16008b0030050e4047
  | 7, 2, 7 => 0x160160080f03005249c1705802031435080e7228170582003c0c015c162fc0a030050e40e705c0203c0c0004f039c171b00f0300513c0e705c16008ee2d429039c1704c0f0280c01404705c162c03503005011c1705941030052a40e704c100500203c0c015c170080f030055000e705c8d058020480c015c170580f0280c014c0705c130081a03005011c3b0e80203c050a40e7
  | 7, 2, 8 => 0x5c1603c0c51405039c170584a03c0c0140e705c16028052d429039c17058ee030b52000e700c1704c0203c05011c170582003c0c014b6705c160280903005011c910080f0302f13c0e705c1603c3501429039c170580203c055100e70ec3a03c0c01480039cfb0500203c0c0140e70c40203c0c0144f089c1603c0c014800e40e700c160081a03005011c1705802030052a4377
  | 7, 2, 9 => 0x5d490580a03005039c170580a0300517c04705c1600854014a9039c170080f0300513c377228170080f03005099c173c8020780c0140e7000170580a0302e01188a05c16008a703005705c160080f03005521c0305c1303c0a0140e705c160094703005039c1723402030052a4d7705c163700c144a9039c17008fa03c0c0000e705c160094603005039c02030052a44f0e40e7
  | 7, 2, 10 => 0x5c165340a03005039c17058de03c0c0140e705c160081f03005039c0203c83030050e40e705c16310050a4a9039c170580a0314c01404705cdc03c0c1444f039c130500203c0c0b80e705c1603c4b030050f5c170580f0302e11c0e752c170580a03005039c170a00203c0c0b80e705c160080c0b8a9011c170580203c050a4c0705c1303c0c0b880039c1705802030055280e7
  | 7, 2, 11 => 0x5c162600f0302e039c170580f0300511c0470c4170580a03005011c170080f0302e13c04705d4f0080f03005039c170a00203c0c01404705c161000f03051039c1704c0f0300520004705c0203c0c00026039c160081a030055380e705c2b0080f030050a9c31020160080f0140e705c1603c0c014c0201c170080f1500513c0e7228170584e03c0c015c170580a0302e2a40e7
  | 7, 2, 12 => 0x500203c4403005039c170580203c0c0b8bd705c0f0280c0b84f039c161100a030050e40e722817059220280c015c170a00f0280c0140e705c160280c014a9011c170580203c0c015537228160c00203c0c015c1704c0203c0c5480e705c165440a03005039c0005c2b0280c0140e605c161b00f03005249c130500203c0c01404705c0203005300a913dc1705802030055400e7
  | 7, 2, 13 => 0x5c160080f030ea039c17058b403c0c0b83d705c160080c0143e039c7504c0203c0c0140e705c2b0080c014a9039c0305c1303c052000e72ec170580a03005039c8a05c160080f0d005705c1303c0c014cc039c1704c023b80c01404705c163100f03005039c170d80203c0c0140e705c165540a03005039c1704c0203c0c01554704c1403c0a03005039c140080f0780c0140e7
  | 7, 2, 14 => 0x44160080a03005011c8a0580203c0c0143970580203c8501439039c3c05c130080f03005705d570080f03005039c1703c0a0300513c04705c160082e0a4a9039c170900203c0c0143d7044170580a03005039c172340203c0c0000e705c1603c0c01556039c0304c140080f0140e705c162600f03005011c170081a0300513c04705c160800f15005039c1704c0203c0c1b40e7
  | 7, 2, 15 => 0x58020280c01439011c170595903c0c0140e74d40203c0c01426039c1704c0203c0c0142a705c160302e2a480039cc80500203c0c0140e705d580080f0302e039c170580f0280c014bd722817058023b80c2d5c17059220800c0140e70580203c0c014392d9c1704c0203c0c2e80e7000170580a01429011817058be03c0c0b80e705c16370a703051039c8a0ec3a0080f030057
  | 7, 3, 0 => 0x5c130080f3080c015c170580f030055700e705c162f80f03005011c8a05c160280c014b5705c1603c050a447039c170580f0280c56c0e705c0203c2e0a44f039c1704c0203c0c41d04705c160082703005095c170a00203c050a40e70580203c0c0155a039c1705802014292a4047228170580f0d40c015c17058020480c0140e705c16008ee030b52d9c1704c0203c620140e7
  | 7, 3, 1 => 0x44160080f0240c015c130500f030052000e705c160095e03005011c1703c0c0b88013c0e705c2803c0c01480039c170580c014a920004705c130080f0141b039c160080f030000e40e70586c03c0c01439039c1705802030053000472281704c0203c0c0b9c580080f1100c0140e705c160080f0155d039c170580203c0c0b80e705c16028050a4a9039c170087403c0c0000e7
  | 7, 3, 2 => 0x22817058c4030052a5c170580203c050a4bd705c0f028050a44f039c171c0440280c0140e705c160081227c0c015c17588020780c0140e705c160096103005011c163703003c0c1440e705c160296003005011c1704c0a0300503804705c160082703005039c170589803c050a40e705c160084b0302e039c170080f0142913c04705c164200f03005039c1757c02030054a40e7
  | 7, 3, 3 => 0x5c162d00f014290f5c8a05c1303c0a03005705c1600812030050f5c1704c0203c055940e71d4160080c014a9039c17058dc03c341440e705c163700f03164039c17059610280c0140e705c160800c014b5039c160080f030050e437705c0f030052004f011d630080f0300513c0e705c16030052a4cc039c170085a03c0c0140e70003c05c160280c01581704c080080f0140e7
  | 7, 3, 4 => 0x5c023b80c0144f011c0305c160280c01404705c1612c0a03005039c171d00f0300559c0e72280305c130080f015c8d0080f030050e4d77058dc03c0c14439039c170582303c0c0140e70f01705802030052a5c170580f03005200bd72ec160081a0302e039c0005c160280c0142a605c165980a03005039c170583a0280c01404705c160084b03005011c11058020480c014047
  | 7, 3, 5 => 0x5c2b1380f03005039c1705802031072a5047044160640f03005039c17058020314301404705c16014292a480039c170596b0080f0300575a8130080f03005039c1704c0203c0c00004705c160080c014a90a9c170580a5a40c0140e71d40203c0c0144f039c160080f150050e40e705cc81d00f0302e039c1703c0c014cc13c0e70500203c0c0140e5a1c110580203c0c0b8047
  | 7, 3, 6 => 0x580203c0c0bd6f039cbb0581a0280c0140e705c16008c2030052a5c173207409c0c0140e705c130800f03005039c160080c014c02a439705c165b80a03005039c160080f030055b40e705c1303c0a03000039c3c05c0203c0c0144f705c0203c1e03000039c170080f1100c0000e70580203c0c0b839011c17058023b8542d40e70580203c0c0156c039cbb058020680c014047
  | 7, 3, 7 => 0x5c13008a703005039c171800f0280c17c0e705c1603c0c015715c1c1703c050a48013c0e705c163b82003005011c170580c014470380470441603c0a03005011c170080f0300513c2a700c1704c0203c00039c170582303c9f03005705c600080f0305f011c173207403c0c01404705c600580a03005011c11058020680c0140470580f0280c0b839039c8a05c160080c0b8a97
  | 7, 3, 8 => 0x580f0280c01439011c8a05c280080f03005705c165c80a03005039c8a05c1303c0c01480705c0203cc20300513dc1704c8703c0c0140e705c165d40f03005039c173380203c0c01568705c1603c0c01480039c170580212c050a40e705c16008ee03174039c17058bf0280c0140e7000170580a030051258170580f030055cc0e705c0203c0c41c4f411c17058025c80c014047
  | 7, 3, 9 => 0x5c160280c01574039c175e00203c0c0140e7228170580a030052a5c170080c014a913c0e705c160280c41c05011c1705802030052a449705c160280c0154e039c8a04c140080f0300575dc160080f03005039c110540203c0c0140e705c130080f03005249c8a05c1603c0c01447705c0805802014a9039c8a05c0203c0c0b84f705c0203c0c54826039c1705976030052a40e7
  | 7, 3, 10 => 0x5c160084003005011c8a05c162600f0300570580203c2e0a439039c17058025e40c01404705c130080f030e0039cbb05802068050a40e705c160b40203c0c0b9c170580a0300511c04700017058200300501181704c4e03c0c0140e705c162d00a03005011c170280c0144f03804705c16008ca03005011c170580203c660300570ac0203c0c01439039c170584b030052000e7
  | 7, 3, 11 => 0x5c160280c0157d039c1705802030055f00470580f0302e20039039cbb0581a030052000e704c140080f03000039c130c00203c0c0140e705c165ec0f03005039c171800203c5f0a40e72281703c0a0300513dc173207403c050a40e705c163100a03005039c173207403c0c01446705c160080f030055e9c170080f0300513c49705c1303c0c00080039c110580203c050a4047
  | 7, 3, 12 => 0x5c160080f5fc2e039c173c8021100c0b80e70580f028050a439039c8a05c16008050a4a9705c130580a03005011c17058020780c01404705c160b40f0280c015c170591a0280c01404705c6003c0c17c80039c1104c0203c0c0140e70441603c0c01480011c160080f014290e404705c16008a703005219c1705820030052a40e700c3104c0203c05039d7e058d903c0c0140e7
  | 7, 3, 13 => 0x5c13008ee030b5039cd305802030055f00e7228170580c014a9201c17090020480c0140e705c2003c0c0144f039cdb058d903c0c0b80e705c02030052a426039c170584e03c0c0142a705c160080c0b94a039c11058023b80c01404705c1603d8103005039c170581e0280c0140e705c130080f2e405039c8a05c162f80f0300570580f0300520039011c17058026000f030057
  | 7, 3, 14 => 0x614160080f03005039c17008a70300513c0e705c1603c0a03005611c170598303c0c0140e705c160080f03005609c1603c0c014cc0e40e705c1303c3503005039c173c8021100c01404705c161540f03000039c16008ee030050e404705c240080f0302e039c8a05c0203c050a44f705c1603c0a1a805039c17058023c00c0140e705c160080c014a9249c173702803c0c1440e7
  | 7, 3, 15 => 0x5c160300511ccc039c170080f0300513c92705c160b40203c050a5c3c0580203c0c01439705c160086303005039c8a05c0f030052004f705c160080f030054d1c17058025540c3dc0e705c160280c01589039c170584e030052a40e705cf21100a03005039c1704c0a030052d40e736c163640f03005011c17059880280c0140e705c163100c01587039c17058026180c0140e7
  | 7, 4, 0 => 0x5c160b40f03005201c170900f0280c0140e7630140080f03005039c1704c0203c0c014c0705c163700f030512f5c160080f030050e42a705c163100f0302e039c160c002030052a40e705c165540a0302e039c00044160280c0140e605c164880c01447039c170580203d8b0b80e705c166280c01480039c17058020280c01404705c240080f03005011c8a05c160084b030057
  | 7, 4, 1 => 0x5c16008ee0318f039c170902303c0c0140e705c021cc0f0302e039c170580f0302e5580e7044160080c014a9039c17058020d0052a40e72281704c0203c0c001c1704cc4030052a40e705c161b00f03005039d8e04c0203c0c0140e70580203c0c41c39411c170580203d8d0140e705c7003c6f03005039c1603c050a4800e40e705c4e03c0c0144f039cbb05c160280c0b80e7
  | 7, 4, 2 => 0xec3a0080c014a9039c160080c014a90e40e72ec170580a03005011c174880a0300513c0e705c166480f03005039c173c802110050a40e705c164880a03005125c300080f0300513c0e705c163100f03005011c0005c160d40c014046228160080f0302e0e5c8a2ec160081a03005705c160080f01591039c170599003c0c0143d705c160280c01542039c160080f3080c014397
  | 7, 4, 3 => 0x5c160280c0144f011c1704c0203c0c2380e7044170580a03005011c17058020480c0b80e705c021cc0f03005011c17654160080f03005705c166500f03005039c110080f0300513c0e70580a030050e40e011c170080f0d00513c0e736c163640f01429039c17058d003c0c0140e7228171800203c0c17dc170580a0300563c0e7228173207403c0c015c17058020300564c047
  | 7, 4, 4 => 0x5c160280c01439011c176640f030052000e705c160280c66005039c8a0580f0280c0143970080f0300513c39039c17058020300561c0470580203c0c01439125c170900203c050a40e705c1665c0a03005039c171cc0f0280c0140e705c16030052d447039c1705835030052a40e70c4160080f1880c015c1704c026580f0140e705cf21100c01480039c020847303c0c0140e7
  | 7, 4, 5 => 0x5c162601d03005039c170580203c0c0b804705c160480a03005039c1703c350300513c0e705c820580a03005011c0005c130280c01404605c16008270302e039c170900f030052000e705d9c0080f03005039d350580203c0c0140e705d9b0080f03005039c17008ee030b513c0e705c160081203005011c1704c020302e2a40e705c160099a03005011c17058dc03c0c1440e7
  | 7, 4, 6 => 0x2ec170580a01429039c170580f0280c0b80e705c130080c014a9011c17058230480c0140e7680160080f03005039c170080f0300567cd77678170580a03005039c17058c403c050a40e705c161d80f03005039c95058d903c0c0140e705830008a703005039c170280c014b513c0e7058020840f0302e039c163640f030056740e705c160080c014c02a5c17058e10280c0140e7
  | 7, 4, 7 => 0x5c160280c015a5039c17058ee0800c2d40e705c1608c0f0302e039c170087303c050a40e705c16009a403005011c1704c0a030052a40e705c160280c0143f011c17059a3030052a40e705c16008a70d005039c170580209c0c0140470582003c0c01439039c170581903c0c0140e705c1303c0c01447039c17059a203c0c0140e705c7d0080f0302e039c17009a103c0c0140e7
  | 7, 4, 8 => 0x5c7d0080f03005011c16008a7030050e40e705c130080f03096039c170580f0280c01404700c1704c02014a9039c170080f030056a40e704c0203c0c01512039c17059a80280c0140e705c1603c0c015a7039cf2160021100c0140e7058020840f03005011c170080f030053004f705c1609c0a03005039c17059a60280c0140e71141603c0a03005039c8a0580203c050a4397
  | 7, 4, 9 => 0x5c166b40f03005039c1704c0203c0c014bd705c16008b00302e011dac0580f030056ac0e705c1608c0f03005011c171f40f0280c0140e705c160081201429039c8a0580f0300520039705c160080f030056a9c0203c0c014260e40e7000170584b030050f5817058d90280c0140470582103c0a03005039c1704c9803c0c0140e705c7303c0c01480039c173100c014a913c0e7
  | 7, 4, 10 => 0x170580c0144701181705812030052000e705c8d0580a03005011c1704c5503c0c0140e705c132d00f030050f5c17059b10280c01404705c160080c014df011c170580203c0c1fc0e705c1603c0c145b0039c1705802030052a503705c1603c0c015af039c170580203c0c0b846705c1612c0a03005011c160080f030050e492705c16009ae03005039c1600812030050bc0e7
  | 7, 4, 11 => 0x5c162c00a03005011c170580f031b56d00e705c166cc0f03005039c170580209c050a40e705c1603c0c0b880039c8a36c163640f03005705c160082703005119c17320080080f0140e705c166c80f03005039c17058bf0280c0b80e705c1600840030b5039c160c00203c340140e7044160640f03005011c161380f030050e40e705c160081d03005039c8a05cf200844030057
  | 7, 4, 12 => 0x5c7d0080f01429039c170591903c0c0140e704c140080c014a9039c1705827030052000e72ec2b0081a03005039c170580f0280c01446705c160300511ca9039c170080c0b8a913c0e7228170900203c0c015c164880a030050e40e705c280080c014a9039c176dc160080f030057058020840f01429039c1704c0c014a92000e705c16009b603005039c140580203c0c0b80e7
  | 7, 4, 13 => 0x50160080f03005011c17058026f00c0140e705c16009bb03005039c17058026e80c0140e705c1608c0f01429039c160840f030052000e70580203c0c015b9039c170580f0300520004705cf21b04403005039c17058740280c01404758c160080f03005039c160080f0d0050e40e705c160080f031076e1c0005c0a0300513c04605c162fc0a03005011c1705802030053011f7
  | 7, 4, 14 => 0x22817058c403c0c015c140080f030050000e705c16008ee03005011c1704c0212c0c0140e70501603c0a03005039c170080f20c0c0b80e705c0f0300511c4f039c1705898030052a40e705c160280c01451011c170080c014a913c04704c080500203c05039c171f40f030052000e705c160080f03152039c3a0080f030056f40e7044150080f03005011c1608c0f030050bc0e7
  | 7, 4, 15 => 0x5c160080c014a92f5c8a2ec170580a030057058023b80c2d439039c17059c003c0c0140e705c0a030052a44f039c170580f030053300e705c163700f031bf039c170580f030056f80e7
  | 8, 0, 0 => 0x5c167080203c0c0140e80003c05c160080f03005705c160080f030050980e800c170580203c0c0b80e805d6204c0203c0c0140e805c133700203c0c0140e805c160095e03c0c0140e805c160080f030050fc0e805c160080f030056d00e805c160080c0142e2a40e805dc10580203c0c0140e805c160080f5800c01404805c130080f0300503804805c160e80203c0c0b80e805c1603c0c014a92000e8000750580203c0c0140e7
  | 8, 0, 1 => 0x5c600580203c0c0b80e800c170580203c0c01404805c160e80f0280c0140e805c160080f12c0c0140e8000170580203c0c41d04705c160080f70c0c0140e8000170580f014292000e705c0203c0c0142e13c0e8000170580203c0c0142a705c160080f5980c0140e805c160e80203c0c01404805c160080f030056e00e805c16008ee030052a40e805c160080f5840c0140e836c160080f030050e40e805c1603c0a5800c0140e8
  | 8, 0, 2 => 0x5c160080f031430140e805c160080f7140c0140e8228170580203c0c0145f805c165b80203c0c0140e80001705802030052a40e705cf20580203c0c01492805c0203c0c0144f7100e8244160080f030050e40e805c023b80f0300513c0e805c8d0580203c0c0140e800c170580f0280c0140e80008a05c160080f0302e70580203c0c014800e40e805c16009b103c0c0140e805c160080f5a40c0140e8000170580203cc2030057
  | 8, 0, 3 => 0x5cfb0580203c0c0140e805c162fc0203c0c0140e805c1603d60030052000e8000170580203c0c01449736c16008d903c0c0140e805c160080f0300567c0e805c600580f0280c0140e800017020160080f0140e7058e40080f030050e40e871c170580203c0c0140e805c160080f031070b80e805c0203c0c0144f7180e805c16008b003c0c0140e805c600580203c0c014048000170580a030050380472ec160080f0680c0140e8
  | 8, 0, 4 => 0x228170580203c0c014a9805c160080f030051440e805c160080f0310701404805c160080f030055380e82283105c160080f03005805c160080f030054140e805c160097203c0c0140e805c1637002030052a40e80ec1704c0203c0c0140e805c163b82003c0c0140e805c160e80203c050a40e805c130080f030050bc0e805c162d00203c0c0b80e80008a05c1603c0a030057000170080f0300513c0e705c160080c014a9038048
  | 8, 0, 5 => 0x5c160080f5e40c0140e805c130580203c0c0b80e805c1603c0a0300511c0e83c8160080f030050e40e8000170582003c0c0140e705c162d00f0280c0140e805c160080f030055bc0e805c16008ca03c0c0140e800c170580f030052000e805cdc0080f0300513c0e805c162d00203c0c01404805c0203c0c0144f03804805c1603c0a031070140e805c130500203c0c0140e805c160e80f030052000e805c160080f030055d00e8
  | 8, 0, 6 => 0x5c130580203c0c01404805c160080f1880c0140e8000170080f030050980e705c600580f030052000e805c16009c803c0c0140e8000170580229c0c0140e734c1705802030052a40e805cce04c0203c0c0140e805c160080f030055f40e80008a05c160080f01429705c160080f0302e038ff805c160084003c0c0140e82ec17058020280c0140e805c160080f0302e038d7805c600580203c050a40e805c163100203c0c0140e8
  | 8, 0, 7 => 0x5c163700229c0c0140e80580203c0c0142e0e40e805c162d00203c050a40e805c160080f0300506c0e80ec1705802030052a40e805c160080c0142f2a40e805c1603c0a03005038d7805c160080f030055c40e805c130080f030050000e805c130580f0280c0140e805c160080f0780c0140e805c1603d1a0280c0140e805c160080f41c050a40e8000170580203c0c014927724170580203c0c0140e80008a05c1603c0c014807
  | 8, 0, 8 => 0x5c080580203c0c0140e805c0203c0c0142f13c0e805c160080f030056240e805cf20080f1100c0140e805c130080f030052d40e8058023b80f030050e40e805c162d00f030052000e805c160080f72c0c0140e805c600080f0300517c0e8228170580203d600300582281704c0203c0c0140e805c700580203c0c0140e805c1603c0c41c052000e822817728160080f03005800c1704c160080f0140e8000170584e03c0c0140e7
  | 8, 0, 9 => 0x5c160080f01429038d7805c1600922030052a40e805c160095503c0c0b80e8000110580203c0c0140e7228170583a0080f03005805c167440203c0c0140e805dd00580203c0c0140e805c160080f030055940e805dcf0580203c0c0140e800017059220280c0140e705cc80580203c0c0140e80580203c0c014397380e805c160080f7340c0140e8000160c00203c0c0140e7730170580203c0c0140e80ec170080f0300513c0e8
  | 8, 0, 10 => 0x5c163700203c340140e805c160092203c0c01449822817059d20080f03005804c140580203c0c0140e800017058023b80c2d40e705c1603c0c01480038d7805c160080f0302e13c0e805c160080f030055080e805c130580f030052000e805c160082303c0c0140e80003b0e80203c0c0140e7058dc0c00203c0c0140e8000160080f030050e40e72ec170580203c0c0b80e82280305c160080f03005805c160080f0280c0140e8
  | 8, 0, 11 => 0x58dc0080f030050e40e805c160080f0300574c0e805c160080f0300564c0e8000170580a030052d40e7044170580203c0c01404836c170580203c0c0140e82ec170580f0280c0140e80580203c0c01439038048228170580203cc203005805c160080f030056fc0e805c160080f0300563c0e822817180160080f03005805c160080f0302e0e40e8000170580f0d40c0140e72ec170580203c0c01404805c024880f0300513c0e8
  | 8, 0, 12 => 0x228170580203c0c41c05805dd70580203c0c0140e805c167580203c0c0140e805c160080c014b52a40e805c160080f030050e404805c160080f031980140e805c130080f0300517c0e805c1603c0a0300513c0e805c160080f27c0c0143d805c160080f030057540e80580203c0c014397500e805c1665c0203c0c0140e82281705802030052a40e80001704c0203c0c0b80e705c160080f030054b40e805c160080f0300513c048
  | 8, 0, 13 => 0x1704c0f0280c0140e705c163840203c0c0140e805c160080f030057600e822817058b40080f03005805c160080f0480c0140e8228170080f0300513c0e805c820580203c0c01404800017058c4030052a40e7244170580203c0c0140e80001704c0203c0c01404705c160080f6680c0140e805c160080f030052000e805c1603c0a030050e40e805c162fc020280c0140e805c160080f0300561c0e8000170580203c0c014c07
  | 8, 0, 14 => 0xc310580203c0c0140e805c160080f030057680e805c160080f0142913c0e805c130080f030052a40e805c160b40203c0c0140e80000305c130080f0140e705c16008d903c0c0b80e80c4160e80203c0c0140e8764170580203c0c0140e80c41704c0203c0c0140e82ec170580203c050a40e805c160080f0300549c0e805c16008f9030052a40e805c160080f030054000e8678170580203c0c0140e805c0203c0c014b513c0e8
  | 8, 0, 15 => 0x17058020302e2a40e70ec160080f030050e40e805c1603c0c0148013c0e805c16008d903c0c01404805c8d0580203c0c0b80e805c160080f014290e40e805c160080f030056f40e82281704c160080f03005876c170580203c0c0140e805c166a00203c0c0140e805c16009a403c0c0140e805c1603c0a030050fc0e805c160080f09c0c0140e82ec170580f030052000e805c16009a603c0c0140e805c160080f030056940e8
  | 8, 1, 0 => 0x5c130580203c0c0000e805c166c40f0280c0140e805c160080f0300537c0e80001704c0f030052000e705cf20580203c0c0140e805c163640f030050383d805c8d0580203c0c01404805c16008440280c0140e805c0203c0c0144f7740e805c16009dc03c0c0140e805c16008b003c0c0b80e805c160080c0145f2a40e805c1603c0c014800e40e80000005c160280c01404605c163640f0280c0140e805c160080f2e40c0140e8
  | 8, 1, 1 => 0x5c1603de0030052000e8058024880f030050e40e805c160099003c0c0140e805c16008b003c0c014048000170580a030052a40e705c160080f0302e039048000130500203c0c0140e777c170580203c0c0140e805c160087403c0c0b80e8000170580f0300511c0e705c8d0580f0280c0140e8000170080f0302e13c0e705c162fc0203c0c0b80e8000170a00203c0c0140e70001705802030052a4047778170580203c0c0140e8
  | 8, 1, 2 => 0x5c161d00f0280c0140e8000170580203c0c014bd70001703c0a0300513c0e705c160080f0302e03822805c162fc0f0280c0140e805cdc0a00203c0c0140e805c16009e103c0c0140e8000170589803c0c0140e705c160087403c0c01404805c16008d903c050a40e8000170080f0300513c04705c162fc0203c0c01404805c1603c0c014806d00e805c162c00f0280c0140e805c160080f030510b80e80c41705802030052a40e8
  | 8, 1, 3 => 0x5de20580203c0c0140e805c16008ee03c0c0140e80001705802014292a40e7228bb05c160080f03005805c1603c0a030051440e805c0203c0c014a913c0e805c160086c03c0c0140e805d0d04c0203c0c0140e800017058b403c0c0143d705c8d0580203c050a40e805c130e80203c0c0140e805c163640f030052000e80c4170080f0300513c0e805c160080f0300514404805c1603c0a0300503904805c160080f030050b80e8
  | 8, 1, 4 => 0x5c160080f1100c0b80e805c160099603c0c0140e80580203c0c014b50e40e805c1603c0a0300503822805c167940203c0c0140e8790170580203c0c0140e805c16008b003c050a40e805c163700203c0c014bd8228170580203c0c0144f805c8d0580f030052000e805c160080f030052cc0e800017058be03c0c0140e705c160080f030057380e8228160080f030050e40e805c160080f0300578c0e805c1603c0c014806ac0e8
  | 8, 1, 5 => 0x5c163700203c0c1440e805c160080f1100c01404805de70580203c0c0140e80008a05c130080f03005705c160080f0142903904805c131800203c0c0140e805c162c00f030052000e805c160087403c050a40e8000170080f0142913c0e705c161000f0280c0140e805c162fc0203c050a40e805c160080f7980c0140e8228170580203c0c01439805c160080f030057180e8630170580203c0c0140e8000170580c014a92000e7
  | 8, 1, 6 => 0x5c160080f31c0c0140e805cc80580203c0c0b80e8000170580212c0c0140e705c1603c440280c0140e805c1603c0c0148003904805c8d0080f0300517c0e805c160080f0300559c0e805c1600960030052a40e805c160080f030053180e80580203c0c01439039e9805c161d00f030052000e805c160080f031e80140e80001703c0c0148013c0e705c160080f014510a40e805c162fc0f030052000e805cb20580203c0c0140e8
  | 8, 1, 7 => 0x5c0203d600300513c0e805c160080f27c0c0b80e805c167ac0203c0c0140e80001704c0203c0c0000e705c160080f0280c0b80e805cc80580209c0c0140e805c160e802030052a40e805c700580f0280c0140e805d620580203c0c0140e805c163700203c0c0140e805c130080f031070140e805c0203c0c0144f7a80e805c160080f0142903822805c160080c014a90391f805c1603c0c014512000e805d5f05802030052a40e8
  | 8, 1, 8 => 0x7b4170580203c0c0140e805c160080f25c0c0140e8000110580203c0c01404705cc80580f0280c0140e805c160080f0302e0383d822817058023640f030058000160080f0302e0e40e700c1705802030052a40e85f8170580203c0c0140e8000bb058020680c0140e705c1603c0c0148003822805cc80580203c0c01404805c163280f030052000e805c160080f030057b00e805c16008cb03c0c0140e805c132d00203c0c0140e8
  | 8, 1, 9 => 0x5ce70580203c0c0140e805c6005802030052a40e805c1603c0a27c0c0140e836c170580203c0c0b80e822817234160080f03005805c160080c014a94a40e800c170080f0300513c0e8000160080f030050e404705c160080f110050a40e805c160080f27c0c01404805c160080f0280c0140482ec310580203c0c0140e8000171800203c0c17c0e7000173207403c0c0140e705c164780203c0c0140e80580203c0c0145f0e40e8
  | 8, 1, 10 => 0x5c600080f0300513c0e87c4170580203c0c0140e80580203c0c014a90e40e836c170580203c0c01404822817058022c00f0300580c4160080f030050e40e805c1603c0c015712000e87c0170580203c0c0140e805c1603c0a030050383d805c1603c44030052000e805c130080f03005038d780001603c0a030050e40e70008a05c160080c014a9705c167bc0203c0c0140e834c170580203c0c0140e805c16009ee03c0c0140e8
  | 8, 1, 11 => 0x5cc80580f030052000e805c160080f7c80c0140e805c160080f031000b80e805c162d002030052a40e82ec170ac0203c0c0140e80ec170580203c0c0140e822817058021d00f03005805c160080f030056c00e836c170580f0280c0140e80008a05c0203c0c0144f722817058bf0080f030058244170580203c0c0b80e805c160080c41c052a40e805c160080f0302e2000e805cc80580203c050a40e805cc80580203c0c014468
  | 8, 1, 12 => 0x244170580f0280c0140e805c1603c9f030052000e805c1603c0a030052000e805c163840203c0c01404805c16009f403c0c0140e805c160080f014290383d805c0203c0c41c0513c0e8244170580203c0c014048000160080f014290e40e705c163900203c0c0b80e8000170582d0080f03005705c160080f0300520004805c16488be03c0c0140e8228170580203c0c01451805c160080f028050a40e805c16009f303c0c0140e8
  | 8, 1, 13 => 0x5cce0580203c0c0140e836c170580203c050a40e805c1305802030052a40e805c163900203c0c01404805c1603c0c014800383d8450170580203c0c0140e805c160080f030053300e805c1603c0a2500c0140e805c160080f03005300a9805c160080f0680c0b80e805c16008e203c0c0140e805c160080f030054280e80001603c0c014800e40e705c160080f030057d40e805cb40080f0300513c0e8244171f40203c0c0140e8
  | 8, 1, 14 => 0xdb058d903c0c0140e70580203d60030050e40e805cf20580203c0c0b80e836c170580f030052000e805c160080f0680c01404805c162fc0203c0c01437805df80580203c0c0140e8000173c8021100c0140e72ec1704c0203c0c0140e822817058027200f03005805c163900f0280c0140e805c1603c0a030050393087dc170580203c0c0140e805c160080c014a9038d7805c167d80203c0c0140e805c160080f2e40c0b80e8
  | 8, 1, 15 => 0x254170580203c0c0140e805c13008fa03c0c0140e805cf20580203c0c01404805c160080f030056740e805c160080f030053c40e805c130080f030050e40e8244160080f030050bc0e8000170900203c0c0140e70c417234160080f030058244170580203c050a40e805df90580203c0c0140e805c160080f014292000e805c1603c1a0280c0140e805c160080f030050000e805c130080f0300513c0e8228170580203c44030058
  | 8, 2, 0 => 0xbb05c160280c0140e76b0170580203c0c0140e805c160080f030054740e800017058c403c0c0140e705c160080f031b50140e805c160080a030050380482ec170580203c0c0142a822817320160080f03005805c160080f7ec0c0140e805cf20580f0280c0140e800c160080f030050e40e805c1603c0c0148003970805c160080f030052d40e8244170580f030052000e805dfa0580203c0c0140e805c023b87303c0c0140e8
  | 8, 2, 1 => 0x5c16009fe03c0c0140e82ec1705802030052a40e80008a0580203c0c01439705c167f40203c0c0140e805c130080f030050980e805c160080f030053dc0e805c16008ee03c0c0b80e8000170087303c0c0140e7180160080f030050e40e805c160080f3e40c0140e8228170580203c9f030058228170580203c0a0300587f0170580203c0c0140e805c160080f068050a40e805c163700f030051440e805c163900f030052000e8
  | 8, 2, 2 => 0x5c160080f3f80c0140e805c16008ee03c0c01404805c160080f030057740e800017058020480c0140e705c168040203c0c0140e805c160080f0240c0140e80580203c0c014394040e805c1603c0a030050b80e805c160080c014a913c0e805cf20580203c050a40e805e000580203c0c0140e805c0203c0c0144f039ff805c13008d903c0c0140e805c160080f030050b804805c1603c1a030052000e83f0170580203c0c0140e8
  | 8, 2, 3 => 0x5c160080f0300580c0e8000170580209c0c0140e70001704c02030052a40e705e020580203c0c0140e8058b40080f030050e40e805c132340203c0c0140e805c163b80f0280c0140e805cf20580f030052000e8000170580203c0c0b80e705c160080c014a90e40e805c160082003c0c0140e8228db05c160080f030058058023b82103c0c0140e82ec170080f0300513c0e800c16008d903c0c0140e80580203c0c41c050e40e8
  | 8, 2, 4 => 0x170580f0280c0140e7228170580203c0c015d8805e040580203c0c0140e805c160080f0142e0a40e805c163700203c0c0b80e8000160082103c0c0140e705c160080c014c02a40e82289105c160080f030058244170580203c850140e805cc80e80203c0c0140e805c160080f0302e038048228170580203c0c014808000170580203c0c01404705c160080f0314c0140e805c0203c0c0144f0e40e805c13008b003c0c0140e8
  | 8, 2, 5 => 0x5c160080f030052a40e822817058e40080f03005805c16008ee03c050a40e805c1603c0c0142e2000e805c160080f030053b40e80580203c0c01439038d7805cc8058dc03c0c0140e8000170582303c0c0140e705c160084e03c0c0140e804c160080f030050e40e805c130080f030050390480c4170580203c0c0140e805c130087403c0c0140e8000171f40203c0c0140e705cfb04c0203c0c0140e805c132fc0203c0c0140e8
  | 8, 2, 6 => 0x5c130080f03005038228228170580203c1a03005805c16009220280c0140e805c163b80f030052000e805c160080f030058180e805c163700f0280c0140e83c8580580203c0c0140e805c160080f3a40c0140e805c1603c0a0300503804805c160090e03c0c0140e805c16008d9030052a40e805c163700203c0c01404805c160080f030058140e805c164780203c0c0b80e805c130080f030051440e805c160081a03005038048
  | 8, 2, 7 => 0x228173c8160080f03005800017058bf0280c0140e705c168280203c0c0140e805c160080c50c052a40e80c4170580203c0c0143d82ec170584e03c0c0140e805c023640f0300513c0e805c1600a0903c0c0140e8000170580203c0c01446705e080580203c0c0140e805c8d05802030052a40e805c163700f030050383d80c4170580203c9f03005805c1681c0203c0c0140e805ce70580203c0c0b80e800017058022c00c014047
  | 8, 2, 8 => 0x5c1600874030052a40e805c160080f0d40c0140e8000170080c014a913c0e705c162fc02030052a40e805c163700203c050a40e805c130080f0780c0140e805c130080f1100c0140e805c160080f01429038048000140580203c0c0140e70ec170580203c0c0b80e805cb20580f030052000e805c160080f0302f0b80e805c8d0080f0300513c0e805e0b0580203c0c0140e8000170580f030052000e705c16008b0030052a40e8
  | 8, 2, 9 => 0x5c160080f0310701504805c160080f29c0c0140e805c160080f030058300e80ec170580203c0c01404805cf20586c03c0c0140e82ec160080f030050e40e805c160080c014512a40e805c160080f030050bc04805c163700f030052000e805c160080f46c0c0140e805c1603c0c0148003804805c022c00f0300513c0e805c160080a030052d40e805c1603c0c014802c40e805c160080c014a903904805c160080f030057a80e8
  | 8, 2, 10 => 0x5d0d0580203c0c0140e805c160092203c0c0b80e8450170580203c0c0b80e805c160080c014a9038228228170580203c0c0142e80580203c0c0144f0e40e805c16008ee0300503804805cc804c0203c0c0140e805c0203c0c0144f0390480ec170580f0280c0140e8000170080f20c0c0140e705c1603c0a030050bc0e805c1600a0d03c0c0140e805cbf0080f0300513c0e805d5f0580203c0c0140e805c1603c0a1bc0c0140e8
  | 8, 2, 11 => 0x5c160092203c0c01404805c0203c0c0144f038228000130080f030050e40e705c160080c014a95f00e805c16008ee03c0c014b6800017058440280c0140e7320750580203c0c0140e805c160080f030058400e805c130080f0280c0140e822817058023b80f030058000580580203c0c0140e783c170580203c0c0140e805c16390dc03c0c0140e805c0203c0c0145113c0e805c1631002030052a40e80580203c0c014398380e8
  | 8, 2, 12 => 0x5c160080f030b50b80e805c1603c0c0142f2000e8000170580203c0c014b6736c1704c0203c0c0140e8228170580203c0c0b80e80008a05c160080f03005705c160080f3080c0140e805c600580203c0c0140e80ec170580203c050a40e805c160080f0142f0a40e805c160080f032120140e805c164880f0280c0140e805c1600844030052a40e805c168440203c0c0140e805c160080f4940c0140e805c130080f030050383d8
  | 8, 2, 13 => 0x170586c03c0c0140e72441704c0203c0c0140e805c160080f030052d404805c130080f030052000e822817058dc0080f03005805c16008ee03c0c2d40e805c160080f032140140e805cc805802030052a40e805c160080f0302e4740e805c160080f031070140e805c130080f0300503968805e130580203c0c0140e800017058020280c01404705c160092f03c0c0140e805c160080f030054040e80ec170580f030052000e8
  | 8, 2, 14 => 0xc910580203c0c0140e805c160089f030052a40e8234160080f030050e40e84ec170580203c0c0140e805c1603c0a030052d40e805c160080a030052a40e8000910580203c0c0bc0e705c160080f0302e3dc0e8000310580203c0c014227244160e80203c0c0140e8254170580f0280c0140e805c160080f0300511c0e805c162d00203c0c0140e8228170580f0280c0140e8000170580203c0c0000e70c4170900203c0c0140e8
  | 8, 2, 15 => 0x5c16009223b80c0140e805c160080f4680c0140e805c0203c9f0300513c0e805c0203c0a0300513c0e8058022c00f030050e40e8000170580203c0c01437705c162600203c0c0140e805c160080f27c0c41c05805c160080c014a95080e805c160080c014a90383d805c16008ee03c540140e805c164880f030052000e8000160080c014a90e40e705c162d00212c0c0140e805cc80080f0300513c0e805c1603c0c014803300e8
  | 8, 3, 0 => 0x580203c0c0143903904805c160080f0305f0b80e805c162d00203c0c0143d8228170580203c050a40e805c0203c0c0144f0383d805c162c00f0d40c0140e8000172340203c0c014d7700017058dc03c0c1440e7058021d00f030050e40e836c1705802030052a40e805c164580203c0c0140e805c160080f030055900e80000203c0c0144f0e40e7058bf0080f030050e40e805c130080f0680c0140e805c163100f030052a40e8
  | 8, 3, 1 => 0x2283b05c160080f0300580c417058020480c0140e8228170580203c0c0142f836c170080f0300513c0e805cf204c0203c0c0140e805c160080c014a961c0e8000170580203005300a97228170580f030052000e8000170580203c0c0b804705c16008be03c0c0140e80580203c0c014510e40e805c160080f014b50a40e800c160080f0680c0140e805c1600a1603c0c0140e805c160080f030058540e805c160080f0240c014048
  | 8, 3, 2 => 0x5c160080f0302e2a40e86b0170580f030052000e805c165340203c0c0140e805c168600203c0c0140e805c1603c0c6d4052000e805c160080f0314c01404805c1603c0a0300517c0e852c170580203c0c0140e80c4170580203c0c0b80e805c1600a1703c0c0140e82441705802030052a40e8000170580f0280c0b80e705d490580203c0c0140e805c160080f0300517c04805c1603c0c014b52000e805c160080c014a92000e8
  | 8, 3, 3 => 0x5c160081a030052a40e80c4170580f0280c0140e805c130080f030050b80e805c160080f8640c0140e80580203c44030050e40e822817058024880f03005805c160080f030052a404805c165440203c0c0140e8000170ac0203c0c0140e70c4170580203c0c014048244170080f0300513c0e805c1639002030052a40e8000170580f0280c01404705c0203c0c0148013c0e805c16008ee030052d40e800017058020680c014047
  | 8, 3, 4 => 0x5c160080f030058740e8000170580f0302e2000e7044170580203c0c0140e805c160080f0302e44c0e805c13008ee03c0c0140e8870170580203c0c0140e805c160080f0145f0a40e805c160080f0302e3980e80c4170582303c0c0140e82ec170580203c0c0140e805c1603c0a030052a40e805ce40080f0300513c0e805c160080f0300586c0e805c1600a1a03c0c0140e8000170580203c2e0a40e705c160095503c0c0140e8
  | 8, 3, 5 => 0x5c160080f5800c0b80e80c4160080f030050bc0e80c4170580203c050a40e8000170580f0300520004705c16008fa03c0c0140e8000170580f028050a40e705c160080f0300587c0e86301704c0203c0c0140e8320160080f030050e40e805c160080f030058380e805c1603c0c0145f2000e805cc80087403c0c0140e8000170580203c050a404705cf205802030052a40e805e1e0580203c0c0140e805c0203c1a0300513c0e8
  | 8, 3, 6 => 0x5c160080f7800c0140e8000170580f030053300e705c160080f030053000e800017058023b80c0140470580203c0c014390383d80c4170580f030052000e805c160080f032220140e8884170580203c0c0140e8880170580203c0c0140e805c160080f014292a40e80580203c9f030050e40e805cf20080f0300513c0e805c820580203c0c0140e80580203c0a030050e40e8228170580203c0c014b58
  | 9, 0, 0 => 0x5c160080f030050383d8000160080f030050e40e705c160080f27c0c0140e805c160080f0280c0140e805cc80580203c0c0140e805c160080f1100c0140e805c160080f0300503822805c160080f030051440e805c160080f0300503904805c160087403c0c0140e8000170080f0300513c0e705c162fc0203c0c0140e805c16008b003c0c0140e80001705802030052a40e705c8d0580203c0c0140e805c16008d903c0c0140e8
  | 9, 0, 1 => 0x5c160080f030052d40e8228170580203c0c0140e805c160092203c0c0140e80ec170580203c0c0140e805c160080f030050bc0e805c163700203c0c0140e805c160080f03005038048000170580203c0c0140e705c16008ee03c0c0140e805c160080f030050b80e805cf20580203c0c0140e805c160080f0680c0140e805c163900203c0c0140e8244170580203c0c0140e805c160080f030052000e836c170580203c0c0140e8
  | 9, 0, 2 => 0x5c130580203c0c0140e805c162d00203c0c0140e805c160080f031070140e80008a05c160080f03005705c600580203c0c0140e800c170580203c0c0140e805c160e80203c0c0140e805c160080f5800c0140e8000170580f030052000e7000170580203c050a40e705c160080f030052a40e80c4170580203c0c0140e8000170580f0280c0140e7000170580203c0c01404705c160080f0300517c0e8000170580203c0c0b80e7
  | 9, 0, 3 => 0x1704c0203c0c0140e705c160080f030050e40e805c160080f0300513c0e82ec170580203c0c0140e805c160080f03005038d78
  | 10, 0, 0 => 0x170580203c0c0140e7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffaebffffaebffdbffffffff5fd512ca25a0aca551fc40db0035015779eef2fb9ed57e1df9e7fe77f5e4bf897cabf800480024820940fffffff59bacbfffffffdbeff5ffd1fca3fa0fca7d1ffc0ffe03fc2bc97f12f957f2bcfe3c6d861a80abb4d7797d4d6abb0efcf3ff2bf
  | 0, 1 => 0xaf25fc4be55fcaf3f8f1fe3c7e67ffffffffffff801200092082503ffffff6fb57f3ffffffeda65a81996595cb275979913bb792cdebffffaebdbed0e8ffdbfffb6996005512ca25a0aca551fc40ff003f03bedffbbfdffff32b776fb5dbffffff5d7eb37597ffb7fffb7dfebf
  | 0, 2 => 0xffffff9008000ffffffe92892007fe410bfff0107fe9112ffffc003ff20856fb0083ff48896da64001fff5d72010001ffb7ffd2512400fffaebffffaebffdbffffffff5fd792fe25f2afe579fc78db0c3503ffffff6fb57f3ffffffeda65a81ffffffffffffffffffff6d32d40
  | 0, 3 => 0xaf25fc4be55fcaf3f8f1fe3c7e657907425f2874578dc78ff1e3a32bc96d12f956d2bcfe287f8f1f81fff5d7797d4d7ffb7ffdf7ff6bf55de7bb49aa4b55f877e59ef95fd792fe0000000579fc7849041003e8fe516d05653e8ffe06da01a815e4bf897cabf95e7f1e3fc78fcc
  | 0, 4 => 0xaf25b44be55b4af3f8a1fe3c7e000028a000028a001200000000502bc96d12f956d000900049041281ff9042fffc041ffa444b6d32000fa3f947f41f94fa3ff81b6806a07fffffc804000001200000000003fffffe4020003ffffffa4a24801f47f28fe83f29f47ff03ff80ff0
  | 0, 5 => 0x55de7b900800055f877e10890005510c221a08c25503c40c3003103fffffffffffffffd8896da65281ffdbfab7dabf800480024820940ffc8215bec020ffd2225febd0007fffffedf6afe001200092082500cd34d469b14d0cdd8890da64281ff9042fffc041ffa444bffff000
  | 0, 6 => 0xff3ffc7fe5ffc002400124104a07ffd75ffffd75ffedfffdb4cb003e8fe51fd07e52a8fe207f801f81996595cb275979913bb792cdebf551a6834a4a68550077001fc01e7f9ffe3ff2ffe001200092082503fffffffffffffffffffeda65a81ffffff2010001ffffffd2512400
  | 0, 7 => 0x4100800410003800078001c0286d01da0d501aae03bf00f7c0ffe8fe51fd07e5000900049001280a1b4076835407ffb7ffdb7df6bffffffffffe020fffffffffffa007fe41088040007fe911249448000000001bfdfffc0000005b5db7fff47f28216c0d7f47ff01256d40f
  | 0, 8 => 0x55da6bb4bea6b55c077e01ff81fffffdabffffda001200092082503ffb6d44020003fffea924a248015e004097c80415e24043fc780000005146ff7fff00240016d76dffffffffedf6afe001200092082500000000904a80c0000001259a57ffffffffffffffffffffffffffff
  | 0, 9 => 0x37de8001fdf002ddda00007fffd1fca2da0aca7d1ffc0ff403f001411e022911e014e01c1e0f0719fffdf72010001fff7ffd2512400af25fc4be55fcaa3f881fe107e07d16ca3fa0aca7d1fd40ffe03f03bedffbbfdfffc009000490412815fc3df87fe3df5f8f1ff0c7fc4f
  | 0, 10 => 0xc003801a003ffdbffedbefb5ffffffffff6ffe001200092082503fffffffffffffffffffffffffff996595cb275979913bb792cdebfffc8217ffe0200009ddb241035fffe410bfff0107fe9112ffffc001407840f00384140e1c01e700760a03c207801c20a070e00f3803b0
  | 0, 11 => 0x55c8213cbe02055d022479ff8007fe410adf60107fe9112ff5e80004120044020003ff6fffb6fbed7fffffffffffffffffffff6d32d40af25fc2412a03af3f8f0934aa19fffd75ffffd75ffedffffffffafffffffe4020003ffffffa4a24801ffdbfa2010001ffff5e92512400
  | 0, 12 => 0xffffff9008000fff622492890005792fe25f2afe579b010db0c2503fffed5ffffed000900049041280abbcf7a692308abf0efe2912840af25fc4be55fcaf3f8f1fe3c7e67ffffffacdd65e656eede4b37afeab965f2d6d65eabfe23ff80ff87ffbcf7fffdcf7fff4effffff3bf
  | 0, 13 => 0xaa00004b40000aa12001fe000007ffffffffffff8012000920825015779eef2fa9ad57e1df9e7fe57ff45b28fe82b29f47f503ff80fc0ffffffdbed5fcfffffffb6996a066596572c9d65e644eede4b37afffcb7f1ff957f000900049041281ffffff2010001ffffffd2512400
  | 0, 14 => 0xffffb51008000fffffa492892007d1fca3fa0fca7d1ffc0ffe03fc3fffed44020003ffffe924a24801f41000fe80001f424403ff80000ffc8217ffe020ffd2225ffff8007f9ffe2df2afe001200092082503fefffbffdfffc00900049041281ffdb6afffeb69ffff54bfffffc0
  | 0, 15 => 0x55de7bbcbee7b55f877e79ff9df8000001209501ffedfff6df7daffff2084f2f8083ff48893effe000006fbd4827fbe005bbb40285fffaf1222cbe4a23af1252bfe3c019ffe4108804fefffe91124944affd5779eef2fb9eea88e2028840a01ffffff2010001ffffffd2512400
  | 1, 0 => 0xfa3f947f41f94fa3ff81ffc07f85792fe25f2afe00120009208250332cb2a924a92f322776b259ad7fff9042fffc041ffa444bffff000ccb7dee593fdfccadddbc966ffffff6febfffafe7ffb112ffffe50143692ed06a92d4301d78070e07e0b80d7017c0d60b800fc007f00f
  | 1, 1 => 0xfa3f947f41f9405e407f242fca7aaef3dde5f73daafc3bf3cffcefffffffffffffffffd8897ffff2815e4bf897cabf9547f1036c20d40fafb87f75bb87fac7f8f87c3e3980000000000007fedfff6df7dafc000001bfdfffc0000005b5db7fffff5d7b7da1d1ffb7ffffd7ae8c
  | 1, 2 => 0xaf25fc4be4020af3f8f1fe3c2005512ca21a0aca5513c40c3003503ffffff6d25653ffffffffa25f81544b280000001547f1012400400af25b44be55b4002400124104a07ff6febfffafe001200092082503fffffef2fb9efffffffbeffef7f5e4bf897cabf800480024820940
  | 1, 3 => 0xfffffffffffffccadddbed76ffffd1fca2da0aca7d1ffc0ff403f03ffb7f44020003fffebd24a248015e4bf897cabf8a1c8e1e4ba7973af25fc6ff7fff00240016d76dffffffffde5f73dfffffff7dffdefffcfff1ff97ff000900049041281ffff6afffff69fffff4bffffff0
  | 1, 4 => 0xaf25fc4be55fcaf3f8f1fe3c7e67ff6dabfffada7fffd52ffffff03e8212bfd0012fe84896fff0001e0b80d7017c0d6ab80efc03ff03fff3fb47fe5fb4002400124104a002e035c05f03582e003f001fc03ffffffe40200000090001259a57fffdbfab7dabf9ffec44b6d32940
  | 1, 5 => 0x55e9a53cbf1a455d5aa479ffe207ffd75ffffd75ffedffffffffaffff208462b0083ff48893eaf4001ffffffffffffe00480024820940fa3f947f41f94aa3f881b6006a07ffd75da4d525ffedfff6df7dafd43680ed06a80d4301c38070e067ff9042ffd8041ffa444bfffa000
  | 1, 6 => 0xffffff9009fdfffffffe92896a07ffffffffffff8012000920825001411e022911e014e01c1e0f0719ffffffffffffff47ff03ffa0ff01048011008000104020400810007fe435ffff035ffe913fffffc03c17008402f8080170009000fe001fffffffffffff5e7f1e3fc78fcc
  | 1, 7 => 0xff3ffc7fe5ffcff3fff1fffc7fe751bca37a0fca751fec0ffa03fc3ffffffffffffc00900049041281ffffffa692309fffffff2d12c40ffffffdbed5fcffffffffebd7e62aef3dde5f73daafc3bf3cffceffbacf3b9f4ef3fba3f76f3d9bdffffffff20100015e7f1e12410400
  | 1, 8 => 0xaf04784be4478af3a071fe3c1c62aef3dcc5623c2afc3bf3c5e8e33ffffffffffffd4390814974f281f5ff2ffeb7f2ff5fff1fff87ff305002008a40200510020783c0000000000000000578dc786d161a32bc97f12f956d2bcfe3c7f8f1f81ffffffffffffea1c8e1e4ba7973
  | 1, 9 => 0x50da03b41aa0350c070e00810007fffffffffffffffffffffffffffff2085ffffed3ff48897ffff7e00a00d001480d00a000e0007800cefb2eaeff7aebef9bdfbff7ef5fd7f2ffe5ffaffd7ffc7fff1fff3fffffff6d25653ffffffeda25a81ffff6afffff69fffff4bffffff0
  | 1, 10 => 0xffc8217ffe020000000124100007ffffffffffff82f203f920ca5001749ae02fa9ac17015f800fe07fff9042fffc041ffa444bffff000ffffffb41aa03ffffffe93cba19d792fe25f2afe579fc78ff1e3503e8fe5bfd07e5fe8ffe2fff01fe7544b289682b29547f103fc00fc0
  | 1, 11 => 0x7d1fca3fa0fca7d1ffc0ffe03fc3e8fe51fd07e52a8fe207f801f81fffffffffffffffffffffffffffffffffff49f94fffffffffc97f87ff4d288040007febd5249449003e8fe504000003e8ffe024a008000000000000001ffb7ffdb55a68c
  | 1, 12 => 0xffe9a57fff1a4ffd7aa5ffffe2055000021a00005501000c300000332cb2b9f4ef3f322776f359bdfffd7fbdffa7fbffd7ffb7ffcdfff50da03b41aa0350c070e01c3819fff6febfffafe7fffd7affffff33fcfff1ff97ff3e8ffe07ff41fe1544100868210154071030c00c00
  | 1, 13 => 0xaf25fc4be55fcaf3f8f1fe3c7e67ffffffffffffffffffffffffffc000000000000017001f800be01e0000000000001df37bf5b6dd6bfff08207fe4020ff12221fffc0002aef3dde5f73daafc3bf3cffceff77fbefd66eb2f77e7fff67bfd7ff47f28fe83f29f47ff03ff80ff0
  | 1, 14 => 0xaa21844341184aa0788186006207d1fca3fa0fca7d1ffc0ffe03fc3badf7bbf4ff7f32b776fb59bffe006fbd0003fbe005bbb40000fffafe5ffcbff5ff002400124104a07ff6febfffafe7fffd7affffff300086100004610001620000018815e4bf897cabf9ffffffffffffff
  | 1, 15 => 0xaa21844341184000400104004205792fe25a0aca579fc78ff043f001701ae92fa9ac17001f805fe07fffffffb7d8041ffffffffd7a400ffffffffffffffffffffffffffffd1d403fa0d407d0dfc0ffe03ac373eb2fd66eb2f7327f7f279fd7e0b80d2017c0d00b800e8007f00c
  | 2, 0 => 0xfffffffffffff55fc77f7dffdfffffffffffffff80720079209e50c0000000000002a80e2020800800abbcf7797dcf600400004020100fffffffffffff502470125d04b87fe410bfff511ffe9112ffffc0cc0000012f957f00000005b0d1799fffffffffffff544f1034c20d40
  | 2, 1 => 0xfa2d945b41594fa3fa81fe807e07f9ffe3ff2ffe579fc78ff1e3f33fffbefffffbefffefffffffff7ffff5d7ffff5d7ffb7fffffffebf0037de8001fdf002ddda00007ffaa4f2d5e4972daa5c3ad3cf34effe8fe51fd05653e8ffe07ff01f81f5ff2ffeb7f2ff5fff1fff87ff3
  | 2, 2 => 0x55de7bbcbee7b55f877e79ff9dfff5fef7ac9d65ff5ffededf37affff2085fff8083ff48897fffe001ffffffa692309fffffff2d12c40aa21840000000aa07880820020000000037fbd758000000b6bb6afc1601aa02d81ac16001e800fa01ff47f28fe83f29f47ff03ff80ff0
  | 2, 3 => 0x50da03b41aa03000000000000007d1fca3fa0fca7d1ffc0ffe03fc2a886110d04612a81e20618018815e4bf897cabf95e7f1e3fc78fcccdb6faedb7efbcdb9dfbf97efdffffffffffffffd51fc40ff083f03e8fe51fd07e53fffffffffbffff996595cb275979913bb792cdebf
  | 2, 4 => 0x496695fd792fe25f2afe579fc78ff1e3f33ffffffffffffebcfe3c6d861a815e4bf897cabf9547f103fc20fc050da03b41aa0350c070e01c3819f7dbff77fbffff7dfefdffbf7ffebc97f12f957f2bcfe287f8f1f81ffffffffffffe00480024820940
  | 2, 5 => 0xff3ffc7fe5ffcff3fff1fffc7fe5792da25f2ada551fc40ff083f0000480a000280c000142800000660000000000001ffb7ffdb7df6bf50da01341aa0050c070401c3818286d01da0d501a80038000e000c1432004d0680014300810070e0000b80d7017c0d60b800fc007f00f
  | 2, 6 => 0x37de80015dc002ddda00007e600028a053229a001200012080503fffffe4021453ffffffa4a24a81ffffffffffffea1c8e1e4ba7973fffffffffffff50e470f24914a002e035c05f03582e003f24bfcafd43692ed06a92d4301d78070e07f544b289682b2800480024800940
  | 2, 7 => 0xfffffffffffff002405b24104a7ffffffc804025fffffff4944903ebc97f12f957f2bcfe3c7f861f81f45b28fe82b29547f103fc00fc0ffffffffffffffffffffffffffffd1fca3fa0fca751fec0ffa03fc3ffb6d5fffd6d3ffd8897ffff281ffffffffffffe00480024820940
  | 2, 8 => 0xaf25fc4be55fcafff8fffe3ffe7d792ff65f2affd79fc7dff1e3f3d5721aef2f81ad57409f9e7fe01e669a6a34d8a6866ec4486d3214055de7bbcbee7b55f877e79ff9dfa86d01da0d501a86038700e1c0cfebfe5ffd6fe5fe8ffe07ff01fe0006fbd0001cb6005bbb400007bf
  | 2, 9 => 0xffc8217ffe020ffd2225ffff95f8000001209501800000000a140cffcfff1ff97ff3fcfffc7fff1ff9ffffffffffffeabf8efefbffbffffffff98ac478ffffffefabd3c65792fe25f2afe5513c40d3083503ffb7f56fb57f3fffebd7faf5f9800000000000000013bb492cd6bf
  | 2, 10 => 0xfffaebffffaebffdbffffffff5ffd1fca3fa0fca5513c40d3003502bc97f12f957f2bcfe3c7f8f1f99ffffffffffffe00480024820940fffffffffffff00240012552cb9aaefbfde5f7bfaafe3bf3cffcffffcfed1ff97ed3fcffe87fff1fe0a1b4076835406a180e1c93cf2bf
  | 2, 11 => 0xffda23fffea23ffd272fffff819ffffffde5f73dfffffff7dffdefccd34d469b14d0cdd8890da642800b80d701580d00b800fc007a00cfffffffffffff55fc77f7dffdff80000037fbfff8000000b6bb6fffe8fe51fd07e53e8ffe07ff01fe1ffd34afffe349ffac44bffff840
  | 2, 12 => 0x4a800004b000005a0000007d792fe25f2afe579b010ff1e250000000029914d0000000090402815fc3df87fe3df5f8f1ff0c7fc4fffffff9008e5bffffffe92893dffffffffffffffffffffffffffffebc97f022911e2bcfe3c3e8f0f19bbfdf7fb7fdf7bbf3ffff3fffbf
  | 2, 13 => 0x4341184000000104004207fdfff7ffbfffffdfffdffff7ffc000001bfdfed00000005b5db7e0000000dfefffe0000002daedbff0000000000000ff1bff0dbec35e7fffffc8040007ffffff494490023493e126953e234e63c7e0f1f19fff5d7ffff5d600000024820800
  | 2, 14 => 0xffffff9008000ffffffe92892007d7fcbffa4fca7d7ffc7ffe0bfc3e8fe51fd07e53e8fea07ff01f81f5f70feeb770ff58ff1f0f87c7300004a800004b000005a0000007ffffffedf6afe7ffffffff5ebf33ffffffffffffc17901fc90ff29e0b80d7017c0d600000000020000
  | 2, 15 => 0xeeb3cee7d3bcfcc8dddbcd66f7fffffffffa4fca7ffffffdb44b50003000e006800c0300038000e006a1b4072010000a180e1c0102000fa3f947f41f94fa3ff81ffe6ffffffffffffffff801200092082502bc97f10604322bcfe3c768b1d19fff5d7ffff5d7ffb7fffffffebf
  | 3, 0 => 0x501a003400a00500070001c00185792fe25f2afe579fc78ffbf7ffffffffe402280fffffffa4a24867ffdb6afffeb6800480024820940fa3f947f41f94fafff8fffc3ff9fffffffffffff8012285920825cfe8fe516d05652a8fe207f801f800000000000001ffb7ffdb7df6bf
  | 3, 1 => 0x45967aacb6e7b45b857a797e9dfffffffc8040007ffffff4944900332cb2b964eb2f322776f259bd7fffffffffff5d7fffffffffffebfeeb2cae7d3acbee8bddbcf66f5fd7f2ffe5f6afe57ffc7fff1ebf315479e0f2939e154e1dc1e7f0779df0040dfec041df24043fefd000
  | 3, 2 => 0xff3ffc5be55fcff3fff1febc7e677dbff72c9d65f7dfefdedb77afc0000000000003ff6fe936fbed61f47f28fe83f29f47ff03ff80d40000000000000050c070e01c3819fd1fca3fa0fca7d1ffc0ffe03fc0cd34d460b10c0cdd8890ca64201ffffffffffffff47ff036d20d40
  | 3, 3 => 0x9dda000035ffffffffff6ffe7fffffffffebff000000002d81ac000000000da01ffff5d7fb7f5d7ffb7ffff7ffebfffc8217fff1a4ffd2225ffffc205712ee25e0aee571fc68ff123f33ff208442f8083ff488924afe0015e4bf897cabf9185b1a3d868fcc
  | 3, 4 => 0x5c06b80be06b05c007e00190007fffffedf6afe579fc78ff1e3f32bc97f12f957f014f01c5f0f1799ffffffffffffffffffffffffffffaff957f5bf94fafff85ffc3ff87d1fca3fa0fca7d1ffc0ffe03fc3ffebaffffebafff6ffffffffd7fffffff2010001ffffffd2512400
  | 3, 5 => 0x15c86b90be06b15c027e00bf807d792fe25f2afe579fc78ff1e3f33e8fe51fd07e53e8ffe07fa01f81ffffff217c0d7ffffffd257f40f05c06b800800005c007e00090007ffffffffffff88321029248a50000df7a0007f7c00b77680001a81fe5bf8ffcabf9fe7f5e3fff8fcc
  | 3, 6 => 0xffdbaf4dbefb465792fe25f2afe571fc68ff1a3f315779eef2fb9ed57e1df9e7fe77e0b80d7017c0d60b800fc007f00ffa3f947f53f97fa3ff81ffc2ff9fd3fcabfa4fca7d3ffc2ffe0bfc3badf7bbf4ff7fbaff76ffd9bffe000000000000000000000000000
  | 3, 7 => 0x55de313cbee3055f872479ff9d802e035c05f0358280038001e00300000000007f7c000000000017ff5e4bf897cabf95e7f1e3fc78fccaf25fc4be55fcaf3f8f1fe3c7e65792fe25f2afe579fc78ff1e3f30000001bfdd7f00000005b5db798abbcf7797dcf68950ab4d2ed3bf
  | 3, 8 => 0xfffffffdbfefbffffffffbfffdf800b2d400072d80142ad00000eff77ebaff6febaf7767fffe7ffd7e006fbd0000000005bbb40000400dcbedafd93edbdcb9fdbf9e6fdfffef3dffff73dfffd3bfffffceffff78c5fffb8c3ffe9c97fffe761f47f28fe83f29f47ff03ff80ff0
  | 3, 9 => 0xffffffffffffffffe77fffffdff800000165b73d800000034bb4efffffffffffffff77f7ffff7ffffffffffffffc041fffffff6d32400fffaebffffaebcc89ddbed76f5f80000000000007fedfff49449003fffffffd20003fffffffff248000000000000001f437f01b7806b0
  | 3, 10 => 0xffffb57ffe020fffffa5ffffa007fffffffffffffffffffffffffffe8fe51fd07e5140f1c05f7017e0000000dfec0400000002daed00055de7bbcbee7b503870079d01d800000000000007fe91126df7c003faeb2bff4eb2ffa6ff6fff9bd7ffffffffffffffffffffffffffff
  | 3, 11 => 0xfffffffffffffffffffffebd7e67fffffffffffffffffffffecbfc0009770000577000b63400001f99fffffffffffffffffffffffffffffffffbc08e10ffffffefbc93d82aef3dde5f73daaf81123cffc403ffffffff6ff7ffffffffffbfffe0000000000000abb0efcb3df2bf
  | 3, 12 => 0xffedfd7ffe020ffffaf5ffffa006c1f483e80f486c1cfc0fce03ec3fffed5ffffed3e8ffe07ff41fe1fffffffffdcf7fffffffffff7bf0000000000000335222412890007fef3dde5f73dfffd3bf7dffcefffffffffffffffe8d8807ff412819be5d7cb7f5d79b93bff92ffebf
  | 3, 13 => 0xffffffffffffffffffffffffffffd1fca1e007087d1ffc07de01ec3fffffef2fb9efffffffaca64a00028042005804002800480032000ffffffbcbee7bffffffefbffbdf801bca0000fca0016ec000003fc0000001bfdfffc00000049041281f47f28fe83f29905bb03da80ff0
  | 3, 14 => 0xfffffffffffffffffffffffffffffffffffa4fca7d1ffc0ffe03fc15779eef2fb9ed57e1df8c264201f43c20fe81c21f474e03ff803b0fffffffffffffefbfdfbff7effffffffffffffffd79b010ff1e2503ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 15 => 0x37de8001fdf002400000004a07d1fca3a80d407d1ffc0ede03ac3ffffffffffffffafff6fffdbffffffffffffff69fffffffffffff0febfdeffd3fdfccadddbed66fffffffdabffffda7ffb112ffffe503ff79effff8083ffe9dfffffe001fffffffffffffffffffffffffff
  | 4, 0 => 0xffffffff49f94fffffffffc97f81100820120082110300003000103ffffffffffffd40f1c05f7417e1ff98f2fffc8f1fff44ebffff38cfffffffffffff55fc77f34994a07ffffebfffffe7fffffafffffff3fffffffffffffe8ffe07ff41fe1ffbcf7fffdcf7ffe444bffff100
  | 4, 1 => 0xffffffffffffffffffffffffea000000037a0fca0000000b6a02fc3ffffffffffffebcfe3c7f8f1f98ab98f2797c8f0abf04e8f3ff38cfffffffffffffffffaf5fffffe67f9ffe3fa0fca7f9fff8ffe43fc3e8fe51fd07e53e8d8807ff01281ffff6afe93f29fffff4bff92ff0
  | 4, 2 => 0xffedfd7fff5fcaf3f8f1fe3c7e67d1fca3fa00007d1ffc0ffe01003ffffffffffffc14f01c5f0f1799ffffffffffffeabf8efefbffbfffffffffffe020fff6225ffff8007fffffde5f73daafe3bf3cffceffffffffffffffffcfffc7fff1ff8abbcf7797dcf60a700e0f07838c
  | 4, 3 => 0xfffffffffffff55f42257dffca07fffffffffffffffffd2ffffffc15779eef2f808157e1df9e7fe001fffffffffebf9ffffffffffffcc55de7bbc08e1055f877e79c91d87fef3dffff73dfffd3bfffffceff77fbeff6ffbef32a776fa5dbf7ffffffffffffffffffffffffffff
  | 4, 4 => 0x7fef3dffff73daafc3bfbeffcefffffffffffffffffffffffffffffffffff797c041ffffffdf7ff400
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0c261f18c2ffc0cc9c1227150000000000000001f800000000000038e670398e400e0cd8e37632a1e01f803c01f800000000000000ffffffe1918c2fffffffc122715781f803f00f80781ff80ffe03fc03c03f007803f03c003000000000000000381c000000000071bb000
  | 0, 1 => 0xf00fc01e00fc0f3f0f1fe3c7e67ffffffffffff800000000000003ffc3f807803f3ff033200000001996184c32318599019938244e2afff0c201e00c0ffc0cc800000000000000000000001f800ff003f033ec3f987c63fb32033270489c55ffe184c323185ff819938244e2a
  | 0, 2 => 0xffffff8000000ffffffe00000007fe0003fff0007fe0000ffffc003ff00000780003ff000000000001ffe1840000001ff819900000000fff0c27fff8c2ffc0cc9fffff1507807e00f007e079f87800000003fffffe07803f3ffffff80000001fffffffffffffff819900000000
  | 0, 3 => 0xf00c001e00c00f3f0c1fe3c7e407806000f00600780060ff1e3820000000000000000fc007f871f81ffe184381c001ff8199071bb000000e3980000000038336000000007807e0000000079f87800000003c0fc000000003c0ffc0000000000000000000000007e003fc38fc0
  | 0, 4 => 0xf000001e00000f3f001fe3c7e000079ec00039e801f99b000007543c0000078000000000000000001ff8000fffc001ff800000000000f03f007e01f00f03ff0000000007fffffc0000000000000000000003c3bf600000003cfcfd80000000001c003800c00007e603fd80fd0
  | 0, 5 => 0xe398000000003833600000007ff8e331f8ce37fe3e64e39139abfffffffffffffff000000000001ff81f803c01f800000000000000ffc00001e0000ffc0001fe3c0007fffffc0f007e000000000000000cd3cf679b9cf4cdfccd8fb763abe00000fc1c001e000003ffbb000
  | 0, 6 => 0xff3ffc7fe1ffc000000000000007ff8613fffc617fe066400000003c0fc01f807c0000fc007f801f81806000c00300180018038200e20ff3ffc7fe1ffcff00ff001fc01e07877e0ef037e000000000000003fffffffffffffffffff80000001e07e730000001e07fe6c0000000
  | 0, 7 => 0x3800038000c0787f81ff0ff81ffe07ff00ffc0ffc0fc01f807c0000000000000001e1fe07fc3fe07fffffffffffffffffffffffe000fffffffffff8007fe00000000007fe000000000000000001ffffffc0000007fffffffe07e0003fc1ffe07fe00007f00f
  | 0, 8 => 0xfffffffffffffffc0ffe01ff81fffff803ffff80000000000000003ff00000000003fffc00000000001e000003c00001e00003fc78000000f3dfffffff003f337fffffff87877ec0f007e000000000000000000001f87fc0c0000007ffffffe001c73381cc72007e66ffdbbfd5
  | 0, 9 => 0x3fff8001fff003fffe00007fff81f800000000781ff80ff003f03c3c4e988464ebc3e30e0e47834dfffdf70000001fff1ffc00000000f00fc01e00fc003f001fe007e00000000e00000001f800ff603f033ec3f987c63f800000000000001e06273c41f273e00f86f8e3be65
  | 0, 10 => 0xc003801e003fffffffffffffffffffffff0ffe000000000000003c0fc01f83fc03c0ffc07ff77fe0180180030018018001838040e08ffc0007ffe000003fffe00007ffffe00030f80007fe0000ff9f0000003800700180000e0c00e3003201f9d8c3be0d8c1ff079071c419a
  | 0, 11 => 0x1c0e000000000038dd80007800000f00000780000ff1e0000c13c067839c07ffffffffffffffffffffc3e31fdffffffc00000000f00fc7e1ff030f3f0f001c38198780600ef70600780060ff7ef823fffffe0000003ff033200000001ff81f80000001fffe1e00000000
  | 0, 12 => 0xffffff8000000ffc0000000000007807e00f007e078000000000003c0fc01f83fc0000000000000000001c73c7e338c007066f8e44e6a0f00fc01e00fc0f000c1fe3c7047ffffff0c8c616640664e09138a803000e007800c03fc03ff80ff87ff9c73fffcc73fff066fffff195
  | 0, 13 => 0x1fe000007ffffff0f8c7f0000000000000000038e6703800000e0cd8e376001e00000fc00001e07e003ff80fc00f0efd81e00fc0f3f3f6000000000000000000000000000e0003803fc03f1ff803f000000000000001ffffff00000001e7e7ec0000000
  | 0, 14 => 0xf03f000000000f03ff000000000781f803f00f80001f980ff603f43fffc000000003ffffc000000001e00000fc00001e000003ff800000f00001dee0000f00001fefd8007f9ffe00f007e000000000000003fefff9ffc7ff800000000000001ff8000fffc001fffe003fffffc0
  | 0, 15 => 0xe3980000380038336381c0c20000003f0ff81fffffffffffffffff00007038003ff00000e376000007ffffc3fffe007fffc0387fff0f3f0381e1f030f00f0ffe3c019ffe0000000fffffe000000003ffc0038e670398e7ff1f3271c89cd4001c730000000007e66c0000000
  | 1, 0 => 0xf03f007e01f00f000c01ffc071000001c000001c00000000000000332c308000000332033200000000000000381c0000000003fdbb000ccbfffe191fffccbffffc1227ffffe07e3fff07e7fe0000ffffc003fffffffffffffff03ff8078e07e1f81ff03fc1fe1f801fc007f00f
  | 1, 1 => 0xf03f007e01f000fc00fe003f8078007000e07300001c1801c6ec643fffffffffffffff00007fffe0001e01f803c01f8007e00000000000f0ec59dee6c50f073c7c6e1f2c80000000000007ffffffffffffffc3c409fffffffc303027fffffffffe18403c0181ff81993fc78e08
  | 1, 2 => 0xf00fc01e00000f3f0f1fe3c0007ffffff1f8ffffffffffe3913ffffffffe0000003ffffffff801f800000000000000007e00000000000000000000000000000000000007fe07e3fff07e000000000000003fffffe70398e7ffffff8e37632bffe3fcc7e33fc00000000000000
  | 1, 3 => 0xfffffffffffffcc80cc9c1227150007000000000001f980ff003f003c03f000000003cfc3c000000001e01f803c01f9e181e1c03870330f00fc7ffffff0000001fffffff80071cce0731c801f99b1c6ec657c0fce1f807ce000000000000001e07e00fc1fe01e07fe03ffbbff0
  | 1, 4 => 0x380000038003f031fe1c7e20000000e07000001f800ff6eff03c003fff8003ffc0003ffff0001e1f81ff03fc1ffff81ffc03ff03fff3f007fe1f00000000000000007ff8fff1ffcffffe067f009fc0bffffffe00000000000007fffffffff81f803c01f9ff800000000000
  | 1, 5 => 0x31c61c0f9c60007cc838ddf357ff86130f8c617fe0664ff9f38abff00000000003ff00000e070001ffff84fffff8400000000000000f03f007e01f00003f00000000007ff86100000007fe066400000003c3fc0ff87fc0fc303c38070e067ff8000ffc0001ff80003fff8000
  | 1, 6 => 0xffffff8001fffffffffe000000007877ecef737e8000000000000000000e000000e000e00c0e070309fffffffffffffe07fe03ff80ff0304f019e0e701304030600c1808ffe07fffff07fffe007fffffc03c3f000007f80003f0000000fe001ffffffffffffe1e7e1e3fc78fcc
  | 1, 7 => 0xff3ffc7fe1ffcff3fff1fffc7fe6018003000c00601fe00ff803f83c0fce7f83fce400000000000001ffffffc7e338dffffffc0000000ffffff81e00fcffffffffe3c7e600071cce0731c80000001c6ec003ffc7198fc671bff1f3271c89cd5ffffff00000001e7e1e00000000
  | 1, 8 => 0xf003801e00380f38031fe3c0c200071cc00001c001c19b1c0e0613fffffffffffffc300000070e001e1fe07fc3fe07e1ffe1fff87ff300000000000000000000381c0000000000000000079f878ff1e3f303c03f007800003cfc3c7f8f1f81fffffffffffffe181e1c0387033
  | 1, 9 => 0xf0ff03fe1ff03f0c0f0e00000007ffffffffffffffe0664fffff8abff0001ffffc03ff00007fffffe01e01f803c01f81e001e0007800ccfb0c261f18c2cf80cc9ff3e71507e07fc0ff07f87ff87fff1fff3ffffffe0000003ffffff80000001fffe00ffffe01ffffe03ffffff0
  | 1, 10 => 0xffc0007ffe000000000000000007ffffffffffff87e007f000000003ffffe07ffffc3f03ff800fe07fffe204ffff205ff81813ffff022fffffffe1ff03ffffffe01c381987807e00f007e079f878ff1e0003c0fc0ff807c0fc0ffc3fff01fe7e06200c403201e07f803fe00fe0
  | 1, 11 => 0xf0f1026211902f0c0c0801020117818003f00c00781fe00ffe03f80003800700180000fc007f801f81e07e73fc1fe73e07fe6fffbbff5fffffffe01f00fffffffffc07f87ff8e300000007fe3e6400000003c0fc000000003c0ffc0000000000000000000001ffffffffc78fcc
  | 1, 12 => 0xfff1c67fff9c6ffc7cc9fffff357fe00031f80007fe0000e391000332c3098fc671b32033271c89cd5f97f84ff23f85f97ff93ffc4ffaffffc7fffffc7ffc0fce01e381d87807e0ef707e079f878ff7eff33fcfff1ff87ff3c0ffc07ff01fe1ffe184c7e3185ff819938e44e2a
  | 1, 13 => 0xf003801e00380f3f031fe3c7e207877ecef737e879f9fbff7eff7400000000000003f003f800fe01e00000000000019f7f9f3fe7cfeeff00007fe0000ff00001fffc00000001c0e0701c001c0181c6ec61332fbef864630b32e3fff0489c55807c00f803c01807fe03ff80ff0
  | 1, 14 => 0xf00c401e00c40f070c1c6207247807003f00300781f980ffe03f4332c309864630b32033270489c54007e730003e72007fe6c0000ff50fc0ff81fe0ff000000000000007fe07e3fff07e7fff878ffffff3000c7180006718001f3200001cd41e01f803c01f81e7e7effdfbfdd
  | 1, 15 => 0xfff1c663f19c60000000000000007807e0000000079f878ff003f003f03ffffffffc3f003f807fe07fffffff03c0001ffffffffc78000ffffc27ffffc2fffffc9ffffffd7818003f00c007800600ffe03883f3ff0ffe7ff0ff303f3f078fc761f81f803fc1f81f801e0007f00c
  | 2, 0 => 0xfffffffffffff003833638dd8cafffffffffffff80600070001c00c0000000000003ff1f3271c89cd4001c73381cc7200000000000000ffffffffffffff000f0001c00187fe0003ffff81ffe0000ffffc0cc00000007803f00000007f8f1f99fffffffffffffff8f9938e44e6a
  | 2, 1 => 0xf000000000000f03f001fe007e07f9ffe3ff0ffe079f878ff1e3f33fffbefffffbefffe3ffffffff7fffe184ffff185ff819938244e2a000efd80006fd003f3f600007ee8007000e00300001c1801c600643c0fc01f800003c0ffc07ff01f81e07e03fc1fe03e07fe0fff83ff1
  | 2, 2 => 0xe399c0e639003833600000007e5fe130c8c617e5ffe4e09138abff0319fff831bff00327fffe015ffffffc7e338dfffffff8e44e6afff1c60000000ffc7cc800000000000003fffc610000000fffff8a83e03f807c03f83e003e000f801de07e00c003001e07fe03fe00fe0
  | 2, 3 => 0xf0ff03fe1ff03000000000000007fffe33ff8fe37ffffe4fff13febc0c4018806403c01f0071c01cc01801f003001f0187e1e3fc78fccccb0fa61918faccb8cf9f93e7d77ffffffffffff801f800ff003f03c0fc01f807c03c0ffcdfff77febf9e384c723385f9819938244e2a
  | 2, 4 => 0x1fffffff87807e000001c079f878ff0e3f13ffffffffffffc3cfc3c000000000000700000070007e003fc00fc0f03f01fe0ff01f000f0601c1818e7d87f30f8c7f67dfe7cff9f3fb83c03f007803f03cfc007f8f1f80001c73381cc7200000000000000
  | 2, 5 => 0xf0efc1de06fc0f3f3f1fefc7ee07800000f0000001f800ff003f0000fc0e0007c0c0003c3800000660000000000001e07fe6fffbbff5f0ff007e1ff00f0c0f0001c3818787f81ff0ff81f80078000e000c3c30001f878003c300000070e0001e01fb03dc1fa1e001ec007b00d
  | 2, 6 => 0x3fff80000fc003fffe00007e600079ecf3739e801f99b1f6ec757fffffe0001cf7ffffff800003abffffffffffffe000060c0183011ffffffffffffff0c0f0e000000007e07fc0ff07f87e007fffffffffc3fffff87ffffc303ff8070e07e000000000000000000000000000
  | 2, 7 => 0xfffffffffffff00000fe0000007ffffffc00007ffffffff0000003c3c03f007803f03cfc3c7f801f81e00000fc00000007e003fc00fc0ffffffe1f18fefffffffff3e7f7781f803f00f80601fe00ff803f83ff0001fff8003ff00007fffe001fffffffffffffe1818100204022
  | 2, 8 => 0xf00fc01e00fc0fff0fffe3ffe787807fc0f007f879f87fff1e3f3c3f03fe77f83fc3f003f8e3fe01e601e733c1ce72607e66c7dbb1d5f0ff3bfe1ff3bf0f8f3e39df8db800700ce0730080001830060c047c3fc0ff87fc0fc0ffc07ff01fe0007fff0000c72007fffc0000195
  | 2, 9 => 0xffc0007ffe000ffc0001fffffff8000003f0ff81800000000e1c0cfc0fce1f807ce3c0ffcc7ff71fe81e1dfb3bdcdfa007066c71bb195ffffff8000038ffffffe381c0c207807e00f007e0783860e3103923ff03f007803f3fffc3c7f8f1f980000000000000007fffffffffff
  | 2, 10 => 0xfcb0c27f9f8c2fc80cc9fffff15781f803f00f807803e00e3803983ffc7f98fc67fbffff3e7fcf9fddffe1fcffff1fc00000000000000fffffffffffff000000001c381980079ece0739e801f99b1c6ec757fcfc01ff87c03fcffc07fff1fe1e1fe07fc3fe07e181e1ffffffff
  | 2, 11 => 0xffff03fffff03ffc0f0fffff81987877ece0731c879f9fb1c6ec6540c38f671b98f40cfccd8fb763aa1f81ff03c01f81f801fc007800c000e399c0e639003833638dd8ca8000000ef737e8000000ff7eff77c0fc01f807c03c0ffc070401c41ffe38cffff38dff80003ffff000
  | 2, 12 => 0xff80000ff00000fe000000787807e00f007e0780000ff1e000000000079b9cf40000000fb763abffe3ffc7ff3ffff8f9ff8e7fe6fffffff8000639ffffffe00000cafff87f3fffc7f7fffe7cffffffb83c03f000000e03cfc3c0e070309997df7fb3fdf79971ffff3fffbf
  | 2, 13 => 0x63f19c60000001c7227357fdfff3ff8fff7fdfffcffff3ff8000001ffffc000000007fffffe0000000fc1fe720000003ffbbff50000000000000ff3fff1fffc7fe7fffe100000007ffffe4000000003003e006003e030e03c7e0f1f19ffe184ffff18400000000000000
  | 2, 14 => 0xffffffe211902ffffffe0102011787f81ff00f80787ff87ffe03fc3c0fc01f807c03c0fc007ff01f81ffff8ffffff8fff8ff9f8fc7e7b0fc0ff81f00ff0fc00fe002200787877ec0f007e079f9fbff1e3f33ffffffffffffc3f003f800fe01e1f81ff03fc1fe00000000000000
  | 2, 15 => 0xfff1c663f19c6cc80cc9c1227157fffffff00f807ffffff0000000003000e007800c0300038000e007e1fe070000001e181e1c0000000f03f007e01f00f03ff01ffffffffffffffffffff87e0064001100283c03f006003003cfc3c70081c11e06000fc1f001e001803ffbbe20
  | 3, 0 => 0xf03f007e01f00f000f0001c001807807e00f007e079f878fffffffffffffe0007c0fffffff80000067ff8000fffc00000000000000000f03f007e01f00f0fff0fffc3ff9fffffffffffff8000787000000cfc0fc00000000000fc007f801f8000000000000001e7e7effdfbfdd
  | 3, 1 => 0x3800000380038030381c0c27ff87f00000007fffe7c000000033fc31987c631b3f033270489c55ffffffffff185fffffffffffe2afff0c263f18c2ffc0cc9c72271507e07fc0f007e07ff87fff1e3f300038e070018e000e0cc0e3703299f0000c3e00019f00003fe7c000
  | 3, 2 => 0xff3ffc01e00fcff3fff1fe3c7e667d87f30c8c6167dfe7ce09138a80000000000003ffffc07fffffe1e07e00fc03e01e07fe03ff800000000000000000f0c0f0e01c3819f81f803f00f80781ff801c600640cd3cf670398e4cdfccd8e37632bfffffffffffffe07fe000000000
  | 3, 3 => 0x3fffe00007fffffffffff0ffe7fffffffffe3ff000000007f83fc000000000fe01fffe184fb3f185ff81993f3ffe2affc0007fff9c6ffc0001fffff3506006000c0060061f860ff103f23ff000007f8003ff0000000fe0001e01f803c01f818001838040e08
  | 3, 4 => 0xfc0ff81fe0ff0fc00fe00000007fffffc0f007e079f878ff1e3f303c03f007803f000e00c0e070309ffffffffffffe1e7e7effdfbfddf0ff007e1ff00f0fff01ffc3ff8781f800e00300781ff80ff603f433ec309f7fe30b3e03327ffffc55ffffff03e018dffffffc004400a
  | 3, 5 => 0x3fcfff9ffe7ff3fc03fe00ff80f87807e00f007e079f878e0103823c0fc01f807c03c0ffc07f801f81ffffff03fc1ffffffffc007f00f0fc0ff80000000fc00fe00000007ffffffffffff98201830060c04400fffe0007ffc00ffff80000001fe01f8ffc01f9fe7e1e3fff8fcc
  | 3, 6 => 0xffff0f1fffffe607807e00f007e061f860ff103f203f3bfe77f9bfc3fe0ff8e3fe33e000073001c072000006c003b005f03f007e1ff03f03ff01ffc3ff9f83f80ff07f80f83ff83ffe0ffc732c309864630b32ff327fc89fd41f818c03e018c1f80190004400a
  | 3, 7 => 0xe001c0e600003830038dd8c807e07fc0ff07f8780078001e00300000000007ffc00000000001ffe1e01f803c01f8007e063fc38fc40f00fc01e00fc0f3f0f0381c0c207e07f00f807f07ff87cff1f3f38000001fff83f00000007fffff98001c73381cc7200000000000000
  | 3, 8 => 0xfffffffd9fefbffffffff9fffdf80071cc00031c801c19b0000065732c309f67e30b3203327e7ffc54007fff0000000007fffc0000000ccbec27d91ec2ccb8fc9f9e27dd78071cff0731cf81c19bffeec657ff3801fff9803ffe0c07fffe321e1fe04fc23e05e1ffe13ff84ff2
  | 3, 9 => 0xffffffffffffffff8337ffff8ca8000000e0731c80000001c6ec657fffffffffffff32e3fffe7fff7ffffffffffc001ffffffc0000000fff0c27fff8c2cc80cc9c12271500000000000007ffffff00000003fffffff800003fffffffff000000000000000001e07fe03ff80ff0
  | 3, 10 => 0xffff007ffe000fffff01ffff8007e5ffdffcfffdfe5ffffffffffffc0fc01f807c0000e0c00e300320000000fffc0000000003ffff000000e399c0e639003830038c00c800000000000007fe0000ffffc003f2c309fe4630bf203327ff89c55fffe73ffffe73ffffe6fffffff5
  | 3, 11 => 0xfffffffffffffffffffffe3c7e67fffffffffffffffffffffe03fc00003f000003f000fc3c00001f999f7dfffbffdff9f7fffffffffffffffff9c00600ffffffe38c00c800071cce0731c80000001c6ec003fffffffe47f0bfffffffff89ff40000000000000007066c71bb195
  | 3, 12 => 0xffc0fc7ffe000ffff0f1ffff800601f003e00f00601c780fce03ec3fffc01ffffc03c0ffc07ff01fe1fffffffffcc73fffffffffff1950000000000000337f3363edd8eaffe71cce0731cfffc19b1c6ec657fffffffffffffc000007ff000019fe1ffc3ff1ff9f819ff827fe2f
  | 3, 13 => 0xffffffffffffff03ff37ffddffaf81f800e00300781ff801c600643fffffe70398e7ffffff8000000006807b00dc07a068006c003b005f03f399c0e639f03ff3638dd8ca801f800000f80001ff8000003fc0000001ffffffc00000000000001e07e00fc03e0180018038200e20
  | 3, 14 => 0xfffffffffffffffffffe38dd8caffffffff00f80781ff80ffe03fc00038e670398e400e0cd80000001e01c00fc00c01e070603ff80190fffffffffffffcfbfcf9ff3e7f77ffffffffffff8780000ff1e0003fffffff83fce7fffffffff77febffffff3bdcdfbffffffffdfbfdd
  | 3, 15 => 0x3fff8001fff00000000000000781f803000c00781ff80e0803883ffffffffffffff2fff27ff89ff5ffffffffffe01fffffffffffff0fcbfc27f91fc2cc80cc9c1227157fff803ffff807fe0000ffffc003ff38e7fff8003ffe0cdffffe001ff9dfbfffcdfbfffe7effffffdd
  | 4, 0 => 0xf03f39fe01f00f03ff37ffc07f819a082013008219a380003000103ffffffffffffc00e0c00e300321ff8070fffc071fff0063ffff184fffffffffffff003833600000007ffffe3fffffe7fffff8fffffff3c0fce7f83fce7c0ffc07ff01fe1ff9c73fffcc73ff80003ffff000
  | 4, 1 => 0xffffffffffffffffffffffff8000000003f00f800000000ffe03fc03c3bf677b9bf43cfc3c7f8f1f98000070381c070007006071bb184fffffffffffffffff0f1fffffe67f9ffe3f00f807f9fff8ffe03fc3c0fc01f807c03c000007ff00001fffe00fc03e01ffffe03ff80ff0
  | 4, 2 => 0xffc0fc7ffe0fc0f3f0f1fe3c7e6781f803f00000781ff80ffe00003ffffffffffffc00e00c0e070309e07e73fc1fe72007066c71bb195fffffffffe000ffc0001ffff8007fffffce0731c801c19b1c6ec657ffffffffffffffcfffc7fff1ff8001c73381cc7200700607038184
  | 4, 3 => 0xfffffffffffff000000038dd8007fffffffffffffffff80ffffffc00038e6703800000e0cd8e376001fffffffffc1f9ffffffffffffcc000e399c00600003833638c00c807871ccef731c879c19bff7ec65732fbeff67fbef32033270489c55fe7ffbffdfffbfe7ffeffffbffd
  | 4, 4 => 0x7fe71cffff31c801c19b1c6ec657ffffffffffffffffffff0489c55ffffff381c001ffffffc71bb000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 547 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 547 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 547 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 547 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 56
  | 7 => 451
  | 8 => 369
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfdeb5354f8363ab8f49caaa1f0306a18edf01186ecb57cdbe8f796a3e26077d7dccb9d03dcba3b0ddaa8924ad769e0c8cf204c28c6879387c4c8ce47b6535f64b505f538afce4a39a3388baca09b24829b08c4ca9728fbb793d8068790e071958772036a8103f17f803e318b7d139666743815e570c0bbf66a149ade6738cd136208bf5661ed80ad61bcccf457e428fc4d62cd3c4b5109ff4a0fa38044def1ec41794027416a52a03cc93e833b34187f357ebc9d33a84f05321832a223cab69e200331371bfdf0071ae9a55518e8d3af1802cd5114824db90f274cd0060b1a2f
  | 7, 0 => 0x239b7d67239816802355f387231151c222ee679722776461224177ba2194411821833ea1215c1ba8211c5a1e200418632003596b1ebb6f221de4bfcf1dc784f71cf51ab41cbc460c1c71e4881bad90161a8af6b419f6988819a37236199cc2f1193ad3a71815c0da17e67a6017858bd8175861371720c066134569fd12373fbc120d0f3e11b81b06118dea881097216f10680262105fae6e102d253b0e582bd30e470e660db707c50d69f8b309380fd408ec05ad085814c60821f78a07c4f17b07986884072f7f9a06f32c2d0630f1ee060a6a3f05dfd8d605adbcb60587632c05521b860380f97502dd727602ca0360019b0ddb01520e14014966e1002734cd
  | 7, 1 => 0x4e04f6154d21f0954ce7ac624cafc42b4c30b8a94aa6d88649dd75b749b16d44499828dc496f69e74935f307492a9caa48a7e7ea48a6f855485aadf0483e998a4588bb0045553f8844904b144378f2bc4128b85840f555e2407b7d1c406ff8b6405479233ff426a33e06d4c33e02b9c43dab0aa53d9b02fb3c1464d73b6da7023b0067963a55afaf3a4102603820ffcc37f4c63135e31d6e352f18a333215d3930f8a76830e893b330be633530929df5305d900f304c1ebc2f3b37e52ef735512e36586b2df7d7e62d121e5d2d0125432cb3faf42c8ff57a2b6264c42aaf2f8a2a70aa202a4c4b222a2fc90328a985ec2690b14d265d765724b2ba8124a1ae6b
  | 7, 2 => 0x72c6bdec71e3825270c409cc709007b36fbcd8dd6fa0a9fd6f1af21f6e21c6c16e1219f96df680d76dc9ac696dc355466cbc5f026cbafb9c6c0a6d8e6b9b75ca6b7f01cc6b7def1f6af397156a969a106a61d7f46a5d6d8d69c6793a69374aad6810395f677801c766411bde65b31ead64e7d4c5644ccdc16422594f63e0daa3639ff5ea6333ab2062c734b96237f403621c3cdc61c4ca096145a5535dfc1d035dd1ec855d9fa2535c09abb45bc1c96e5ae02e375acaf7bb5a659f515783654a56e3a2ce56b5173b558b44ac5554c4da554f9bc45476faa3538940e0530da1585205269551b27c0b505711a45043b8ba4fd735c54f794c924f0792e54e8732a7
  | 7, 3 => 0x9a6347569a5ced4f99ef233b99a96ef698d1428798c4220c9805368397332a14966ea3a395fee26795cf48e89590b626937bc7e49187c6d59148ac6d913362cd9113a2ba8ff1716e8fef2ab18fabe16e8f9538d68e51afca8d86bf6a8d52bdc68d44168d8bb7d2648b7973b78b313f378a0e8f92890870db87d8f01a87d8ba978698f625867edc2c863018c685e60e3485c5752985ab3a8684298821840328a083b5fb2483b3d1098278ac3382649a2081b8cd4f815e656a8159c9f080761e00800a23d07fca414b7f0541c27eea365f7d0a8db37cfd474b7cd3e4b27c0430ef7b4e07a07a66ea557a5cce307878a23977b4b11975967c1d756b016e733d5875
  | 7, 4 => 0xbae5d9d9bace1b3bba9b00b4b9344ae2b8713329b7df36a2b7ae08a2b7a1f54db710088cb6f5ea46b6a795aeb678c9cab655174ab5c738d6b478aca7b404888cb398956eb34f9867b1a7239cb17be717b135f105b12b8a76b105acbcb0f0de3aafbc9eafaf8218c1ad89a750ad415490ac65e7a8ac013418aa7af8f7a920f00ca90ee949a8e4b8cba89d5860a86b4b78a80d0559a7a3524ca6b5c5a1a68b9523a5b70c88a4d64457a3b965ada3615ec1a291260da272a0b8a20951b7a1bba7cca1acc308a13bc272a0d8e4b1a05b11eda04996a2a0197d109ffb73859e7462ac9e3eed729dede79d9d65f69e9ca4ddc49c1303029a9f79e19a9a9c9d9a71029c
  | 7, 5 => 0xd91e700dd903b43bd83b70a6d7896f8dd72e01d5d70629ebd64c5e49d633f60ad5ba15f0d5669d3bd4faffb6d46a395dd43ee6d4d39c51fed18eeac3d130158dd0aaf3fad02833bacf6235a8cf1ff9efce143b7dcded8847cd679067cd3d5fe9cd12eb77cc591d3acbfb471acb8040fecb59605ccb10e67ec926dd4dc91bed65c87414b8c7cdd10dc73eccd3c6cb47d6c639d612c59ab00bc577fa23c522a6e1c4843f77c410931bc362495dc2b81642c2931cfdc2735837c25b0dedc1be9d62c0df66a4c000232dbfcef0f7bf9f4a40bf9c6e22bf96f89dbf812f79bf2e94b3be9436fdbe8be309be31eb63bd280bd1bcf75818bbe8538dbbc864ccbbc22859
  | 7, 6 => 0xfd702687fc792c06faf0487bfae56d29faa06856f89c7396f85763bff6434feef4e15a5df494a606f431bfd3f3412ecff319198cf2801299f19545e5f15d236df0e6f45bf0c94cbff0759afdf05630cdeed6a05cee936416ee5d5774ec1afcb9ebcdba36eb075866ea9928f7ea86bbddea2a57a9e9ca0d1ce954da0ae85b1d81e7f9e7d9e7889a4fe668c321e4cb9d88e3f062c0e3d9d697e320ab9be2ad2a9ae2ac8e8ee262e0b0e1693461e0f8523ae03fadafe02ea024e0287a1ddfc005fcdf7e4a35df358e02dedfcd84dede61eadebad3e1de2370f6dda7b50cdd777b33dd3d3700dcd3cf97dc66d464dbef145fdb78bcafdb73c42adb3a054fdad0c3dd
  | 7, 7 => 0xfe7316d0fe3e28e3fd9c6aa0
  | 8, 0 => 0x2d0125432b6edaf12b61d085299e18fb28c93b4a27b71d742337f35b227957f72174613620d53b2f209f67771f6c42e51f54e0291f1de2f31e57e5a11d6cc1251cf928861c4f9d401b097c1b1aea0a4d1a8a871e19d9378519cec221191da051179e92531795e897165c071915c9f8f41526407d143b447a13d5d67113753dcd13741cbf136fccfe12859ef0120c5b7311f56dd81134d98b113370610fb337cb0f3fa5900dd52f760dcb36fc0c0d30c80bfe0a830a944c7d0a7c280e0a39349c09b19a3509362f25090539cd089092cb087bdfb40833f081068a02260542e9eb04d926380449746d0335e21d02364b0c0207384501dbcf0801203cb5011ae94c
  | 8, 1 => 0x55ce8c7e55ca6f1f5522ea0953af9a6d53a138d5536d36bc5288adbf5259d3f651e8ca485146eedb4f47666b4d654bd94d1f0d0a4aa803464a0285d248729a87485d335648262bfc475dbbe84732c7a14719203d46710d20451890474464ac9d4328eb0143007ac4426ce24241bedf3841a5e61041579f7d4127055140b45a67404bf1993ff68f7c3f3c68383f2081f13e8e344a3e8c01063e5b36bf3d4653de3cecc7523c5a87423c32dd5e3b7a38d33ad1ad2e3ab9038338e13390378e462f36b8da2f367490733665029134f24128343d60ba340a2dc33375fbca32c3fab131e4c1ee31caa44b30929df52efa42272e4d59812de250752dc2dfc42d85324f
  | 8, 2 => 0x7bf5a68f7ba151157b9511f57b71e4607b34b1e67a915ed17a7d51517a73dcc579413ee2791f4af378bbf1df789c2ad678684b4e76f5200b76e81b3a769239d87656ba3b758352767579939174755ecb744b2fc67432ac4a73f5bfea716e180b712eded371246430709f29e06ffb47d66fdeeb236f7703606ee24f846ecbe70b6db13d6a6c7230226be59fe46ba28d866992b6f76905f1de68cac957687be4eb650d018564fe0ced649c97a16417eb23640b0b2163e0daa362e4a82462c0d36d619d587e611f4c955ffebdc45dfdfb1f5d6ec2905cd9d4965c83f2055c7df38a5b642e405b03cc9f5843cc1457071c3856cab36256bc14ea561ff84d55eec6f4
  | 8, 3 => 0xaec60e88aa8f5ebaaa179779a9dcb0daa9167427a87d0737a7b45779a7451c10a4219285a3bc95ada31aba40a2856c09a1f939249eb37de09ea809f79e7fde839e2ebeaa9d99e6009d74f3089d31aa1e9c2db8489b27299199e605dd99563c299953801d97e95e7b973ed5bb95cf9faa95a5e402948ea47793ed392e92e93b1e92e0a5cc92bfea1792b76c1d92271bc39176e31190bdf752909790b6904481bd8fd5b8278dbb17a38d7050208cf5db518ca08ee28bfe1f158a80765f8a31c07587d44ae6878bfb7785e9baae85ab3544842460198335bccb81cb3c7180f86743805cdfa17fd0a08c7f4e6f717ed6088b7eb1fcf27d7af2fe7cd1c3137c513942
  | 8, 4 => 0xddcd7784dd4e61d9dcae7700db22e5a3da67937eda3858d9d9ce1a0cd8a178c2d85ec19bd62fefc9d5a17579d56e1b5dd4950c5cd2ef3c3dd2e7ae7fd2cc32a8d220727dd170931fd12c9509d0a58c92cee4c0d7ce88a557cdfdc547cd12eb77cd087d4bcbf8a2e1cb56f0a8cb4cce92cad798a1cacc134fcaada87dca247a61c93813c2c88e04d1c7b2b977c74fc98cc749d4ecc665ab70c609afffc5d12534c56e85b2c4fea445c2f82f95c28895cfc25b793ec2054b3fc1162fb5c0b1d38bbf932072be137c31bca76cc7bc493651bbec2fc5b8d96746b873dd03b6c6f64cb54ee1f2b5416367b3a73663b398956eb2f317fab270e6dfb1b9b89cb1835a13
  | 8, 5 => 0xff4ee851fef3f0d1fddd456efdcbb131fdae81a5fbb07c3ffaf0487bfaea3f8cfad91c3efa8ae9a3fa15893bf98822def8213c27f7f6f622f7e6f7f4f59dd27af50052a3f4ea3e47f3b5d1abf3481209f1585dc2f11ca230f0cb414af0ca0198f023cf4bef1b75a1ee43f5cfed4cb68ced407379ecc251f9ec49cb77ea6b2033e9b0e5b2e9ac4e8ae7919837e7484ecae6c9add1e6b6c017e682d354e548998ee3e7eb29e2699555e1693461dfdc66f4df995cf2df4c7c1bdf2178c2dec9a6b6de2301cd
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faaa1797793f2081f1343d60ba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1902020032040c0064080c30c020060218400003204040064080800c8101420a8400841508000064080800c81032a10840000320404004a081150842000019020284150800004a081000c81010000000000320405082a1001508420000190202003204040064081800c8101420a840000320405082a10015084200
  | 6, 1 => 0x190202003204040064081800c810100190202003204040064081a10542000019020200320405082a100000c810100128204003204040064080a105420000128204003204040064080800c8101420a84010c3008018086100000c8103
  | 7, 0 => 0x600150400002a0800000e100001902060000000c0000000800c81010000000400000000000000080012100002182000000000400000008000000100000004000284000000001000000010000420000018400000000000000001000000040000000c0000000000000010000000600000008006408080000002
  | 7, 1 => 0x1902060000000c0000000800000030000c20000038400000000080000001000000060000000c000000180000002000000020000000c00640808010c1000002c20000018400000000121054200000000020000000c000308000000002001902020000000c000000100012100000000020000000800000000000e100
  | 7, 2 => 0x108200002504080060080000021000000000200150400000000100000002000000060004840000000010000000000000002000000080000000000c810100000006000084000000000800000000000000400000004000000080084100001902020004840000000010000e100420a840000000004006008000000001
  | 7, 3 => 0x60000000c00000010000e10000000004000000000000001800941020000000000250408000000080000001000000000000000400000018000000300000004000000080000000000c8103000242000000000400000018000000300000002002104000000000000000020000000400150400000308000000001
  | 7, 4 => 0x800000030000000400038400002a0800008410000108200000000040003080000161000012820400000008000000080000001000000020000000c0007080000000030000000200000008000000180012100000000060000000000000008010c100000000060000000000000018000a100
  | 7, 5 => 0x1082000000000c000000180000003000000020003840000000008000000100000004000000080000001000021000000000600210400006008000000001000000060000000c0001080000c8101000a82000000000c00000000000000100000006000000000000000800000020000420000058400000000000000000
  | 7, 6 => 0x20000000000000000010c1000000000000000004000508000000001000000000002840000000000000000100128204002104000005080000121000000000600000008002a080000000010021820000000004004a0810000000000014200002104000000000800000000019020200210400006408180054100
  | 7, 7 => 0x420a840000000008000b08000000001001802000000000c000000080000003000000020000000c0000001000c8103000000068415080000a4081000000030002c20000028400000000180084100000000040000000c000000180054100000000060000000c006008000000002000000020000000c000000080002100
  | 7, 8 => 0x10820000210400002a080000000030000000600000008002a080000000010002c2000000000800640808000610000108200002104000000001800000020018020000008400000000000000001420a840000150400008608000000001000142000002840000000010005410000000002000084000000001000c8101
  | 7, 9 => 0x400000000010c100001802000000000000010800000a1000000000200150400004a081000000030000000000000001082a100000161000000000000000004000000180002100000000060000000400050800000000100190202000000000042080000c81010000000400000000000000180000003
  | 7, 10 => 0x484000064081800161000019020200320404000000100000002000000020000000000000018000000000000004000000040000000800841000001c2000000000d082a100000000020010820000000008004208000000003001902060000000c00000010005410000000002000000080000001000c0100
  | 7, 11 => 0x2000184000064080800c810100000002000000080000001000061000000000200000004006008000000003000000020000000c0000001800000010000000200018400000000080000001000142000032040c000b08000016100000000000000000c0000000800000010000000200000000000000000000003
  | 7, 12 => 0x4000000040000001800061000000000200058401082a1000000000100000002002504080000000210542000019020600048400000000100000002000000060000000c00000010010c1000000000200000000000b08000000003000000040000000400000018000e1000000000200000004006408080000000
  | 7, 13 => 0x24200000000040000000000c81010002420000210400000000100054100001082000004840000000000008c1030000c2000000000c0000000000000030000000200008400000000100000003002182000000000c000000100000003000000060000000800000010000e1000000000600250408000000100000000
  | 7, 14 => 0x4000000080000003
  | 8, 0 => 0x2c20000000000000000180084100000000000000000400000000005410000000000000000000000000000000000002420000000000000000180002100000000040000000800000010000000000000002000000000005080000000020000000000000000000000080000000000000040000000c000000100012100
  | 8, 1 => 0xc0000000800000030000000600000000000000000000003000000020000000400050800000000200000006000000080000000800000010000000000058400002a08000000002000000020000000800000018000000300000002000000000000001800000010000000000000008000000180000001
  | 8, 2 => 0x80000001800000000000000200210400002a080000000000000000000000000002a0800000000300180200000000040001080000000000000420000000004000b08000000002000000000000000400000008000000100000006000000040000000000000000000420000000004000000000000000
  | 8, 3 => 0x400000000000000000000003000000060000000c000308000000002000000060000000c000508000000003000142000000000000000000000000200000002000000040000001000000000000c200000000000000000000000010000000000000004000000180000003000000000000000c000000000084100
  | 8, 4 => 0x20000000c00000018000000300000002000000080000001800000020002c2000000000c0000000000000000000000000000000000b08000000002000000040003840000000010000000100000000000000080000000800000000000c2000000000c0007080000000000000000600000004000000080000003
  | 8, 5 => 0x40000000c0000001000000030001c2000000000400000000000000300108200000000040000001000161000000000600048400002a0800000000000000002000000040003080000000010000000000000004000000000002100000000060000000c000000000000002000000040000000c000000180000002
  | 8, 6 => 0x50800000000100218200000000000000000000000010000000400000000000000100000003000000040000000c00000018000000100014200000000000000000000000010010820000000004002a0800000e10000000004000484000000001000000030000000000000000000000080002100
  | 8, 7 => 0x60000000c00000000000e10000000006000584000007080000000020000c2000000000c0000001800000010000c2000000000c000000000000001000000040005840000000010000000200000000000000040009080000000010000000200000008000000080000000000000000000000c000000000000000
  | 8, 8 => 0x20004840000000000000000200000006000484000000000000000010000000000000000000000180000000000000060000000400000008000000300000000000000000000001000000020000000600000000000000100000002000000060000000c0000001000000000000000000000008000000080000002
  | 8, 9 => 0x30800000a100000000040000000000000018000000300000000000000000000000000121000000000200000004000000180000000000000040000000c000000000000003000000040000000800000010000000000000000000000000000001800000000000000000000004000000080000003
  | 8, 10 => 0x600000000000000000000002000000000000000c0000000000021000010820000000004000708000000000000a820000000008000000080000003000000020001840000010800000000200000004000000000000000800000010001c20000000000000000100000001000000040000000c000000180000002
  | 8, 11 => 0x20021040000000000000a100000000000000000000000018000000000000000000000000000000000000020010820000000008002a08000000000
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 30 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 301 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 301 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 1264 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1272 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624)))))) (range_split (range_split (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784)))) (range_split (range_split (range_split z7_800 z7_816) (range_split z7_832 (range_split z7_848 z7_864))) (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944))))) (range_split (range_split (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024))) (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104)))) (range_split (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 (range_split z7_1168 z7_1184))) (range_split (range_split z7_1200 z7_1216) (range_split z7_1232 (range_split z7_1248 z7_1264)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 879 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 864 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 879 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416))))) (range_split (range_split (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 z8_528))) (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)))) (range_split (range_split (range_split z8_656 (range_split z8_672 z8_688)) (range_split (range_split z8_704 z8_720) (range_split z8_736 z8_752))) (range_split (range_split z8_768 (range_split z8_784 z8_800)) (range_split (range_split z8_816 z8_832) (range_split z8_848 z8_864))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 53 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 53 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (7087636619190211339261356159555565431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.not, [16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_95949__k11_aux

theorem PEqualNP.Outside.V_meta_95949__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087636619190211339261356159555565431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087636619190211339261356159555565431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95949__k11_aux.upper, PEqualNP.Outside.V_meta_95949__k11_aux.lower⟩

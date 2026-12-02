import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129358__k11_aux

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

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0x5f555f555f555f555f555f555f555f555f555f555f555f555f555f555f555f55
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0xbbbb1111bbbb1111bbbb1111bbbb1111bbbb1111bbbb1111bbbb1111bbbb1111
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0x33ff33ffff33ff3333ff33ffff33ff3333ff33ffff33ff3333ff33ffff33ff33
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0x3333ff333333ff333333ff333333ff333333ff333333ff333333ff333333ff33
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xbbbbff11bbbbff11bbbbff11bbbbff11bbbbff11bbbbff11bbbbff11bbbbff11
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xbbffbbffff11ff11bbffbbffff11ff11bbffbbffff11ff11bbffbbffff11ff11
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xffffffffbbbb1111ffffffffbbbb1111ffffffffbbbb1111ffffffffbbbb1111
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x33ff33ff3333ff3333ff33ff3333ff3333ff33ff3333ff3333ff33ff3333ff33
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xbbffbbffbbbbff11bbffbbffbbbbff11bbffbbffbbbbff11bbffbbffbbbbff11
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xbbbfbbbfbbbb1f11bbbfbbbfbbbb1f11bbbfbbbfbbbb1f11bbbfbbbfbbbb1f11
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_13
def pairsG : List (Nat × Nat) := [(1, 0), (1, 9), (5, 4), (13, 9), (13, 12)]
def r1sG : List Nat := [1, 1, 5, 13, 13]
def r2sG : List Nat := [0, 9, 4, 9, 12]
def mpG : Nat := 0x1f
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300c0c2222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x639f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6a8a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 4 := S_13.noCircuit

namespace S_19
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (1, 17), (3, 19), (18, 16), (18, 19)]
def r1sG : List Nat := [1, 2, 1, 3, 18, 18]
def r2sG : List Nat := [0, 0, 17, 19, 16, 19]
def mpG : Nat := 0x3f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000c000ca000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30e8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ca2c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_19 goal_19 := by
    have h0 : isConstB dom_19 goal_19 = false := by decide +kernel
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

end S_19

theorem low_19 : Lower dom_19 roots_19 goal_19 4 := S_19.noCircuit

namespace S_42
def pairsG : List (Nat × Nat) := [(2, 0), (2, 10), (2, 34), (42, 10), (42, 34), (42, 40)]
def r1sG : List Nat := [2, 2, 2, 42, 42, 42]
def r2sG : List Nat := [0, 10, 34, 10, 34, 40]
def mpG : Nat := 0x3f
def pool6G : List Nat := [46360581636096]
def xsM : List Nat := roots_42.map (· &&& dom_42)
def goalM : Nat := goal_42 &&& dom_42
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xff0e8adf82ff211a472023434002564a
  | 4, 0 => 0x47202343
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080000080c0400000000a0000000a0141400000002020000020200500000005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4e9b30d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 43 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38e38fc7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x854ab4795
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_42 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_42 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_42 == dom_42) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_42 goalM u ys) : RunD dom_42 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_42 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_42 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_42 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_42 roots_42 goal_42 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_42 goal_42 := by
    have h0 : isConstB dom_42 goal_42 = false := by decide +kernel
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

end S_42

theorem low_42 : Lower dom_42 roots_42 goal_42 5 := S_42.noCircuit

def isoMv_26 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_26 : Lower dom_26 roots_26 goal_26 4 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

namespace S_27
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (1, 9), (1, 17), (2, 10), (3, 11), (3, 19), (26, 10), (18, 16), (18, 19), (26, 24), (26, 27)]
def r1sG : List Nat := [1, 2, 1, 1, 2, 3, 3, 26, 18, 18, 26, 26]
def r2sG : List Nat := [0, 0, 9, 17, 10, 11, 19, 10, 16, 19, 24, 27]
def mpG : Nat := 0xfff
def pool6G : List Nat := [28699407679488]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 27
  | 5 => 16
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfe59022bf3a1326ff27bfa63ed491bb3cb9141e8c2e1d636c1bc9e2aaf0748cdad588f11ac32789da5d4f6f4a4ce4531a313bcf59ff375079c9e57389ad1e5af989f25a89196d6ae90719ea286753f206986e62739a061352934ea08205d852e1b70bb59085561ad06d8a0f2
  | 5, 0 => 0xfe59022be0c836d4dfc18511de06fcd5c60a764c9dfa85c59d824dfa9d277db16a5fbd6e551e2d1139a061352668f2b2256ff9442543baa61a9db4f6085561ad
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00f0c0f00f0f0f00f0f0000c0c0c0ca0a0a0a00f000f0000f0f
  | 0, 1 => 0xb0b0b0bf0f0c0cc0c000050505053030303e0e0e0ee0e0000f0a0000
  | 0, 2 => 0xf0c0f0cf0a0f0a0000f00000000fe000e001010101f0f0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x28c40428da243a462421de2438960471da242914242906c421d8b42904b438c4043a922441c624218624290624188204
  | 4, 0, 1 => 0x21c4b422841420d8141881442096143a840438d80420c53422a42421c5142c0624
  | 5, 0, 0 => 0x10e25a40871894871880a438da2521d431290e312d5c438c4a021c624010620a12c718940718808021d424254e31280871b10a438c4a0290624
  | 6, 0, 0 => 0x21c624
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc80f80f80f80ff206d37f07f
  | 0, 1 => 0x6dff2f80f9200dffff80c80
  | 0, 2 => 0xff2ced00007fc80000fed
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcb4ef4ffcf48af0a6c34b0b7
  | 0, 1 => 0xf6fff8a4059350fafca48e48
  | 0, 2 => 0xef4efc0b40038b4503f6c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 15
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd5474334c10922eeae852fa79dc132669d277db16a5fbd6e53f91fdd50d0382f49f520c83734731c2668f2b22543baa62424312424171a1021b3afde
  | 5, 0 => 0x7ce430df7ca810b76a603d985ca6efbe4dec47600650cdc405d02eb9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x747c
  | 5, 0 => 0x53
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 27 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 27 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (1, 9), (1, 33), (2, 10), (2, 34), (3, 11), (3, 35), (42, 10), (42, 34), (42, 40), (42, 43)]
def r1sG : List Nat := [1, 2, 1, 1, 2, 2, 3, 3, 42, 42, 42, 42]
def r2sG : List Nat := [0, 0, 9, 33, 10, 34, 11, 35, 10, 34, 40, 43]
def mpG : Nat := 0xfff
def pool6G : List Nat := [46360581636096]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 7
  | 4 => 69
  | 5 => 93
  | 6 => 13
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb1c68ed39cf7668085cea5815f2abf79485fe4253d3d365f199c12dd
  | 4, 0 => 0xd5651af8d4f3cfd4d0e84151d05f0e28cf042ab3c4e4786dc46e0ab6c3629738c01780ecbda03d2abd4ec8cdba27dbcbb9f93315b93c035ca4ef2c62a0c54b069924e00395a6e24b946f16e994157d3893ea78cc7f92c80179d0b83276146324746a8d5468591d1b6672e76b655bc6cc6341b493631256065d8649045d62db715c81f833562107ee557542f0545ec1fe4ae7e79a4878cc00454e287744c12ad043784f75418c17ba41568d6a4144b906408fbda43f5e83563ce07f38390377d436835fef3453bfb831d2445828e64cd92893a83e1d04a8a61ce95c711b0326c117cdbb8216cd52d714c9cf97123fc5310ef3dbc603da46bf033743dd000366a5
  | 4, 1 => 0xf5375070f4f79a1fed99c102dfaa0013d9ba5af2
  | 5, 0 => 0x7d7974b57be073a8791d674f76e830cc768154b075e8148e7414d48773d51e36708504506f6d6a396d3d7d596c09a432691eedf768362bda64f88bb661b24b14615373f35c91b4045c4df4815c44f800565595675615df165473731554429f0f51441c8c4d6b47e14c77250b4b5faed74a90ef5b456810c344fa7a6e44cc8156418ee0504144b9063ff7b12b3fdacc3f3f1e02973e48a0903e117b7b3c74379f389a21d136835fef31ff5ffe27492fbf26f661d02584842223e0948a1ce4c9a41ce1b87817c72979171438e7165060a0146a2af0126ce0d710da11761086ab270df563af0d32c9f90c6338000abc4dc209aa7301082f7a4104830506003a448a
  | 5, 1 => 0xf03cf447e9e5ed23dfe973dcdd655b30da36a3dbd488251cd27c8c12d1adcc96cf80739cccef61c3c9d1f4ddc6c587dbc01780ecbda03d2abaa424b4ba27dbcbb4f5a5f5a8513b4ba26f7b309d9b0b0c96115cb393a753ae9175e2368f701eb18d6621cc88bebc2481ff1f427f92c8017f0d0c70
  | 6, 0 => 0xbda03d2abaa424b4b4f5a5f588bebc2457fc14c654429f0f4f517d914d45e4874c77250b3869959f36835fef1ecaff54126ce0d7
  | 7, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000101e0000000e00c0c00000c0c00f00000f00c0300000c03f0f00000000a0a00000a0a30c0000030c
  | 0, 1 => 0xf0ff0000000e00e0e00000e0ef000000000ff0100000f01b0b00000b0be0e0000000000e0000000e
  | 0, 2 => 0xf0f000003003030000030310f0000010f00f0000000ff0000000f0010100000101f0c00000f0cc0000000c00
  | 0, 3 => 0xa0a00000e0ec0c0000000000000000303a0a00000f0fc0f00000c0f00c0000000cc0c0000000cf0300000f00
  | 0, 4 => 0xc0c00000f0cf0000000000f0e00000000f0e00000f0eb0b00000a0ab0a00000b0af0f00000f00c0000000000
  | 0, 5 => 0xa0200000a02a0f00000a0af0a00000f0ac0000000f00f0a00000a0af0f00000f0c5050000050530f0000030f
  | 0, 6 => 0xc0f00000000c0f00000c0c00f00000f0f80800000a0a0000000000ff0f000003033030000000000000000e0e
  | 0, 7 => 0xf0f00000f0ae0a00000e0ac0c00000f0ff0c00000f00a0000000a0af0000000f0f00000000f00f0000000a00
  | 0, 8 => 0xc0c00000c0030000000300f0f00000c0ca0f00000a0ff0f00000a0ac0c00000808f0c00000c0cf0f0000000f
  | 0, 9 => 0xf00000000f0000000c000000000050500000000c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xc0a04c10b1462408830e1809850210c103026080803
  | 4, 0, 0 => 0x4140944267809d404340954042c28142634e0f4046c09a4044cc81404640944046028142e4c09641a243014041409540428094426240924224008f404386814
  | 4, 0, 1 => 0x2624096426a4b0f4042c092404440a84269c08f4042c6814429809644a4c281404903014044d1964044c2a242604b0f4421500140258a0f42614f8f404443014
  | 4, 0, 2 => 0x42140b5426340b04044482942615a0f44c140b3404448014644c0b1426140b04044d7964044c2ae40415714404b498a40ab008f40404914442ac281454088014
  | 4, 0, 3 => 0x1214094442982a9474140b94044c51240aa4a0f442e02814484c4814044c68a442982814044c096426dc28140a04a0f4224c4814044c29f4044c69c4044db014
  | 4, 0, 4 => 0x121828141a2409442615d8f4429868141a04a0f4
  | 5, 0, 0 => 0x49098502a089858405414126140ac0044c2815800828128a088930a05400226280a022214094542089812cafc1130a0550930a047a8226f8281526f42811ea089851405413c26140a822604b0f5
  | 5, 0, 1 => 0x640898502a009812c3d01130b100a82264009658a089812ca4c290023d41058804a282484c681526140961ea001050251011126340a82224c2a95044c28162a0898502d550825a140ac304140945
  | 5, 0, 2 => 0x44d30552a0898502cd41130a04928226140c8500083050280010d025101130b1c0a8226140945044dc0502a08685025141134c140a8004154944049828128a089812d1941130a04eac5044c8015
  | 5, 0, 3 => 0x44cd8502a0898d0249410502507a822214801504b49812ca0010d0c0501130c140a8226340945044c28192a849853c05410d0c140a8226986815044c2a928b141133c054002260492130a7808f5
  | 5, 0, 4 => 0x89812c8089852005400502507a0226140965420898d02b0c985023d508226154a91261408f5044c68602a089ca0a0541130a05428226280965420898502a4c2811ee5400222400a2104982815
  | 5, 0, 5 => 0x2a044c281504ac98502a4c2811f2141130a065a8226348015044c6812ca00113525901134c04b28226148295044c2a002a08985525959022604b28042982814
  | 6, 0, 0 => 0x44c0964044c29002a089850259508226140a80044c6814044c28128a0898d0a05400226154a02269828150008985028001050251218226140a82224c2815
  | 7, 0, 0 => 0x44c2814
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 39
  | 7 => 32
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00f00ff2000f0df000cd0f2
  | 0, 1 => 0xfff00fffffff000cdf000ff
  | 0, 2 => 0xf0000d0ff0fff00000ff2f00
  | 0, 3 => 0xfff0000d0fffff0f2ff2f00
  | 0, 4 => 0xff2f00f00fff0cd0cdf00f00
  | 0, 5 => 0xd0cdfcdf00fcdff2f320ff
  | 0, 6 => 0xf00ff20ff0cd0fff0d0000ff
  | 0, 7 => 0xfcdfcdffff000cdfff000f00
  | 0, 8 => 0xf00000ff20fffcdfc0ff2fff
  | 0, 9 => 0xf000320f2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeab954bf03fc95bea88cc6a4
  | 0, 1 => 0x157d54bfcc03d57ccfaa82a8
  | 0, 2 => 0xeac40f6ab2abd54403ff4950
  | 0, 3 => 0x9dcaa00079dfbfb2a0aa0d5c
  | 0, 4 => 0xbf4c00ea8ffcccccccffc800
  | 0, 5 => 0x84caecddc954cccffc7336af
  | 0, 6 => 0xaa8bf83ff8c4003eaf408154
  | 0, 7 => 0xffc9dcbf7ff4844d57154c44
  | 0, 8 => 0xbf0404ff8aefeecae0ff0eab
  | 0, 9 => 0x2a8d50113150
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 76 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 76 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 76 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 76 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 43
  | 5 => 45
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd27c8c12cd7db054b6f61b47ad0a241aa25199069fa43b1d8a9c8ab78a7230ae8298d1a4814e218679d4da9e75e8148e6b31e44f6af22dfe69f54526617bec0e57fc14c6565595675615df1655a2cac54dc8c8e44d45e4874b5faed74a10cfd3458aeede419252be40cc51f44000270f3ee61c443869959f31234bad28f9e39525f268d125efa85525b6605e1c81ced010da11761071015c0bba1eb7048606e3036fddfd0243dcc701448fa3
  | 5, 0 => 0xe1ff75f7d137c5dec81ba92bc765b4adc26cf6d0c1e67302b93bdbcdb1a546b7a52bb4248eddb2dc859934fd85289c1b7da013c77d3056f774f57c92731739146dc6c69e6cd863ae6b3b80c86abf4bda66d99e88642dcc7957fc14c64f517d914d45e48747a39e5b461172ac43046dbc42e501a040cc51f43869959f3821babf36dbee423549c2932bd380a32a310c4c20bb0d631ecaff5416eeac26124a935d10dd2c4c0acfdc88093db0d9079b3c820626fc0d
  | 6, 0 => 0xc26cf6d0b1a546b7859934fd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100021000610000000801000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xb5a6ab5132220d248c311688
  | 4, 1 => 0x11445c4ac
  | 5, 0 => 0x692492492812494012492812
  | 5, 1 => 0x2512492292
  | 6, 0 => 0x92
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 69 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 69 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 93 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 93 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 13 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 0 = true)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 8 := S_43.noCircuit

theorem low_51 : Lower dom_51 roots_51 goal_51 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_19

namespace S_58
def pairsG : List (Nat × Nat) := [(2, 0), (2, 10), (2, 34), (26, 10), (42, 10), (18, 16), (18, 50), (26, 24), (42, 34), (42, 40), (58, 50), (58, 56)]
def r1sG : List Nat := [2, 2, 2, 26, 42, 18, 18, 26, 42, 42, 58, 58]
def r2sG : List Nat := [0, 10, 34, 10, 10, 16, 50, 24, 34, 40, 50, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := [64021755592704]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 3
  | 4 => 29
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x96fb36637d8d9ba226961a82
  | 4, 0 => 0xfa748939ed1f91d4eab4d96eeaaa6bdee4065db1e020653cd2613793d0d856a9cc65fcd3c2a187c8b7a4620aa81da1cca14678529aeba11799085cb7962810b49015ecfa8e4b8c97832cf3f0800a502666383af162ca987d5cfe1b1a57564e984b2a0fba382ef2f63365c9ec2d41a3800cf46b4a
  | 5, 0 => 0x87ff5445783fa47a73562fac6a067f6b4b42de0645728a333c1b896235a86cd82736583c1d5f388d1bd657a310d86e84
  | 6, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a014141414140014028002800280000040404040404040400000000808080941414140404040682800002828000400040004000400
  | 0, 1 => 0xa000a000800080001400140014001680828082808280905010501050105a0a0a0a0a0a000040404040404040682828280000000505000505050005
  | 0, 2 => 0xa0b41414141010101282028202820282004000400040004a0a02020a0a020301010101010000202020200000000000000005050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x6290c201988203
  | 4, 0, 0 => 0x4849444ccea4104e4449c924090104485a440922e4091d04485e44598e444a08e4104ea4485aa44848c45a4ea44a0e44
  | 4, 0, 1 => 0x4840a409c8345a480409e2a44cce4449ca444854e409d50449c9745a48e4b24204092204486a04
  | 5, 0, 0 => 0x24275201693911213900a909c8a5484e47281212010c909c8a009c914b24272281212390013920890d4e45
  | 6, 0, 0 => 0x484e44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf98f98f98fff0eff10ce8f98
  | 0, 1 => 0xf98067f98067ff8000f10cef
  | 0, 2 => 0x7ffffff067ce8ff8f100ef
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa9afdea8055e01afe5ce001a
  | 0, 1 => 0xa1a565abbfe5fe4aa1f44de5
  | 0, 2 => 0x1bf5efde544ee15445440bb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 29
  | 5 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x56b9bcbd
  | 4, 0 => 0xf8344802ea916566daeabc13d5284cb3d2fd553fd2873bd4c2883e40c118a6deb5a77df0a7da44afa6bc6b09a5dd60959b074fe9929b82a18d942c4a8c0b4b608b69d3b182d165467ffb742e7fb74a4c703156d36f2f88fd6a8830fb68ff501157e82288565f419e39a8a7db1bc899020d7c84dd
  | 5, 0 => 0xfb5682bae3ab8e9fd2fd553fc94cecabba082a5bb6f26b97a036152681e510195ed914ca4c390657433248fc20264dad1bac6aad0d863f3a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210080100061000a100000014010000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x60b05914e831aa5511c611
  | 5, 0 => 0x10400010
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 5 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 29 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 7 := S_58.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (1, 9), (1, 17), (1, 33), (2, 10), (2, 34), (3, 11), (3, 19), (3, 35), (26, 10), (42, 10), (18, 16), (18, 19), (18, 50), (26, 24), (26, 27), (42, 34), (42, 40), (42, 43), (58, 50), (58, 56), (58, 59)]
def r1sG : List Nat := [1, 2, 1, 1, 1, 2, 2, 3, 3, 3, 26, 42, 18, 18, 18, 26, 26, 42, 42, 42, 58, 58, 58]
def r2sG : List Nat := [0, 0, 9, 17, 33, 10, 34, 11, 19, 35, 10, 10, 16, 19, 50, 24, 27, 34, 40, 43, 50, 56, 59]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [64021755592704]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 64
  | 5 => 448
  | 6 => 604
  | 7 => 165
  | 8 => 15
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfdf3394dfdb0b16dfc491871f7718a59f6bd46b2f54f9f48f2c9f207ef5ee473e964bf13e054ec6ce04b4378dce271addbd3ed2fce34ac3cccc453e6c7cbd99ec047a81abf6b624cbe267dbfb6b4e76ab34f1dabaedbca0fa9ba3abda8ab8ca0a6ca19c3a68bd919a536c456a206d06e98bfebbc90d6a24681eafe377c6d4d9d77ef61fb75101ae56e6b5eb35b0db1ee57ddbe065774b7954f40e8823a80af3d39d609a439be760337908e4336ab1543331f91f932b6fab42ee744072e4d72662ad8aa1c27a8b63425afc254215b994f1e61d1821d7e39c01914b1721838783d132bfa41126ff5400929108e0885f92507f9773c06f6da3a05a5ca6201d01df7
  | 5, 0 => 0x25addcb424c130ed23754a73235c350522c69ebf228131b521b943992110d72b20a6add420093a101febb97c1fdb00a81fac2c081f6e41f21d37ed9d1cb9f2731c0f4d131b50eb0b1b4c3c151ae77de61a6809ef1a64b3f61a10a53a1983787a197c4b11191f2c1918f711e217ecb1f5175cfefa1709cd8b15daffea156508531559bc5b1549535f13f4828a13cc72c712bdc4aa126ff5401215f9db11e2d9031190ee9f1102502f10dc51cd107453cd1015a4ac0fb74ddf0e5f4cfc0d5ae4aa0c5eb2db0c1908780b9f2f9d0aa87ce509a40f3e0978e6c10970e87a094f2c0b05f2302004f35ce30487f790047f23a002d223c601ef37ae00b6114e003e120e
  | 5, 1 => 0x4b6a65f74a7ec0e64a6724764a4c19124a2b34d0494a1148479efe65478d7caa476ff9e147102c9946ae2f5d4563e464445c90eb4449305c4415cfbc4409980643acc6574386789e42d055c04273c36a4233f07c419551403f43cf823e1f11b13d2fb4e63c2e40f83bfb3fbd3b2a55523b22b4863ae5a1c03a9a5da43a8088e83a4ab5a83a3f93ec39fb982d396a7dc3390ffa9a374d405136d68bf0363d49db3566005d34623dc633d9259f33548bc1324e0cb331d69cca31c1074a31a0a8853147728730fc780f30e83ba230b3e04a2f19453e2ea4486d2dc836e52da13dc02cafcf8f2a57bbdd2962fb1a289dfdae28125cab27a8b634261512c125bacee1
  | 5, 2 => 0x72223265720baf4671ed84b46e98bbdf6e6b5eb36c60bcac6be256016bd460f66bae22d66ab1241c6a67ee04699620366951e2df693a36036736696e66ea4b8f666e64cf6584c9916449a2e264252fac62dd5751624e495f61fd68ed619ef3d46131c67260cf7ebc60784b9560458f5d5fbc2d035f963c765f63f5c45f0f83cc5e4376bd5d7695625c2820ff5bef2d7a5b29ccf85ae42a395a8cc3af5971d63c58f138aa588a593958201ae557d4b19057067ba755d6ab3955bae16c5545c890529f7bf2526896d150f0d54450ae8490504f58d95011d48a50008bb64f8b5d604f7854e04f7640ef4f1c6f4b4df725504dcd30bf4d1b55ca4cc7b0ad4c377491
  | 5, 3 => 0x9a15a08b9989686398f589a5985faa709835fb40981e159c97aa4e93972c0cb8970d559094c2dc7291baee3e916b277f913522c4910ff9a89109dcbd9087b6fa9071d1a89044f0d0902cf4799027f66a8eeecf4d8edb371a8e43e0be8d84539c8c51e45b8bdf207e88db8cca8877aeca8874098c87cd009186dd49908612bd4785dcb88c85670efa856568ae84dcdf9784c4b59684a76a8083ad46458275f582824ab04782015bcf81d4949c80dd789f80034c087f9fb53b7f9722997ec34fa37c3a835a7b99c3ba7b0373207999463c7903f3d578cd5ad57783d11d76b20b51756005d075532ee574f7c17274f50788749a98467407310a73a7005c738e00de
  | 5, 4 => 0xb848f9a7b6db8741b6d075cab5bb705bb55a57b1b3018195b2cc26bab2bb693fb27a9e46b191df69b173bd83b140fe81b1128071afc51841afa0f5f4aefd3370aec15418ad505686ad321537ad259767ac694066ac4a8d18ac19a21eabcecb8cabce87beab5a9249aaeb01d0aa15669ba9791f6ca8eb58f1a8d56cd1a699706da63fe721a61f220ea5a5364ca53d9580a53af266a4e1d29ba4b5d617a492e747a3b3c779a3a33046a38e6578a34fc627a26bf7dfa247e90ba206d06ea1a2c64da0a6924da07e6911a0732cfba03db26e9f9f67889f5eb0839eebbadd9e93ab5b9d8e97bb9d336c1c9cfca4ab9cc932be9cadd7889c0697419b6ef1659b410635
  | 5, 5 => 0xdc4fd97ddc425ce9dbc6170edad0be1bda479c48da1084dfd98c0d9dd93c6a5bd9027682d8e51dbfd8183c64d7e09d21d793ce50d673ac09d61d6215d54ac7f0d4db5456d3f96202d3668c9fd2b65a87d212b480d0c54abbd068703dd04bdfdacf73598fce7902fbcd99d3b2cd0e874acc8f1d24cc6eb9b6cc5d9d9bcace5ebaca25f008c9eccdcec9d35b73c9a9d145c9140832c894b242c8946e74c839dbe7c8240527c6c72825c6995b7bc6373053c5358d31c43f6fd1c43e96f0c42c9caec21e98e1c10ea308c00edce6bf191313beb1e060be3fc581bcdb4389bbb1a193bb77f9f2bad759a4ba7dca61b9eb228fb9c096c4b888871bb86f2ab4b86c5d48
  | 5, 6 => 0xff4fb6d4ff15c3f4fe7087f1fe6f409bfe0663f2fdf3394dfcc86a73fc5f95dafb3b92d9fa00e38bf9d573b8f96c4c5bf8e25cfcf7d2e910f7068c11f6909d62f5f7ddf4f5de04d6f5d369c5f4e217f1f4166b17f339c4f7f2e348cbf223eaddf1d75b2cf18c7c26f171c5dff14395f4f142a6f3f130e856ef935a08ef5321c2ed54b853ed2bb4e3ec2e116bea23fe12e9f284a8e9dd0300e9a7fbe0e95503dae93a85a8e870bfe9e825f79de7aa2f7ce60c3d10e571a8aee3782b58e32c43dae303f215e289d01ee1cc03b7e175cc4de0bca781dfdea70ddf99af24de8cc777de4f91a8de368786de089768dde21b70dd207c61dce6f168dcd8e212dcbc0944
  | 6, 0 => 0x19e165e719b7ae80197221b91955881218fa7ae318cc6aba18bd09a018a804a71867f15e179c57101777e3da1717e8fc1524e27914ffb08e139792b91323597612ae272a126d3776124ef9f61104c116101fc5600f59a2f60e604d1f0e5645660e1569fa0da98b810da319820d9023530cead05c0caa99c80c1908780bfe31b40b8ddc340b72cf130b48da760b2a197c0afabd350ab2f88809f4e9440970e87a0942c66608c420d6078e201305e0ba4605d4d86f05bb7c0805bb4aff056cd5c005465e8405320c07052a8f5404d4520b04b207f80476c3e904618c3e0427d895041cdd4f040138be02b3310d029e0a340246c6da01c4c99d01bbb1ff011f8d9a
  | 6, 1 => 0x30c6c19f30a8841f305d796f2fd9cc532fcac8e42f85c3f92f62a5192f0479462e4e5a132e3ee6f02dcd060e2cf0728d2cafcf8f2c9b4f842c816bd32bf28ee92b4df0272a57bbdd29329a28292b605d28e86c7328c4186a28a5e313284487d9281d0f6f27cecd3527b50cc027ac1f1a2728463227123fa026b4dbd1269efcc72699a8ff2625cddf252cee752518b749242e62982367cd8022ec0b8a22d04e12229abf25228162be223801bb2228964f21994e85206cfb8b1ffbea901fc69b7f1f30f4751ed416cc1de9bcd31dbaa2321d5c6bec1cf39efd1ced0c4d1ca4970d1c75b1181c7034d71bfaf8f51bebf9fd1ac83bd41abd542f1a9237191a436573
  | 6, 2 => 0x477a5cdf470d903646769998463a6cac4628575e456bc9c944e2f62544cf829844bddbad4487d6f2446f51ea4456526c4386789e437fa8a74373110e4303ad6642ea83f342d1c844422deb4841f2d52b41ec053441de9dff414b8af54143b12a40c7bf104098d275408220783eee7d053ec76f313ea6ff1d3df0ee903d8a7e9e3ce8ec653cb40ec83c2bb8c83b3e29463b303f923b117e983b0e94713acf3b413ac9bf003a65af693a2252a23a0c6b7339cf3b5139b129b039827f4d393b97ce380242eb37af123b379983da3775852f372d094236c5487836084d7a351221f13511f47034996d1433a043be32fed03932b129bf327ff2a1323f7cf831c59744
  | 6, 3 => 0x5f0c324c5efc45c85ef25c9e5ee4a8225ed4fa5a5e569d5e5e4ca52a5dc0a5215d9b55405d8332e55c3e0d1f5b8d55e75b6b58315b08402e5ab9b0615a956b5659ec249b59eb0bbe58e06fef58bf399258becece5869e715583b2806583486c957a54a5c5767da5e572b961f570fab4e56e119a656b1292a562dba3c55855d3e556fbc0e55685b1354c829a1536bac1a533e471052f21bb652d370a652b701de5265fa6e51d808a7506806c9503987164fdd840f4fcc71b54e2d804f4dd4764b4dc28b9d4d8a4a1b4ca9105a4c6215484be8cbfe4b3a9ba74afd02c14a4c1912493e937a493ced2e48e1dfff48ccc047484f567a47f1362947b56ecb477b066e
  | 6, 4 => 0x7c109ce17bf4df697ba43e617b060b4a7ad760e77a868bd7799dbe5f799c2edb79207be777de6bd97761c1fb77068a4d76a3ab3a760343f475c1648775bc231b75070b0274f50788747c1907746c7ef37456b7067432f9fb73c1e53c73616415731fcf4172b92d6071f0fc11716ee3db71665a557075b74f702702116ef8288c6e2441e56d1a475d6ccee8cf6c131de46b5372b769fda5cb699ab4cc696ef7106927fbfe6872a021679677576760c32867159b3c66721109661f6d8b65f9e073652cbb31650e223864e4939764d756da6473962962af5bb5626757bd6233790d61fd745261d22e4b60c0c54b60ab8da060784b9560509b4a60458f5d5f4f60e5
  | 6, 5 => 0x9c8d39d69b882df89b68b2e79a6842819a13b06899fdc88a994fa1e1986a251797d52d6f97cb90749761ad0996e2319f968ddf0796566cd59624fe0295a917429569e2d694f5875494c8807b9462ba9d943ff4bd94393311936e16ed9338f2929334dd089239a25b91e6ed5791baee3e9179596a9092f2bc906c78e58f84a6628efc54e58deca5b38d7c57eb8baca67b8b461bef8aea289b8ab31c1f8a88e852899d1d1c8996c18187ca33258798c7588780c01e874c40ca865c4bee857c9b8a854fc02f84af8ebd84717cf98446cfac83e0ab978330e103823c0f1180b969de809ed45e80694782803542517fe38c407fc4e92b7e0ef7797d3e324b7d115fe8
  | 6, 6 => 0xb4e41cf7b4bbabaab47e882bb3d94d28b32b5f0cb26efdf8b2346d40b2116068b1f3fbfdb1c7a116b18ebf35b18e6731b1591820b09fa536b07d46a1b05f4622b03ba15faffed948aefed914aeefa3d7aee0181aad845ad2ad325f9bad182b0bacb04718ac8e689cac484469abf801fdabd5e214ab8a8bc5ab441eb1ab38c6cdaa7d7eafaa423ea1a8e08df2a8680696a81d6617a7d19eeba6985790a68c7925a52a0f5aa516c1a9a4f8d5b2a4ee701ea4c1b390a4b5d617a3aad30ea3a94a58a3966be7a32232a4a2db060ea256b3c2a204a0dca1c8e1caa1143168a0a76c819f16077e9edf8da89e3d16699dd6d8d89d8db28c9d4e7ae09cfab00e9cc4a634
  | 6, 7 => 0xcf6f4ab9cf69d0a3cf620141cf4dad23ceb312bccea51b19cdd2c2c5cdce5dcecd7517a8cd432d57cc71e047cb37a47dcb09d141cade44d0cade3cd4ca59c00bc9d74775c9cdf581c9762dcec6d05b76c6a20a28c63dd1f1c60c631ec5f72b73c4f235f2c49785a1c3d537a6c3bda8b1c372798ec3525fdbc319ef88c2d94399c21cad70c20be782c1eff610c1d7892dc10f05c6c0886331c0226bf3bf6e356ebed32580bdd8680bbdaedf40bd230321bcf662f9bcb07981bcaab519bc7785f2bc1deffcbb940b97bb1e305dba704d6eba02d736b9e556a2b98a8ceab948a61fb8edeceab8d6cd01b6f7cfe2b6aaf19db5b89507b56400a6b53bbbc8b52921e2
  | 6, 8 => 0xef498f59ee90dd74ee762d9cee6432c6eded11d2edbf7e4fed44496dec596e5fec27e7f7eb305b7deb175e51ea7fbd70e96fde15e937c6fde8255088e7ec2142e7d21f19e74a6bf0e711370ae687c6e2e62d59e1e564031de52950f8e465ed47e459a6e4e38f7d71e1cc03b7e17d2f3ae0f80baee0eec47ce09dd72ce01cd791e01b62bfe00283bddfe1b766de233638de1773dddd036b40dc31f234dc2d8da2db6510d9dad1101bda74c5f6da6c60ccda52a8d5d9709bcfd95b614ad959d3a8d93d6ca8d90d830fd88c844dd7b9b061d7a23048d76f9659d6ba81aed6440d53d635f13fd5371258d4fe26c5d3f53553d3111bc6d08df769d05607b8d0514e22
  | 6, 9 => 0xffea3b20ffe6dcc9ff8a28bfff5135bffdea5c2efd9ecd40fd80e401fb43ea57f8daae39f8be5ed3f88adb41f87e283ff6b243e3f6a1b0a2f6447e84f589827bf54d75baf5155268f508eef8f4ddc75ff43eda60f43d9c01f39382adf16eff62f10018cdf006c2f6efb47e92ef5321c2
  | 7, 0 => 0x625468be5f4ab62b5edd3ff35dd032dd5a1c091958f63c655841244c56fd873c56fbfe8654a8fd25523241d6518fca974c2eb4744bc13e3c4bbcd94548483b824442ab3143fade9543e5a6ea3f6af7753bc27ef03a9ef4f83a63065a385ec8e5380242eb34996d1433179d59326d03a231591f8f2f4793972dd52a4b2d67b4132b20db122ab4762927a96b3427797ab826ce869c260be18e21116d4c2094c3431f65d2121c474f581c2b91e01bc5544f1ae92b851a053ebc19572e5e163fe2eb15ba0beb15862d3b15502880141379791227ae880fd568ce0e5af45c0cc750e90bd6e5ff0a625f7c087763c90874fc73062624d405b8ae9c029e0a3402394038
  | 7, 1 => 0xc2d1719cc2ac5724c1c86a5bc03d848abffd4df6bfcd1976bf67a6ecbe913716bc957a94bb78fa15ba1a343fb5495204b45d1aefb2a3e9edae96ff96add9cbf9ac2d6267aae9aaffa876d14da66fc64aa60b8ae6a6025012a5a38837a477e773a30732c0a1738f4da15648f7a0379c479e27559d9d1f6fec9cc292439bc0aa1698b6b74b97b8a17596e8f65a9552906e929fdabb903d756d8f8041d08e23c4498dd355718d65df398c9020d68b9194f98850daf38749fe0e8747e98183f3b09a82fcbece812576f380c7cbd67990861f788f6c3177597b31766ca3b66ee6bfc56dc3019c6d558b646d380ad06a34a1546a16636e6a0f8e0769adfebf68b6b4d4
  | 7, 2 => 0xfe95579cfe8d4fd5fe6c860cfdedc52ffdd207b7fc9147a8fc34942dfba20aa8fafda435f87470a8f0dd32ccef92fa52ee82f3c0ee6432c6ead40492eac8395dea1dd9a0ea01995be864a89ee7ec2142e444800be0842ea5e021f484ddc13115dceac13fdc3b20a1dbc30ec3d9ec5d2dd6230240d4ec02b3d2b6a518d23793b9d0fd7416ce10085dcba80f32c6d05b76c465150f
  | 8, 0 => 0xff8168a2ff13f26aebb17d13cf7e460eb5f0be629d544d899374a8b29113e5437a230fa46ecbae435bafac8c3d5622632bc8477015a71cec0d6ebd47
  | 9, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xb0a0b0a0b0a0b0af0f0f0f00000000f0f00050f0f0005f000f000f000f00f0f00000f0f0000f010f010f010f01b0b0b0b0b0b0b0b00000000f0f0f0f
  | 0, 1 => 0xf0f01010f0f0101e000e000e000e00f000f000f00000fc0c0c0c0c0c0c0ca0a0a0a0a0a0a0af0f0f0f01010101f0f03000f0f0300f030f030f030f03
  | 0, 2 => 0xe0e0e0e0e0e0000f0f0f0f0f000f00f0a0f0a0f0a0000303030303030303f0f0f0f03030303f0f0f0f0f0f0101f0f0f0f0f0f000000000000e0e0e0e
  | 0, 3 => 0xf0f0f0f03000300f0a0f0a0f0a0f0a00f000f000f000f303030303030c0cc0c0c0c0c0c030310e010e010e010ec030c030c030c03505050505050505
  | 0, 4 => 0xf0f0f0f0a0a0a0a000000000000f0f10f010f010f010fe0e0e0e0e0a0000e0a0e0a0e0a0000f0f0b000f0f0b00f0f0f0f0b000b0000e000e000e000e
  | 0, 5 => 0xe0e0e0e00000000f0f0f0f00010001b0b0b0b0b0b0a0a0000000000f000ff0f0f0f00030003c000c000c000c00c000c000c030c03000000005050505
  | 0, 6 => 0xc0f0c0f00000000f0f01050f0f0105e0e0e0e0e0e0e0ef0f0f0f0f0a0f0a00000000f0e0f0e30c030c030c030c005000500050f0fe010e010e010e01
  | 0, 7 => 0xe0ef0e0f0e0f0e0f0ef0c0f0c0f080f08a0a0a0a0a0a0e0e003000300030003f0b0f0b0f0b0f0bb000b000b000b00101010101010101
  | 0, 8 => 0xc0c100010001000100c0c0c0c0c000c0000c000c000c000c00f000f000a000af0c0f0c0f0c0f0cf0f0f0f0f0f030000f000f010f010f
  | 0, 9 => 0xf0f0f000f0f0300f0f01000f0f0100f0f0f0f0f0c0f0cc0f0c0f0c0f0c0ff0f0f0f0c000c00f0f0f0f0f0f0f0cc0c0c0c0c0c0000c0c0c0c0c0c0f0f
  | 0, 10 => 0xa0a0a0a0a0a0f0af000f000f000f0ff0f0f0f0f0e0f0e00500050005000500000000000000ff0f0f0f0f0f0c0cf000f000f000000f0f0f0f0b0b0b0b
  | 0, 11 => 0xa0a0a0a0a0a0f0f303030303030f0ff0f0f0f00000c0cf0f0f0f0f0f0303303030303030000f0f0f0f0f0f0f00b0b0b0b0b0a0b0aa0a0a0a0b0b0b0b
  | 0, 12 => 0x80a080a080a080ae0f0e0f0e0f0e0ff0f0f0f0000000fc0f0c0f0c0e0c0e000000f0000050f300030003000300f030f030f030f00405040504050405
  | 0, 13 => 0x10101013030303020202020000c0f00000c0fc0c0c0c0c080c08f0f0f0f0e0e0e0e30f030f030f030ff0f0f0f0f0f0a0af0f0f0f01000100
  | 0, 14 => 0xf0f0f0f0e000e00000000000000303f0f0f0f0f0f0005f0e0f0e0000000000000000c0f0c0f101010101010f0ff0f0f0f0f0f0e0ef0f0f0f0f030f03
  | 0, 15 => 0xf000f000e000ef0f00000f0f0101c0c0c0c08080808e0e0e0e0e000e00302030203020302e0e0e0e0e0a0e0af000f000e000e00f0f0f0f0c080c08
  | 1, 0 => 0xf000f000f000e00f0f03030f0f0300f000f000f010f01e0a0e0a0e0a0e0af0e0f0e0f0e0000f0f00040f0f0004000000000000f0a0000000000c000c
  | 1, 1 => 0xa0b0a0b0a0b0a0bf000f0003000300f000f000a000a00000000000050005c080c080c080c08000000000000f00000000003030303f0f00000f0f0005
  | 1, 2 => 0xf0f0f0f0e0a0e0aa0a0a0a0a0a020230303030300030000000000003000300f000f000f0000f0f00010f0f0001c0c0c0c0c0c0f0cf0a0f0a0f0a0a0a
  | 1, 3 => 0xf0f0f000f0f0a00f0f0f0f00000303c000c000c000f00e0f0e0f00000000f0f0f0f00000f00808080808080a0a000000004040404001000100010001
  | 1, 4 => 0xf0a0f0a0c080c08f0a0f0a0e0a0e0aa0f0a0f0a0f0a0ff0f0f0f00050005f000f000c000c00f0f0f0f0c0c0c0cf0f0f0f000f000f004000400040004
  | 1, 5 => 0x30703070307030700000000000050500f000f000c000cf0f0f0f0f0f0f0af0c0f0c0f0c0f00a0e0a0e0a0e0a0ec0c0c0c0c0c0c00c0c0c0c000c000c
  | 1, 6 => 0xf000f000f030f03f0c0f0c0e0c0e0c105010501050105f0f0f0f000c000cf0c0f0c0f0c0000c0c0c0c0c0c0808f0f0f0f0f0f0c0080c080c080c080c
  | 1, 7 => 0xc0d0c0d0c0d0c0de0e0e0e0e0e0a0af0c0f0c0f0c0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa04170b40a030401416150b14411130e0b40a0f04014120a0e0b4110a0e0b40f04010040304011040a030e0b40a0f0e0b4060d0c0b40a0302014060908074060504014030201004
  | 4, 0, 1 => 0x21031e0141106190b40603190b406170b2040603012041f030807411161e014060f011d406040b1c406041b0b4060f0e01406030b1a41304170b4120a04014060319184110a04014
  | 4, 0, 2 => 0x112b2a0b40603290b4110401284270401264030b2510404240c0b40a03011d41106020140a030e01416230c0b40602170b4060302014060f020141113040740a030407406221e014
  | 4, 0, 3 => 0x30e0b1041134040140603020741127011d40f042f014030e0b334060318324160c0b3140603300b403022f0142e030e0b41113042d4150c0b2c403190b0041206040140a030b254
  | 5, 0, 0 => 0x6040b38265060302350b5033e0e0b0050a03020b385113d040c0b506040c3c26506032a0b3b50a03040c01511130c0b1d5030c0b2000506033a390b503020b38005060f02350b50335370b1d50636040c0b503352f0b205
  | 5, 0, 1 => 0x60342190b5411f040b14506030c0b3250a03350b1d5110602350b5000a030e0b40603350b40513040b14265031e040100506040c0b3f50a03350e0b50603020401511062a0b3b50604230c0b506031e013951113042a0b5
  | 5, 0, 2 => 0x32f0b141d506033e040751f0304071450f040b38005114b040c185060304350751206040c0b54a0604490b50604480b475032f0e0b14506422a0b2650603020b46511040c4518511160c0b44503040b38105110c0b1d435
  | 5, 0, 3 => 0x6170e0c0b511160c0b545111304010b506510c0b535522704490b5111651350b503350b200050a0f040b3851150040b1451606031e01503043501005064f040b145064e04350b54d06032a18506034c0b20516040c18265
  | 5, 0, 4 => 0x6040c57265110a040b38516560c0b2655506030e0b5060904010b506032a0b2050604350b3f503022f0c0b51f03040b1450a03040b3851f032a0b14506170c0b1d511160418145000a03040140a030435015060b141d265
  | 5, 0, 5 => 0x5c06040b5b5060f0e0b385060304015455a0651350b5060302013851106010b1d5120604350b552060449185120a040b3851116352a0b506031e011d5111f040b1450006030b32403370b141d50603045914506030435585
  | 5, 0, 6 => 0x6034c1844506030e0b3852e03040c0b50635170e0b5060335011d503080b620050603350e0151106610b145060f0b381d50603040c60509040b1400527040c5f2655206040b5e5115d040c0b5030e0b140051104350b2c5
  | 5, 0, 7 => 0x162703040151f03080c0b50302352f0b50603040714511060e0b3850603660b2051165040c0b50603640b1d51615040c0b516510c0b2650609080b1450635170b1d51113040c1854106040b14506040c0b6350f042f0c0b5
  | 5, 0, 8 => 0x11130b141d51116510b1451106040714527040b142651106040c2d506030c190b50609040c18506030b6a3b5060f04013856911060401503020c0b0056803040b3850603190b3b511060b381d5040c0b28265060367141d5
  | 5, 0, 9 => 0x6090b141d511160c181d51170040c0b50604170b38506030e0b6f5060304016e506030b3820506040c0b6d5160c2a0b26506040c0b31511040b1428503040c0b3351127040c01511040c6c0b56b0603040150a03020c0b5
  | 5, 0, 10 => 0x6030b252050f040c0b00511162a0b14506041814265060308390b50609080b62506040c0b7251306030407506033e0b2550f04352f0b503040c0b1050603350b255710604170b52e0304350b511060401385040c0b2c265
  | 5, 0, 11 => 0x117704350b50a0302350b50604490b7657506040c0b5000603190b403040e0b1050302350b005064204170b50a0f040c0b50374040b14511040b142c5110604355f55a06510b145032a0b3b00503040b147351106350b255
  | 5, 0, 12 => 0x5d040c0b265110a040c0b5521604490b506030c674451604350b2650603022a0b53415040c0b5114b04350b5001127040140603790b1451613032a0b50a03040c0b50304350b3351178040c0b5110435450b5115004010b5
  | 5, 0, 13 => 0x40c7d0b2650603080e0b51116080c0b5060f0e0c0b5032f0b381d51127422a0b50603020c0151104357c0b50f04350b005060304017b5032f0e0b3850a03040e0b5120a040c0b511047a0c0b51f0304010b50604350b725
  | 5, 0, 14 => 0x3010b1d0052103040b14506030b1425506040c0b815060304012850615040b14511040c0b805110c0b1d28534040c0b26506030e0b3b50603046014506030c0b7f50a0f04350b5060f0c0b1d5067e040c0b5270c0b1d265
  | 5, 0, 15 => 0x60f040c015060c181d2650683040c0b5110a04350b5040c450b2651106422a1851134040b1451f03080b14503042f013850622040b1450a0304350b511270b141d511047d0b1452b06032a0b5111304181450682040c0b5
  | 5, 1, 0 => 0x111304350b51f03040c185060302350150686040b1450605040b145111e0c0b2c50603850c0b503352f0b2550a03040b465060304010751106042d145120a04350b5060904181451116840c0b5060f020b3854b040c0b265
  | 5, 1, 1 => 0x30b381d00506040b146d503370c181d50603350b7f5112b040c0b5110618141d50603020b385060f350b1d511270401145067e04350b51104450b145030e0b38005110687350b50603081862500060302014060f350e0b5
  | 5, 1, 2 => 0x1f030b141d506030e0b8951f09040b14503040b141050a030b381d5060904350b50688040c0b511060c0b2051604170c0b51106020b3850604355f265030407140050a030e0b38516040b142651170040b145114b040b145
  | 5, 1, 3 => 0x64e040b385060f04350151116350e0b5068304350b5680304350b5060304073851f03080b62505040c0b00511063e0e0b516038d0b14511040c0b8c50603048401506030e0b2050304370b14511160c8b0b506560c0b8a5
  | 5, 1, 4 => 0x60304358f506033e0401503350b2500516038e0b1450a03040138506030c601d50374350b1d5060385350b506031e39145033e740e0b5111604010b50374350e0b51116350b1d50304013800500060f0401411061e04015
  | 5, 1, 5 => 0x603046714506032a183b51116900c0b55a27510c0b5161e150c0b51106350b205160435170b5270603011d51106040c3c511060435015110c7d0b1d51116510c18513040c0b26506150c0b1d5063e04170b51113040b5b5
  | 5, 1, 6 => 0x111304490b51150040c0b50374040b3850603080b9551116080b14506032a0b945060308076251116040b3851206040b3853406030401511160c0b93511340c0b1d50692040c0b50604910b265060307141d506090407145
  | 5, 1, 7 => 0x1127790c0b506030e0b9851197040c0b5060301381d51116150c0b5110604961450603192a0b50603420b3250016150c0b406092a0b14511160c2a18506030e01385060342186a51303040b955060e0c0b265520604170b5
  | 5, 1, 8 => 0x3022f0b385030c0b1d1050603080b62511060e0b1455a06900c0b5039c350b1d5030e0c0b1059b040c0b265160c0b1d26511040c182c50603790b385161e0c0b2655a06510c18506040c9a265060304190b511040c0b995
  | 5, 1, 9 => 0x69f040b1451f0304181451113040b625033e2f0e0b503042a0b1050a06030e0b511160b141d5069204350b511161e0b1451106080b625119e040c0b5062204010b5060f020c0b5060c9d0b265032f0c0b205210304010b5
  | 5, 1, 10 => 0x1106020c0b56b06030b25506350b1d265060308040750a030e0c0b50604170b14506350e0b2651306030e0b506030b142050603084c0b51106610c0b51177350e0b503422a180055a06150c0b51116560c0b50603020c0b5
  | 5, 1, 11 => 0x3350b1d1050a0603040150304352f0150a03042a0b50318141d00500030e0b1041f0304350b503350e0b1050603020e0b50609080c0b51127040c5f50f042f0b38506030b253855206490b1d50a030c0b1d50604010b265
  | 6, 0, 0 => 0x1127040c0b266110604840c0b6160603352a0b60603040c0ba0606030804350b61106040c181464d0603040c186060f04350c0b61f0603040b1460027040c0b2650003042f0b385060342040b14611060c0b1d4460a0603040b3860603040c580b60304352f0b386
  | 6, 0, 1 => 0xa21303040c0b60011040c0b285060304350b2c6060304350b3b611161e040c0b60003350e0b005a106031e0c0b60006032a0b3b5110642040b1461106040c491860603354c0b1d64d0603422a0b603040c0b3800600060f040c0b5001116510c0b503040b1462006
  | 6, 0, 2 => 0x60304a30c18603420c2a0b00606030c010b1d6034204352f0b60603080b14626001127040b145000304010b0051f03040c0b14603741e040c0b61106040c0b5e60003350b1d00511064204490b60603040b6a14606030418141d600060302350b50a03040c0b386
  | 6, 0, 3 => 0x604480c0b2660603042a010b60603040c18626111604350c0b60603352a0b1d61106040c8b0b61106040c182664d0603a30c0b60603350b1d4460011160c2a0b50006040c18265000603420b6a5130603040c18611063e040c0b60603040c0b206060302040b386
  | 6, 0, 4 => 0x30c0b141d0066911060c0b1d65a1106510c0b60011040c0b2c5033e74040c0b6a40603040c0b606040c0b268a6005a06510c0b5a206030e0c0b6037404350c0b60603040b147b6112704510c0b61627030c0b1d60603048d0b1461603040c7d0b606033e040e0b6
  | 6, 0, 5 => 0x3042a0b140060609040b1462606030e0c0b3866b06030c0b1d60003040b380051306030b141d6110604350b1d600110604181450304350b3800600060f04350b51106040c0b7666b06030e0c0b6060304a50b146060342080c0b6110604350e0b603040c181d006
  | 6, 0, 6 => 0x521116040c0b6000a03040b3850603044c0c18606033a04010b60603040b142860a0304350b386000603790c0b50603048e0b14606030c0b381d6270603040c01606030b14621d6113416040c0b6a10603350b1d6060379350c0b6060304390b1460603040c6c0b6
  | 6, 0, 7 => 0x3422a0b005000603010b1d5060304350b20606033e048b0b65a11060c2a0b60603042a0b386110604510c1860603a7040c0b60603a6040c0b61606030c181d61127040c2a0b6700603040c0b6001f03040b145060304350b8966b0603042a0b60603040c07146
  | 6, 0, 8 => 0x603420c0b1d600111604350b51106040c0b5b606034c0b141d6060304070b1461106040c0b936060304350b4660603420e0c0b61606032a0b146060308040b146060366350b1d6110690040c0b606030ca80b1d6034204350b006061e15040c0b611063e04350b6
  | 6, 0, 9 => 0xa2060304010b60304010b14006a20603350b1d6110608040b1460603040b142c60603040b143b611341e040c0b600a206030e0b500037404350b50603040c01386033e7404350b60603040c184461106040c0b5361106040c5f0b61106040c0b476a20603350e0b6
  | 6, 0, 10 => 0x77060304350b652110604350b6000615040c0b50603350e0b3860603350c0b2566b0603350b1d61106ab040c0b61106040c2a1860603040caa0b64d06030c2a0b6006b06030e0b56b0603350e0b60603040c0b9861106420c0b1d61106040ca90b600030b141d005
  | 6, 0, 11 => 0x4b060304350b6061e040c0b2660006030b381d5ac1106040c0b6002706030401500060379350b50603350b381d6780603040c0b60011270c0b1d50011040c7d0b506030435450b650060304010b60006030e0b3850006030c0b255110615040c0b606051e040c0b6
  | 6, 0, 12 => 0x1106040c0bae61116040c490b6033e042f0c0b60a0603040c0b606030c0b1dad6060304840b146001134040c0b500060304071450603040e0b1461116040c0b14606032a0b141d6a10603040c18606030b141d4465c1106040b1460308040c0b00606040c0b1d266
  | 6, 0, 13 => 0x270603422a0b60604350c0b266060342350b1d6000603420e0b5060304357c0b6000605040c0b51106040b141d6a20603040b38611061e040b146060342350e0b60603047a0c0b6060308040b6265a110604350b6114d16040c0b603040c0b3b0060603350e0b256
  | 6, 0, 14 => 0x114b040c0b5161303040c0b60603080c0b3b60006030401385110656040c0b66b0603040b386a21303040b1460011060c181d50304352f0e0b65206040c490b60603043501386a106030b141d60011040c450b5116b27040c0b6160603080c0b606034204010b6
  | 6, 0, 15 => 0x603040c0b8060603010b141d6004d06032a0b50304350c0b1060603048b0b1460304840c0b00606030c0b1d286060302040c0b603040c18140061116040c0b2660016040c0b265060304350b986030c0b1d4400606033e040b1460603040c0baf60304352f0b1d6
  | 6, 1, 0 => 0xb11106040c0b611060435490b60016038d0c0b506034c0c0b4465a06040c490b606030c0bb01d60342040b140062706030b141d60603047d0b1461306030418146110604350b1464d060304350b60003040c0b1050603040ca5546000603350b255a20603422a0b6
  | 6, 1, 1 => 0x33e040c0b006060342080b146160603840c0b6a206030b141d6060342040b3860603080c0b1d6112742040c0b6033e04352f0b60a060304350b6340603040b146001116040b1455206040c0b2661106b3040c0b60603044c0b3b606030418146261106040cb20b6
  | 6, 1, 2 => 0x110604350b266000a03040c0b527060304011465a06040c0b266060304450b146b40603040c0b6000604350b2650a0304350c0b60603420c2a186521106040b14603040c8b0b00613060304350b6060308042a0b606030c0b1d3b606031e0c0b2c6060304a3350b6
  | 6, 1, 3 => 0x304350b1d006000304181400503042f0c0b14606040c5f0b26606040c0b2647606030204350b6700603040b14606030401390b60304350e0b0060603042a0b3b64b0603040b14652110604490b61f03040b146262b0603040c0b600520604490b5060304350b626
  | 6, 1, 4 => 0x6040c0b142660603420b141d6a106030c0b4461106040b145b6001113040c0b50006034c0b4450603040c0b8c60603040c186a60603840c0b1d61606030c8b0b61106040c0b44606030c18141d65a1106040b1461303040c0b896000304350b105110642040c186
  | 6, 1, 5 => 0x6030b6a141d61106040c0b54606033e0e0c0b611060451350b616060304010b6033e04350b006060342a30c0b6160603350b1d606040c490b26606033a040c0b611061e0c0b1d6160603350e0b606030804010b60603042a181460603020c0b386060304354c0b6
  | 6, 1, 6 => 0x1627030c2a0b6110604490b1460011060e0c0b50308040b14006060304071462606030c8b0b1d606031e040c016550603040c0b61106350e0c0b60603040c8f0b606030c0b1d896000a0304350b5000603422a1854d0603040b14606033e0c0b1d6000609040c0b5
  | 6, 1, 7 => 0x11161e0c0b52703040c0b2c60603350e0b1d603040c2a180060656040c0b2660003042f0b1450603042a0b8960304352f0b14606033e042a0b603420c0b1d00606030c7d0b1d61106040c010b60603040b14956060304350b4461106350c0b1d606030c0b1d206
  | 6, 1, 8 => 0x603350c0b206060302350b386160603080b14606032a0b14626691116040c0b6060304350c016160603040b38600069f040c0b5060304010b1d6060304a30b14600060318141d53406030c0b1d6110604352a0b60603040c0bb560011160c0b1d5060f040c0b386
  | 6, 1, 9 => 0xa20603041814606033e350e0b61606030c2a186060308040c1865211060c0b1d6110604170c0b6161303040b146000604170c0b50006030c0b205a1060304350b6060435170c0b61106040b14266500603040c0b6000603020b3850603a50b141d60006040b14265
  | 6, 1, 10 => 0x604510c0b26655060304350b60603040c182c66b0603040e0b60603040c183b60603040c0b99606033e350b1d6270603790c0b61106040c0b386970603040c0b61106040b1462603040b141d0060006033e0e0b5031e040b1400606034c0c181d6a2060304840b6
  | 6, 1, 11 => 0x603040b381d65a11061e0c0b6001106350b1d506030479350b61127040c0b1d60603350b1d2061113040c0b1460603420c0b4460603040e0b3860006031e0401506030466350b6001106350e0b500030c181d0050603040ca80b6711106040c0b60603422a0b3b6
  | 6, 1, 12 => 0x6030c181d446110604510b14600060f040b3851606030b141d61606031e0b1460304350b14006060f04350b3861106420c2a0b65a6906040c0b611060c0b1d936a20603790c0b60603080b141d60603040c0b9460603044c0b14600110604010b55a11060c0b1d6
  | 6, 1, 13 => 0x6040c2a0b266770603350e0b6000603350b205111642040c0b60603421e2a0b6060342842a0b600060304350150603b6040c0b6a20603048b0b60609040c0b1460603040c0b6f606030b141d3b6130603040b62606030c2a181d66b0603790c0b606030e0c0b146
  | 6, 1, 14 => 0x603040c0bad64a1106040c0b6110604350b3860603042a0b1461106040c181d60603040b1444611060c0b141d64d06030c0b1d6037442040c0b611060435170b606034204840b606033e040b3860603080c0b62600060435170b5060342041814606030caa0b1d6
  | 6, 1, 15 => 0x113427040c0b6060342352a0b600032f0c0b1d50603040c0b7b6060304350b2560603040b3846606031e0b141d603352f0c0b1d61106042a0b14671110604350b600032f0e0c0b50605040c0b546001106040b385a106030c181d603352f0e0c0b611060c490b1d6
  | 6, 2, 0 => 0x603350e0b14600060c0b1d265110604480c0b64b2703040c0b6001106422a0b5060342048b0b61306030c0b1d606033a040b1460342040c180060304352f2a0b6a10603040b1460603040b14546521127040c0b6001113040b14506033e422a0b60603040c18896
  | 6, 2, 1 => 0x6031e0401146001f03040c0b5a206030c181d6130603042a0b66906040c0b266060304350b6a6000609040b1450603350b141d6001116040c1850006030e0b145060304350b6f606033d040c0b611060c0b1d2666b060379350b611064204350b603040c0b44006
  | 6, 2, 2 => 0x1606030c0b446a20603042a18603040c0b54006521106040c18606030c0b1d436162703040b1460003370c0b1d50011060b141d503042f0c0b386110604010b146000603080b6251603040c0b2860603b7040c0b6031e0c0b1d0060603040c0bb065a1127040c0b6
  | 6, 2, 3 => 0x3350c0b1d006110608040c0b606030435011460603040c0b3b600030e0c0b005060302350c0b64da206032a0b603350e0c0b0060003352f0b1d54b0603040c18606030c2a0b3b60603040c070b6691106040b1460003352f0e0b50603040c45186060308040c0b6
  | 6, 2, 4 => 0x304352a0b0061106b8040c0b6b406030c0b1d61606030c0b5461127040c490b606030804181461106040c0b3b60603040b146e60342042f0c0b613060304010b65a1106040c186500603040b1461127040c0b14603040c010b0066b0603040b146000603020c0b5
  | 6, 2, 5 => 0x60304ba0c0b6060342042a1860006030c671d50603422a0b1460642040c0b266000603040c075110604b90c0b65c1106040c0b616060304181460603420c0b6a6060304010b6260603420c181d6
  | 7, 0, 0 => 0x342040c0b006002706030c0b1d6000603040c7d0b600110604350c0b6000603040c8b0b6000603040c0b8960006033e040c0b606033e04350c0b73406031e040c0b700a106030c0b1d60016060304350b6a20603040c2a0b7001106040c0b1d60011061e040c0b600060342040b14606031e040c8b0b7
  | 7, 0, 1 => 0x6033e04350b6004b0603040c0b6000603040c450b66b270603040c0b700a20603042a0b600521106040c0b6060342040c2a0b74d160603040c0b700a206030c0b1d600060304350b1d600000603041814500340603040c0b600001116040c0b5160603040c0b14700060304350e0b6060308040c0b147
  | 7, 0, 2 => 0xa2060342040c0b7001106040c0b146004d0603040c0b600060342042a0b6060304350c0b147000603040c2a18627060342040c0b700160603040b146000603420c0b1d600060308040b146005a1106040c0b60000110604350b56ba20603040c0b7000003040c180050603040c0b141d706031e040c0b147
  | 7, 0, 3 => 0x1106040b1450003040c0b1d00600031e040c0b00600a20603040c18600060304350b146000603040c0b626001106040c0b2660006030ca50b1d6000006040c0b26500130603040c0b600060304a30c0b6000006030c181d5000603040b141d60006031e040b146000304352f0c0b6001106040c490b6
  | 7, 0, 4 => 0x130603040c0b1470006031e0c0b1d6001106040c2a0b6000603040c0b446060304350c2a0b706031e040c0b54700060342040c18600110604510c0b6001606030c0b1d6001606031e0c0b6000304350c0b00606031e040c2a0b700000304352f0b50603040c0b1d447060304840c2a0b7000603044c0c0b6
  | 7, 0, 5 => 0x162703040c0b6000011060c0b1d500060304352a0b6060342040c0b3b716060342040c0b7000603040c010b6000603350c0b1d6000006030e0c0b5a20603040c0b1d7a206031e040c0b7000603350e0c0b600000304350b00500a10603040c0b60603040c0b14627000603040c0b546270603040c0b1d7
  | 7, 0, 6 => 0x160603040c18600000603350e0b50603040c2a0b147060342040c0b1d7000603040c0b3860603421e040c0b7000603040b14626060304350c0b387006b0603040c0b66b060304350c0b700130603040b14634270603040c0b7a20603040c0b8970003040c0b1400600691106040c0b6a2060304350c0b7
  | 7, 0, 7 => 0x60304350b38600001127040c0b5270603040c0b147000603040c0b6a6000603040c181d6006b060304350b60006030c0b141d60603040c010b14700110642040c0b6000003040b1400500a2060304350b606033e42040c0b706034204350c0b7000603420c2a0b60000060304010b500000603350b1d5
  | 7, 0, 8 => 0xa2060304a30c0b700270603040b146000006030b141d500060304010b146000603040c0b2861606031e040c0b70003040c2a0b00600001106040c185000603040ca50b60006034204350b64da20603040c0b700000603422a0b5000603048d0c0b6a20603040c0b147000603042a0b14600000603040b385
  | 7, 0, 9 => 0x603040e0c0b60006030c2a0b1d60006030c0b1d446060304350e0c0b734160603040c0b70000030c0b1d00506031e040c0b1d7000603040c0b2c6000603040c0b3b64d060342040c0b70006034c0c0b1d616060304350c0b700a20603040b146001606030c2a0b600060308040c0b6060342040c0b147
  | 7, 0, 10 => 0x270603040c2a0b700060304840c0b606033e1e040c0b7060304350c0b1d7000603040c18146
  | 8, 0, 0 => 0x603040c0b1d606031e040c0b6160603040c0b6000603040c185060342040c0b6a20603040c0b6270603040c0b60006030c0b1d50603040c2a0b60003040c0b005000603040b1450603040c0b14600060304350b5001106040c0b5060304350c0b6
  | 9, 0, 0 => 0x603040c0b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | 9 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x73bf820038fa317f8c00e3e801fe3000001ce81f7ff
  | 0, 1 => 0xe3e801fe3003fc7ffffffe200073bf820038fa007f8c1d
  | 0, 2 => 0xfff801fe3003fc60000001dfc103bfff003ffe0001f7ff
  | 0, 3 => 0xfc1001fe3e74039ff8003e2fff83a01cffffc60efffc62
  | 0, 4 => 0xfc173a000ffc039ffff8c00ff1801c7d003f04000073ff
  | 0, 5 => 0xfc1001f82000001ce8073fffc103bfe3003fc60e81f462
  | 0, 6 => 0xfc1001c7d18bfffffff8f9d03effe01cf88039ffff8c00
  | 0, 7 => 0x7fffffffffc7c00003ff00003bfe3e7400000000000
  | 0, 8 => 0x7c4000003fc6000073e200073bffff8bffe000073ff
  | 0, 9 => 0xfff801c7d003ffff17fffffff1801ffff8bffe007fffff
  | 0, 10 => 0x73bfe3ffffffff8070620007ffffff8bfc6007e0b9d
  | 0, 11 => 0x7fe000ffff05f17ffc1d000001fff000001ce80039d
  | 0, 12 => 0x73bfffffff05ffffffff0007fe000003fc6007ffc62
  | 0, 13 => 0x74705ffff8f80fffffe01cffffffcefe0800
  | 0, 14 => 0xff1800000077ffe317e080003effe000ffffffffff8c1d
  | 0, 15 => 0xe7ffc7d003f05c07f8c0000003bfe3e77fc6007f8f80
  | 1, 0 => 0xff1801c7d003fc6007f8f9dfff801c7d188001ce8073e2
  | 1, 1 => 0x73bf82003f0400007062ff1f000000000000ef1f462
  | 1, 2 => 0xff1f3a0000740000000001d00e001c7d003ffff17f8f9d
  | 1, 3 => 0xfff801f82077fc6007e0800fc1000000e740fa31000000
  | 1, 4 => 0xff1f01fe3e74039fffe7862ff1801ffff8bf3dff807062
  | 1, 5 => 0xe0fe000188039f17fff9dfff80001cfffffe007e7be2
  | 1, 6 => 0xff183bffff88038317e7be2fff801fffe03ffe000073e2
  | 1, 7 => 0x1ffff8bfffceffffe2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdb4739f909439f8a5ed8ca4e3e211b6729f6d9cf81bdaf
  | 0, 1 => 0xebe2172432936c001db6fe0924739fb494faf8866d9cbf
  | 0, 2 => 0xb6c6b1ff3bd36d18c24901ffda4bfffcd6fff9ac012dac
  | 0, 3 => 0xfd84a9b6bef0939ada49cb8b6c68edb8d6248e5db6dc63
  | 0, 4 => 0xfec7b800329db79addb6358924631f7c633fe16a126358
  | 0, 5 => 0xb484a1f9494f6d9ce00310bfca4b724328248e55809c23
  | 0, 6 => 0xb484a1dfc52edb7fe7feffc035b58db8d1092e73c91ca7
  | 0, 7 => 0x1949ffbff3ff7f2492fbc002037b6feff6c042249003
  | 0, 8 => 0x1940920002da77012634024c6b1ffbf93ff9ae12f35b
  | 0, 9 => 0xfbe219d7c423ff7fa5b7ffbfe9de1fffff2db1a05b6fe7
  | 0, 10 => 0x925f79b6329fff7fe125043000007ffffe36c0007ff3df
  | 0, 11 => 0x925f7e9272fff27787ff35f492031fffff36d1ce49b39f
  | 0, 12 => 0x9247316dfffff2129db6ff8041ce69200136ce5e125c63
  | 0, 13 => 0x1200690007050779db6fe0fedff8dbcd7fff9ee7ec250
  | 0, 14 => 0xfe9de800001fff9adfe4250027b5692729fffffe7fdeff
  | 0, 15 => 0x24c6b1c7c42edb1e05b4ef44900396dbff3686527f6ff0
  | 1, 0 => 0xdb1949d7c4736ce53c92fbcffc6b1cfc52000652002100
  | 1, 1 => 0x92673fb2001368042001003925f4000329004807f1f10b
  | 1, 2 => 0xfedff9248c712400a00100b24e6b1c7c42edb7f26da39c
  | 1, 3 => 0xfbe319f9095e486525a4250fc9de9248e1000610001003
  | 1, 4 => 0xda5f61b4bef2db9effe5253da1941fdbfc3f39ad924040
  | 1, 5 => 0x6da0be00308c931a87ffffcffdfc96d8f72db7f05a6340
  | 1, 6 => 0xdb395ffdbf91b6821fe6350ffc6816d8f03ffffc5b63c0
  | 1, 7 => 0x16dff8edb1ee7fefe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 187 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 187 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 187 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 187 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 37
  | 5 => 865
  | 6 => 1597
  | 7 => 390
  | 8 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfdeeb234fda11795f5c85d38e86856a1ddfd8dc4db0f836bd9027682d62c1c43d3eb9aaed2f0b123d2ebda94c72b3d4abe73f530be6f1ea1ac3feaeb997e5bd692175a3c8874cca785037ae677ff31cf6e2d486f6dcbead961579beb60b1693150fef9c74b78a83d4463c01440c36a563ada687e38f2c8e536fbec4a324e0cb32bf36334193b4127157f722d08466e1402d2e6e1
  | 5, 0 => 0x10c2206110b098a810439c5b0f4b90140f0260ba0ec4fd330e604d1f0d5261ad0d120b840cfbefcb0bc939240bbaa5a20b996e500b7dbea40b78e8150ab2f8880a0627130957ed3f0954f4fd08c79078088cc1ac086ab43e07ee043307d2e9af07c982bd07482eb806f7557b06f27eec06bf230006a0e5800655c6ae062ee4f105ec85ac05e7af1d059c14a2057a9344053e97900539c1010527368c0503bc46044389720407348104025df203fb8dfb03f2752b03cbd22d037297e10351e5b5034a96cc03245fee02b3310d02a9d09c02a830f002674e410217bada020b6b2601a07bd9016fc4ab0102dc5b00fe05cc00e072e50070ba0a00501d3e0045f3da
  | 5, 1 => 0x20c71f7420c64b4020c55dbc20c174b12088b8e02057cff220447a732013fbcd1fc81ded1dda8bba1dc68d761dbca52e1d14d00e1ccc2eb61c7ed6101c6efaf91c500f751c2b91e01c2adef21c2901771c20b8bf1be737f71b642b2a1b4956ba1ae92b851a891d9c1a6dcdbd1a5685671a1ae961197ed9ff19780a0819525b40190106e8188cf62317fb0dc117d899291717e8fc170b73d716c9e412167a81d91607d23b15d68d4615b05308155d1cd71505095114d4b4d914a62240149228de1489bd1b1489a6641447d5b413e7916e13d9c3181382dfff1372d799136e010a12df29ca1293b789127b5ee811e493df11962aeb117cc4851157b4ba10c79ca2
  | 5, 2 => 0x343dca9033e5141532ce4978329fae00326d03a23257cf2c319a9b8f31580f94310f34bb30f7b5f530a8841f30818cf72f4a9f452f4793972f4426cb2eb79af32eaa7a952db863252d5c8ae42c9ddb2e2c8a69ca2be123182bc847702b8ae3e92b895ddb2b6fe68f2b49df182ad31eca2a88de982a467b302a2b0f8629e5e5c929c8efe62984785629640d7b28dcb8d128a5e313285bd4bf2838b5c9281d1607277599b12747738c26f5c4cf268e8e182644f4c0256078eb25309af424b5c45124a8947c23a88c892393b1c32347f0ec231ec4e5231bad6422f158b222b8f10a228162be228069cc224b7ad2224079fa21e6a5a620f9077820f430e920ee8266
  | 5, 3 => 0x4825e4a5480fc5ce480b13b747424cac4726dcaa46abcc7f456bc9c94521bb7544edec8444e2fcbd44a93388442f3ad043bbab8543a7a7e9437fa8a742ec1819429d56cd42602882422deb4841cf135741cdbab34173f773416e7b324111232e40f98c7440822078406e733f405920f4400dd7a23ffb9e1e3ea9e4453e943c673e4851e93dbeee2e3dba179f3d5ee81c3d1db6a83c006d943bdfba143bbf63763bbbe40a3adcf4f83acf3b4138d6d09838c9eb16388d90f9388898a5383bc62837f5abde37d1c608376b7dd13670acf6363df0be360d5a69359877ab358379be3575c36b3570ecdc35299496352269b0351bf4cf34eabdff34d560613442a11f
  | 5, 4 => 0x5bafac8c5b70c2f75ac06e625a79adde5a711ca75a10684c5953990a5929426458ead55458bf399258953c1858640b935855916957be22c257717db957424eff570c8b4756fff24956fbfe8656e119a656b3253756b1fe71569920b85675f3345663798c562996735565706f554e7f5b554465cf54be43ac5425f85353f538ea5391b35d536bac1a535b7b1c533f15a45337f01d533693ac53062a0152d3411f526d6d6f5268c7da525e5e61523baa215236d39251ed40ca518fca9750f2753e4f46a7ea4d507cb84d2dd7f04ce31c4b4ccd13904c1085fb4be9e4c74be5c78d4ba117864afd02c14aed68e94a2464d94a024e7d49db610f492cfabb48d184bd
  | 5, 5 => 0x6ae7b2756ad927696a802d866a77a9446a16636e698a83ac69724bfe67e36fb267d428a367c2e97767b60a4467b34f9f679810b76771bacb6767ce5d6741cab56717203c67085e7966f3ff11669bdfe165b00ecc65aacb3d65a5f4ae659718d0653691fa6531bb6b64d0fa6d641c5d0f63b85f5a6371a82163606eda6317cc6f6268d3a7625468be6240f60062140846620213e561bc873c61ae96106183c263618200ab614dbda8612351d560d6c02f60d41f4660c3122b60855670603b13415fe5d2a85f5376485ef3d1fe5ef25c9e5e93a1695dcd22845db6cbf65d681ac95d3715955d0df5b95d091f2a5d085b535cd9d2685c4adf765c21a47d5c08d201
  | 5, 6 => 0x7f5e40227ed03c767eaae6f37e747cc67d78a4367d3e324b7c8f2b9b7c885ba47c6de4967c0d78397b9eec407b9a15b17b803f147b63d4c07b5754f37b437e227b2270bb7aae377879fb1ca379cb47c5798ad375791d573f78ecaf44780f0b797741316376e1368576c9a38a75b7a11c751b781f750311d074ff440e74fa6d7f743577ca73d7ee3e73d271fd7370689473178e3a726bc74172654a1f722b5725720f2314720a4c8570bb1fa070579a1370006f646ff629eb6fb8026c6f86ce006f464f386f2c63926ecaae206ec5604a6d7715286d6eb2366d0ef0556c7d0ef56c569df76c51c7686c11aa806beea9e96be6b2cc6bd9c8716bc6ebaf6b14317f
  | 5, 7 => 0x92e5aeca92c33050929c28829259ea6591c7ec8f91b9c81891af182d91749a929014d2e18fea9e4d8fdde6958f84a6628ee7c09e8e3a4ea08e23c4498d63390d8cedc59b8cac8cab8ca687b68c745f178c37d1ed8bf2dacf8bda2beb8ba6c1358b9194f98b8a8d248b85b6958a181fd189d59d35886f309c87c002778769fde88751798186e0969e864f5b16862f9b4685a61129856fb48f853adccb8505b46f8503dd3b84e5d0f284b3ef7784a04ebb84a00b4e842c2dbd83f2397183e0ab9783d31bbe83ce452f83b9e5c7838d55278363d7d482999b9b8270b1f3826bdb6481ce437581cdc4a581c05d7081aa7a4d80400e917fddb3257fb051c97f7f4c95
  | 5, 8 => 0xa52a0f5aa50cd184a4b2cd27a41cc714a40b4d80a3e78cada348f630a31c065ea273290ca26a41a8a1f738d1a0dbc76ea0a284bca06c74b0a04b6e01a0155cd39fec61769fcc26bb9ee9817c9eacc5669e3c58d29e17378a9d5a980c9d5060509d253bd99ca575759c459f809bf3f3bc9bb508ed9b9d27059b920fce9b4cf56f9b34e6449b1579cb9afb73b99adb32f39aafd4339a9888ca9a3e8aec9a0a8f1499c0aa719980fe92996ea257996dcc1a996b5ccd994e425a9844c54a983f203c9829bb76980964d897ee3f4197e8577197cad4ce97b8a17597a87022975fe1c1968efaf3961acd54954a1a84954a0b5f94c8807b9493f73e939ece7f935383ca
  | 5, 9 => 0xb7eb4ea5b7c46518b71e865bb6b32522b677141cb646e548b633b2d0b5fae51eb5ba026fb53bbbc8b41da234b3590055b34b10eeb334f9a3b30f9448b2c3dbd8b232d54db210013ab20ff215b1c92591b1b9cd6fb18e6731b150a34cb0d0e076b0c9717cb0ba38f2b06f8442b068df5bafd3dda5afcf0716af891706af1fd11bae96ff96ae68f726ae3b11cfadfdba85add9cbf9ad705dfdacea0c93aca8a3daaca3cd4babe81f95abd5e214ab4b065bab4af0d5aae9aaffaa7c0b4baa4a4438aa1de9ffa9b882e0a9b3ac51a977d952a9521340a909bb6fa85f8717a7fddfada6f46dd1a68c7925a661ca13a5f1a4e7a5e97b1aa55a62a2a5501ae4a5351752
  | 5, 10 => 0xcc99c45bcc94edcccc675835cc2d049ccbf38af6cbeeb467cb33b46bcb2edddccac3a13bca448cb6c89c078dc89b3b2bc8112092c80ccd4fc7f0c9f4c6d4c383c63c37ebc637615cc54b8323c4c65ae5c4af1472c481f4a1c47d1e12c46a939dc465150fc3e57333c3de512ec3525fdbc333ecf0c32f1661c30d9cfac2e6b511c2df0182c2ac5724c26aa57dc2204958c1eff610c1a2535ac0f65fd4c0b321bcc08c5fb4c0226bf3bf49feacbf30285ebef11240bebbaa27bdd0e7ffbd6d5337bcb8b65abc985fbcbc4d8918bbf533bbbbb393cdbb78fa15bb21b259bb1e305dbad9eebcba9f1582b9e10767b98b5005b953208cb923d3cab8ea1bd7b7fdd452
  | 5, 11 => 0xdddb92c6ddc13115ddbe8914dd621864dce43ee1dccb23c6dcb5af48dc477be7dc31f234dc0e7002dbfda924dbde9d35dbc5c628db651d93dad8050edad1101bda7aeb22d95f3e6ed8f29e2fd8ab926ed874fe15d79fd572d758bd35d7464cb8d6c56ba3d693dc17d692e148d6230240d606bd73d5ab4d7dd58ab210d5828a20d5509a2dd522503fd503a03fd47daf3ed41811ead3a60b92d3a3bb1dd3972ea1d38b32c5d377a259d366affbd33cfad2d3169c79d3067b87d2b62c21d2448b28d0fd7416d08df769d046c389d01f5e62cfda5ed9cfd5884acfc2fdd5cfaf1ce0cf57a912cf3f5c79cedc3273ceb703c2ce23d565ce1efed6cd430eaccd2f0d85
  | 5, 12 => 0xf1a71c53f1246973f0ddf8a0f0dd32ccf02b1f9fefdc832fefd3a80def8a9a51ef7b47aaef4df3ebef332580eedb46c6eeb6fb59ee1dbb55eded11d2ede3b835edb0b796ed1f252ded104a5dece51b94ec490353ec27e7f7ec090af7eb281d7deb1365a5ead877c0ead3a131ea0025f7e985171ce97e7656e937c6fde921c867e90b38e6e7d7b2d5e79092a4e778ff23e635192de5458470e4de9511e4da9523e4af1e7be4aa47ece475e5dfe458ae80e3f437f5e39b7ae3e3893083e3021ea1e2fd4812e2fa2e8ce21169d9e17d0c4ee16094a2e0ac936de0ab59e9e08b3d28e00283bddffeeba6df707c22df6949dbdf461762df41e989dead34b1de32c257
  | 5, 13 => 0xffd57f5ffe9e4474fe7fa3b1fd9ecd40fd755949fd6dc80cfd5502abfcb67612fb9d22a0fb4b2095fb4a7ae3fb45a454faf8a90dfa803557fa26c3f9f94289e5f92b1ef0f82fce1ef82af78ff80e12d3f79be48af72aaa66f6fa5c17f6e63321f6c356e4f6899f5ef5501325f491ce04f481ad12f318fc73f2dd77ebf2cca429f1a7247f
  | 6, 0 => 0xbbf58150b8a47870b68336d0b1418d30acb70730a95032d0a91ce750a625f7c0a5dfa3b0a18841b0a073c3409fe484d09fa0c8a09c8a7620963e0b909596e0a0911589f090c821008cb3f4f08bf9489089a268d0833cf5f07d83a2c0773b418070e275306e2dcbd06d6ed4206b4a15706b248a90658de2f063ff759062624d4061338a705c7104f05a1b35d059db1ef053ff4f804c21b95047bb7bd046f30c0045daa990458d40a0406a7b903ecae35038420d2035a57ea033603da03258615032020ba0311055d030abf3202e952f202d9505f02d0804902bab77a02b80fdd0262ed1d01f3c40f011f968001193c7300d3e4e800acd78a00957d07005be59c
  | 6, 1 => 0x15e9de0d15ccc0cc15a71cec15718516156358d615622bcc14f78c5e14dd986c14d8745f14d4b4d9146641a113c3010713b469a7139c68f613683aad1365a85b12fa506a12edf1a312df355912960c41128acd4e12601c7b123cc0a41236ccc01227ae88121d571611d974bc11c7c69b11a4e363114ebebd11071bae10975659104a5b170fef145f0fb6f6d10fb614d10fb13e420fa46e150f9d93a40f6316090f4980990f1c1ffb0f0260ba0ec377250ebc3a320e5af45c0e572a460e2739aa0dfaa44c0dd0031d0d6ebd470d595f530d595d890ca80ba20c87b5040c6e95e90c477b240c41fa1f0c3d95280c3d23900c38be990c26fa5d0c11a2fc0bf6aff0
  | 6, 2 => 0x2061a483204d4e382006d2131f9666ff1f9077f21f892b981f5dfbd61f5925471f4e1a511e81444f1e3e24361e2d61cf1e03d84a1de8f2771d70b7a61d6bafb61d666c9d1d21cc521d0240f41cd9d41d1c5ec81d1c474f581c450d571c2ae96d1c2883c71bf4e4b21bc5544f1b53368b1acaa00b1a9cc4fc1a97ee6d1a5ac59c19e381c819dea5a719de084b19851220196db55719572e5e1954ec5d194266c4192361bb190a7d7618ee363318b8c518188e5ab01885c8f6185b0bc61853e7a0182f5a9a17c89559178fbe4817796c9017780f81177338f216f75cbe16da5d0816a7a501167a2500165bb30316531dc2164820c616411469160a59e915ea7164
  | 6, 3 => 0x2aa15e862a9ed7202a971f512a9248c229ff991129f65f6829e43b73296c8754296a7e6f294975cb2948f2fe293e7a9c292cfe5f29260cb228db7cc628891898288146ff282aa337280aa08d27ce028827a96b3427a1c11427882bf826ce869c26c81db226c25da326b767c026249d3d2610cf25260a8e4425f6e94825a8b45b25a6cf0525a358ed259126052586953a253c66e6253958cd24ee49e124ba30102476f5f62423ccaa24209e6a23b7490b23af95f1238d974c23899f8023826cce236d131522fac6a922acad78228a96bc227e9552226a1081225a9588225232682228958c222715d52215909d21b99f9d21b53aa6214ab40320899163207e6375
  | 6, 4 => 0x34d5a15434c5507734b5503c346a9a4c344278d833d37dce33c8943e33ab1adf3396f5bd339035ff3309478e32d0566d32a52d4f3270d035324f7bcf324c13f1324a523932160f3631db292b31b2b8d53159325b31477bcc313a0ded3136daf9310e8f953090ba6d3060454f302150c430146a7a2ffe6d8c2fe41d792fb3d8592fa848e62f8ded842f8859322f5bf2f72f534db12eee9dc62eed953e2eadefa42e7f1d842e5c6a142e53de6f2e4e27662dfe9ca52dd955e62dd647472dd170b82db8c6b32db3f0242d7342ce2cf5e89d2c7cdd872c75ba7a2c2bdd7e2c298d462bc847702b9b895c2b6246aa2b3318932b3153152b20db122ab476292aac2364
  | 6, 5 => 0x3db6d7b23d89bbb03d8976753d5622633d3c72e33d3472c93d223f5f3cef90243ce606333c9224c13c51a1573c433d163c2d0c123c0e5f793c046e2a3bb07c223ba178f73b85705c3b8099cd3b71aca33b6a0ca93affaa473aec3d763adf63a63aca70dd3aaf2e633a84da2f3a5581a13a4d2db03a3a9d8c3a384ab739e3e82b39b18df839a20f44399cf32a392fdb1b390e198138f3410c38ee6a7d38c268bd389c7a31388b3b05388a1b9f386aadb23859abf23858689d38469fe53801582137df71ca37c3525137759b88373ca021373647a337124f4136b68c0236a999033678605a3628cd653602dd7635f9b5be35ec4fc93599faa53543178c353b3e69
  | 6, 6 => 0x483f2048482df62748282d6047d7bb2447c8a56447c3ced547affa754792a8eb4763a759472c59384723e4b046c57fc7469a2b4b4675fbde460fb3a745d1d68045a029c2459d6c5545866252454eff4e451a4d88451576f94490b63d44400d4c441725d543fade9543e5a6ea43cbfcf343bb62fd43afc9fe43a78825434decc543306c31432d9bad4329276942c99c0642c69a754266d18d4259243d424f09134215d0c541a632d641a15c47418fe6e0418016c6416347be414c79f740d2b0fd400ec4cf3fec9ef93feb420d3fd9b56d3f95b07a3f6b74eb3f68b5743f5e45413f2840863f0c90153f0385173edda5123eaf16353e70bac73e48b9c53dcf84a0
  | 6, 7 => 0x53547831533f15a452d4f05d52d0e28052c3d8de52b08be252a9eb1c52619577525fe15b523241d65201251f51ff799451f07fe6518b372d5181833a516e34e7510484d451045e5850d4a3db50b95ac150a5782c5034b35450218ce65000fdb34ffc27244fb416ae4fb2c7be4f88e7804f71fcbc4e9fa99d4e4c41494da4025b4da15aa54d92854a4d10dcb94d0c062a4c73122f4c6505174c62aec24c2eb4744c2c72734c1250dc4c0d7a4d4bda6a3d4ba4ef1c4b1d88fc4a9186e64a8a631c4a0f375949e0933549cae6e449c7cc7b497e799e4938c7dd492534184917f17f48fc53e548f1e29248d75d0748ca27d748a3479348a02a34489276a14877b35f
  | 6, 8 => 0x5c5400c05c2a5fee5c0de4495bfde1b65bf8aba95bf3d51a5bafac8c5b5093db5b4db9575b3b780c5b36a17d5b1a7daf5b08dc075ade58fd5ac8bcee5a82bfc35a2e28bc5a27f51e5a0b895159c1d1705984d721593e7cd95937732e59329c9f5920122a58f63c6558edd83758d6fe08588459cb5868ac1b584b5712584680835841244c57ef2af057905793576c848e5769b23d5764dbae571dd854571b685756fd873c56ecc68a5691195d55e29c2c55de4e6455a967f0559ec35b557525f455685cdc55500255551ad0d854ed644f54c73ed754bb583554ba8aff54a8fd25548c8e2f5482578e5477bade543b823e542e7b9c53f538ea53e021b55361ed29
  | 6, 9 => 0x66a0f693668c46c96687703a667079e86635d6ce6635ae2065ef725d65ddd8356581fc256580bc026578a3316569e05f6521c88b6474ef0f64298e0f642394a4641c25aa641bd5586411c95563f23fee63ae005863aaa43e638b81de6387eea3638318146317cc6f630bb27962fea2b9628882376236e0eb61a18f4e619a1df16189f65a616127b1610c1cf76104b5f960c3122b6091e3a96036af975fddea125fb514245f9af8975f4ab62b5f48742a5f3ab2cd5f16e8875eca695e5ebc8f3e5e87feff5e75126d5e493c545e30e82c5da2436e5d6ed9445d6d0d235d450f345d434e265d404ae25d3e77975d2b39105c97c29a5c82b4a05c6442a35c5a9531
  | 6, 10 => 0x700e033770092ca86ffec0b26fd7207b6fc11a896f9eb6576f80445a6f5b71066f12e4ea6f04aa606ecbae436eaf18ac6e94fd9d6e5a87dc6e55b14d6e01f4576dfa5ab46de87f5a6dad31466d484a056ce8fb826ce157bb6cb2dc486c7d5a7b6c6578936c3f30526c14712e6be220206bc2860a6ba384816b9f07246b7825c16b6a66e26b6590536b62c8656b432fa06ae2f22c6adaada16ad2e0a26a963e496a5994666a303e106a2bad056a18fb886a01ab7769a35eeb6917403768f20d0468daa62868d5cf9968d1b66668b6b4d46877cb3f6840b1526805e3e367d6655267aab76d6742970c67369fdb671dacbf66f9b45d66e366c766e107e366ab59c6
  | 6, 11 => 0x7d78a4367d326a887d2f316e7d2601b67cc73c0d7c0a08707c03ec477bf9cc327ba6d3ae7ba326a97b9be9987b8ea1d87b8275f47b63d4c07b437e227b228e717ae63b8d7a9af0227a9619937a59ca247a32f3d97a230fa479eb3b2179dc0d6e7990861f79202cf97919e77678ff942178f38eb7782685647821e77177bf20407793d322774eaa587731055c76cd5905765ed56075b7b6b9754f7ac47519760974c6618e7467bdce7428ce5e73fa479673dcc70273c36df273afe8eb7357987a7317d14d72edaf2c7256b48471d16ef071c6c12271c1ea9371ba33bc71729830716ad64a714aacda70bb1fa070b4b3047096d26770947849702fb8a070286c20
  | 6, 12 => 0x8753e9aa87525c308726de0a86f624c686999d648697d42586592fb5861a5b408609da6f85f7a37c85d52f178593772d85856c5b856d1775856c076f851c43bb8504067e84e5d0f284e0fa6384c58c42848f60f7843c374b83f3f8f183d22d5a838c2d66835c61ca83522d7f834d56f083423838832d130783283c788315b20382dd1c4082d4c20082b8141b828ee54e823897e68225c3c881b9fec781729c498130fb4080f9994980e20c6080d5426c804dd5598048feca7f7fb8ca7f7d78bc7f758de77f7370107f5e40227f2fca8b7f2f1f9b7ea2cc317e81152b7e7296ee7e5f20297e5b860f7e5a499a7e561b497e3555f97ddfcf827dc72d177daeb364
  | 6, 13 => 0x92e0eae292c330509295518692949db79254bd1892487d5f9236512b91b17c7e91715b76912f8cdd9113e54390f3821390ce2b36909e2abc907eb66690646039904291b4903d756d901e14b3901d7f30901295a08fe5170b8fa740fd8f97c61e8f9484608f68ea0f8f58c91d8f3d4e0f8ef597258ed918198ebad1978e99398d8e8bedb18e3259cf8e23c4498da572488d92e98c8d80dc5b8d2c74508cf17c328ccb3b358cb1f29c8c9020d68c11c50a8bc59abf8b42871b8b22dd288b1e06998b121a6c8a7dc3b28a589dd38a250ff68a1b721a89f2ee6d89c6144e89a9368c893f709388c625e088b8b0e8889c4b4e8850daf38817587b87b2e2e48772b8bd
  | 6, 14 => 0x9cb705f59c81e5769c5ded149c26956e9c1f488e9bd6d5f79bc3dcd69b9696a99b705a969b5fe4aa9b481b8d9b47d6159afb3caf9a749a1a9a6feb619a5d76709a4cd29f998ac4079970d015996e65f498d9722098c9d2fd98b91b829887b60f9844c54a9828166e97e76af097aea6de979b19a29773b055975c30ce97583902972da36a971fb0da971e04f79713667296fe56a896e8f65a96b121d7968edb2f967b719a9635e5eb95f5af5795c57ad79567e8079560084d9524ff3195101f9694fde00494f5e27894e0bec194c8d87f94b85f89948e9e00944cfcf7944a2e7a9441993993d5ee8893a9ea459374a8b2933760fb93328a6c9324bc1692e607d5
  | 6, 15 => 0xa7fb0529a7d46140a7d30bd6a7d0898da773c6afa72fec1ca6f5d577a6cf0f01a6c5ebfca6aee591a6739f0ba640bdcda618ebbba5c87b00a5a38837a59f1bd5a54600cca5255340a5240f61a50c4b32a4d3ec7ba4c2be2ea4be3201a40dd037a40869bea3ea9a00a3deee07a3c42c1ea3aef473a35c388ca34cb811a327f4f2a31f166ba30732c0a274cad4a1963f0ba178a9e5a15648f7a1366c63a0b27627a0a2b067a09dd9d8a08b4f63a04876079fa2c8f09f4be43c9f3444fe9f2db08d9f150c9a9edfffa79ea891469e7b78ee9e3ededf9e3a08509deb5da99dd9e8429dbf7fff9d66a6939d544d899d4433f29d1f6fec9d0ef0249cc8bcd79cbbdc84
  | 6, 16 => 0xb3b99276b358a598b334bc0cb32bc2a1b2e322a0b2d21e99b2bde8d4b2a23ef6b2338202b20453a0b1fb8f5fb1ed2c06b164d23ab0f7e3f7b0bf1527b06035a9b038cdb0b033b0bdb0249487b010212eafe61567afe4be8eafdcf8fbafdc255caf891706af404625af1ef1bfaec4585baea3e454ae96ff96ae8465b0ae59fc0aae483a1cae16ef78adac906fad52cb20ad32a242ad2358f7ad147ea8ad035c23acc5fab2ac8e17b6ac3e3dc0ac2ed0c5abf16d8caba0569cab851faaab4b065baae9aaffaae46414aa75c52aaa6b58feaa1a58f5a9d88a6fa9baefbda9abeef2a9a25ebea974f90ca9450e6ca93cbea0a8e00b25a8af0679a8307b8da811890b
  | 6, 17 => 0xbf093529bf0114adbef78abcbed8811abed692f9bea236b3be9f8492be677f8ebe5d09ffbe3faa1cbdfc5319bdfaae7bbde482a3bd998066bd684177bd20287ebd0d2cfcbccc2089bcb82261bc965eb8bc640ccdbc4c0229bb7e93f7baef0d8dbadb6f9fba4d68aaba181898b9ebd46cb9a07002b98878f9b8e1c3fcb8c09a81b8bf89eeb8bb1d8cb89cbcadb88f6bf2b88a95c6b8712ba2b85437f9b82a2d66b8286ba5b80a71d5b7d428e0b76f917db6df4b9ab6dd89e2b6d6d500b6d56a8bb6c6d4c5b6c54c0fb69533f7b690e62fb61a55e5b5f0be62b5be99f1b57c9e01b57adc49b53e376db4eed4b2b4e370a9b4ac7a14b476a6bfb4748d94b4724aae
  | 6, 18 => 0xc68c2875c671d5a8c657bacac6559e90c63adfc2c6396a7fc63493f0c5aa3ad5c598d3d3c5854a45c5824d6ac5644ee6c55a1f92c50cd385c4e968afc4bd01d4c4a7ee5ec49a47f6c47b5521c45c9427c4034cd6c3feac94c3e14e01c394f5b7c329394fc303f270c2ed6082c2d1719cc29bfefbc21db647c1fb9f78c1d92f79c1cfaa8cc1cce0dac17c7bfec175fdc1c16d33b7c16bc9edc14110b2c13ac633c118b3b1c116f1f9c101ba4ec0c53152c0c09abec0bef071c0a4d4bdc073dad0c05e0345c05b3132c04ea3f9c0433bacc03d848ac011bf63c004e44cbffd4df6bff9fabcbfcd1976bf99689bbf94ae4dbf67a6ecbf3ab18abf0e0bb8bf0d6f43
  | 6, 19 => 0xd1690170d0e47674d0b2de2ad0ae17ebd084432ed05dc5d2d0044ee5cff1a957cff088d9cf7e460ecf30958acf1bccceceeefcbecee91731cedbb03fced6d9b0ceb00d4ece3daad7ce1d5439cdc14d5ecd8c4f25cd5fdffdcd1ed8edcccebd1ccc823daecc14c776cbdfaa51cbc142decba69bcecba6055acb83e8b4cb4886e5cb2e60fdcb08d1e1caf02a97cac333e8ca4a10ecca1c9840c9d5535ec9ace7e6c999f352c97e0056c91f74fac90e22fcc8fa1eeac8f81facc8f3491dc8a23fbbc888f4cdc880025dc85d4f38c84ad798c84a408cc8460109c7ae84afc78ba872c75c9e4cc745b3e0c72c7746c72311b3c6e240bcc6d5942dc69e7125c691c30a
  | 6, 20 => 0xd8966b95d883c762d881a4ccd871c3fed81ca433d8108046d808787fd7f0d510d7e7aeb6d7b047e4d72cf850d71be6a7d7024a1fd6d25bc8d6b1bb22d6ad6a45d6893f67d683b78fd65d0086d6440ce0d606e91ed6057a6dd602128fd5ef881ad5d31d93d5cc0dd4d5afe01cd59ca082d568b773d55d37b0d54f992dd51a1eafd5122792d4ec02b3d4c2106bd4b4c48fd4b0696dd494355cd48f5ecdd485b136d4790524d45d1269d459ef53d4581103d454e22cd443c65fd41811ead3ca6918d3937705d35216f6d33cfad2d317eaeed3094c4fd300ed80d2a86ca9d2a393dcd289a909d2502e8fd24299dcd22cf58ed22708d9d1a3798cd19a6c09d18ace25
  | 6, 21 => 0xe135b522e09f6354e091195fe05ac0dddff08f5cdfe30ab0dfceafb5dfccf98ddfc9d926dfc2dbd3dfb848bedfb34738df7e91acdf795fb5df723ddadf707c22df6f4c26df4fa328df33d746df143de3df0656dbde92c790de840743de6fc52ade435dc6de2e8696de180ecaddd2f7ceddc5ebefddb46de8dd37448ddd2858bfdd0563fedcfbe3c4dceac13fdce5d9b9dcc80b3bdcc334acdc461032dc4139a3dc0fe5bddbb468e2dba26987db982ab3db973c07db90bee5db7950efdb6e467edb07c0eedaec4641dac84ddfdac09531daa3f418da52be1ada203ecdda1d5183da078fffd9d7ea41d9d313b2d9bb4c3ad978820dd9781b5fd8cadf37d89b3b3d
  | 6, 22 => 0xec6b18efec41c299ec02d329ebf51ee6ebd43fd7ebb26d4cebb17d13eba196f5eb9cc066eb7e8e9ceb4889e1eb361f4beae33aefeadf1500ead5ef13eac8395dea719ec8ea48409dea0025f7e9b3cec3e956db8fe8f82490e8d62dece8bfa89ae86ea8fde8200fe9e81a287ce80c523be7b6114de778ff23e6e27ef6e6c6b0b6e66646b6e5f45f5ae5cdca2fe5cd5adfe5520ea9e54deb55e52190e2e5102742e50ee213e4bdde74e4abb3dae48cc21be45355bde3f25dfce3a77b58e38fb40be3609bcfe3374a6fe2f6bc8be2dfdcd3e2d4445de2cb21e3e2ace56de2a36832e296daf9e2352eabe2200648e1a27677e182e88ae1554ebee14c3756e13be9d2
  | 6, 23 => 0xf780e6d5f775f35df71429d6f70d464ef6fa3c53f6a54969f63469b4f5fb4b79f570e60af5691d03f55e3373f527aff2f52535d6f4f3b27af49f2e25f468390df439394ef3a63230f3a23a64f398f932f3387e0ff3292da9f322e73cf309f396f2edbf85f2e8e8f6f2b8d6b8f2afd637f295616cf2628738f23fb0b9f223f341f1dfb643f1bdb5b0f1b1e969f19e6462f16cf58ff1532f09f1098be0f0f8444ef0bc8370f0ac966ef0a6558df096fe59f042964eef4f8fbfef161545ef0964d0eef9715feed7433fee8edf04ee4d4343edaa5d2aed8f562eed6ebfd1ed640c76ed57a283ed386197ed369c59ed2a9f76ecf15305eceec67becc45cd5ecaf8985
  | 6, 24 => 0xffe05e8cffaed8e7ff994231ff8168a2ff753840ff72cc23ff13f26afe8d4fd5fe32bd06fe1b3574fde3df3afdd207b7fdc187effda1cc95fd6dc80cfd5502abfd10c0dcfd01abfffcd1e059fcc6e7fdfca47da8fca1b134fc9147a8fc8f0d8dfc8f05a7fc8bdfccfc80537efc7e83d4fbe52acffbda2499fba34d54fba20aa8fb9b7058fb513026fb22832cfb051340faf585eefac9d792fa69be8bfa4cc9e4f9fcd657f9fbf3b0f996c049f97b2db3f945d06af9447333f92eb148f91109e8f9010757f8f7c24bf8d91680f8d5cc73f868503df840a0b2f8128da9f80e31a0f7ec0a54f7e36a6bf7ceb243f7ba5bf8f781eefe
  | 7, 0 => 0x277fe5282654ccfc264b9d4424bd8a78249d6108245bffc0240767322329e7052313ceb722e7d85c21c69581213b3388207b194c1fdf87c21f67255c1e0163cd1dfc70dc1c69f4651c2d5a561c2883c71bd9d9201afd6b9b1af627c21a901e091a7060ed1a4c688b17fbc88f1589951914ecd21f148863f313a139f0134e83c4128d66fb1036f8d60fc692210fb6f6d10f0260ba0eb3e30d0e72666b0e6d31dd0e310d2b0e1c23b80deeed580bbf8ee70bbb60490b865eda0a79df86093102920921fd800911589f090c821007e169e4074316e906b4a15706a72c5f0564f2f40458878d03876782030c6ee30259b6e901dfea1001c0a8d100c68e6800591830
  | 7, 1 => 0x4cdd78354c2c264e4c0bcfb04b7aca9c4b3751b44abbda994ab5f99c4ab1230d4a70b92549ce25c849860ae14961f8a148534c1b480b13b746fc9e73467770444638bc0344c40fa444a51890444636414370c8e142ab7d4b42940182423859804183712e4117d9d840d654c540d17e36407f287e403a9e373fa6660a3f6479383e9b48293e7591563e70bac73d5622633d45a29b3cfbeaba3c8ad7983c55fb053aa69dd8396d0f6e38c9eb1637b9a1d8378eeb7936b7c3eb36af15f8364a4db334c550773483af6e344b04db33dd8ea331a80ded309839682dd9fd012d2ec19c2d0d6d362c72e1272c4877812b7939922b5e33742b11d46e29dfe9032784bbb7
  | 7, 2 => 0x721fbe9c71f4eae170baf5a57023c50b6ded187e6decaa006d7f33c86b848a006b26dd0e6b1f38d56aa2178c6a303e1069e39a5d6993399b69703202696d0a136902bbca68cd907767920e0d672497d5670c46a46658f81964d0fa6d64a556906486d20264195bca640d73a763526a75634d93e66319122062fea2b962227bba61f7de6b61acb03861a4e52960ad68996091e3a9608556705f90f1ee5f7164015f4421ba5d6d0d235d31e4305cf4d2525cc46df85b25c0045a1cbe715935bcbc58f1d00356d22bfd55a04673540a89c653f5649553f08e0653de039153c2227e539d138e5282505550b6e6735096e820505612b1501b71054f79499c4d507cb8
  | 7, 3 => 0xa3f909bba3954a7ca332f468a25b8bc3a01711039e99734f9c1bdd469b069df19a3388ce9a1964e499e6bcf199c27078997946b999132926990e529797e33a6b961dd61195d5251395b710d094b9ce78949eeb8493d8ecdb92e607d592cc13e392c3305092590b0991e1053f91df438790cdb0d0907948c5904e97f28e347da18da572488be91fc38bc0cecc8a001e738978c2fe8902944a8816384d87ecc3c4868989578616d1628420fad983863a6281729c498114018c80ae66f5805168947e247a307bd9fea57bb003667b68356a7a28e3a87a0369e279bb6d7078cfe2db775d86a7757f62b275706a757493c4e0748c7dac7357987a734caeea727426a7
  | 7, 4 => 0xcfdefb5dcfacbd5fceac30c8ce1d5439cdef792acdeaa29bcdb1a519cd442ee1cb321019caab03fbca6f9eefca1aedeac84a408cc83e44ebc75f5362c62d9bbfc5dd817cc59e75ecc5700b44c56b0a9bc3c051f7c308c8ffc303f270c1a9de74c0b515ecbf94ae4dbf8fd7bebd59f062bd4cc0b8bc5f363ebc4a4808bb2aee5abad0695abacb92cbb9e1b98ab9a07a9fb960281ab7fd9d69b735e428b3e83135b2ef4dd7b1857134b1596aedb03a8f68b038cdb0aeecabddadb9122bad958a07ad6b8212ace314b5acde3e26ac759e7dac70c7eeabc163c1abb325faab45afc2aa1a58f5a7d41196a744ebc3a66fc276a576a76fa566c7cea4a5e337a3ff4a9c
  | 7, 5 => 0xfc611265fc4496c0fb854e1dfb04c917fb02aea3f9f883e7f9248aaef91910bef87a1212f6194ea3f61500dbf5abd86bf4ca8aaaf33df63bf31a83f6f2563945f1dd6eadf1252440f0dc2aa3efa8af33ef6113a7eec460d1ed2719abecf6a2d9ec490353ec442cc4eaba5a9beab7ce76eab2f7e7e987dfbbe8c92918e88e5102e7fdc9d6e59d0667e411d904e3671ea8e233b50fe194fb80df287904de07883cdd36efa1dc3084fbdb9ef9bedb5d54bbdaf47542d929f383d9251cf4d88f1b14d7fa04c8d7d38b32d7bb76b2d7735298d6e04b7ad6dc53aed6572792d579ca03d50c53cbd48aa8d2d3d117a3d2dbdfc6d2982310d21de9c2d0c36bd4d01a3397
  | 7, 6 => 0xff8168a2ff7f26a1fd804ef7fd637212fd61eb87fd1d9b12
  | 8, 0 => 0xe4fac21bdf9b2bafdd329d31bc640ccdbc5f363ebb341e12a967b50989a9dbc07d6da21878f12a1a771306257407ca1a6cb2dc48638b81de4638bc0343cbfcf3104786800f0260ba
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4800c4080035091104c0000001a020900000003240620200000608804040014450028c0000001a204102000d504841300000004881c4000005412104c00000019201101000d11000230200000000000000010010038c0800001a201101254d0048414000a92a090828000000010028810006a10205180054d5048414006a92009082801952101221500000649a040980351501040a40000000000000069454041039000000000000000800d42040630000000488044040031504324c0b2842824422000000014402202
  | 1 => 0x801924040054041038c00000000407101000000000000600000681024000020406038c0000000040710000000314c9202001282081c6000021441210c00000008220101000d41040a300001aa4888260000000c9100808000000403101000852100e3000002a0301460000000d010481000002086090100000104c8200001a04808260000000c93008080000080011010000004840202000000800c4040000011018810000000c071000001120406300000002080c4080000012104810000020864901000d524006300
  | 2 => 0x2099240400000c5100808000b082051800000004406202000040301c60000000000184100008982031800014834441300000002800440400000c9038800004802420980000162404130000000840824080000012324808002080c05180000d124041300002a22081460000000c4028800000000c071010009134041300000006498a4040000041028810004a08203180000060280e300000004880c40400000000000100000000000010000021002204000004888240800000901048100062920209800000000806204
  | 3 => 0x2001c4040000085210810004a8820718000000320062000028a64908600000005002881000001826410000000404c9202000040501c6000020406028c00000001403102000001440a204000822881460000000c9028810000019007100000410280e3000010a480826000025412104c00000019207101000001040e20000000629884040000000000014006a88205180001452040630000000090824000021481210c0000001226210100000324c8200000000801c4040000006038810000a920031800000024406204
  | 4 => 0x1a8829026000000041210810000018801101000003240a2000010a420046000000109304800006a0a20518000000000061020002c2081c6000000105324808004212003180000510180a30000000600044040025441028c00000008260101000002040a20400000001082080000011038800006882420980000912404130000000620044000014402028c0000429a020980000000180a204000000800c408002040a038c00000001407102000002140220400000010144080034012104c000064a1060980000000280e200
  | 5 => 0x6080c40000000c501880800001a0409020000020406204000004200c40800000c1038800004a822031800000010406202002824201c6000050485210c00000010a20902000001040e204000000101c4080005406038c000000180031010000024006200000006008040400000c131080000488242098000141210063000000000004204000000002841000001a2031000000031402202002802881460000000c932081000001a042900000003400a200002a0208146000000041038808000100c05180000d410406300
  | 6 => 0x820301c60000000c531080000a29820318000000304022020010a0910860000000d120480000001a0209010000031006200001080910a60000000c10288000000092421020000000002104000006800c40000000c5310810000020a60900000003100e20000000091024000000085018810000008201101000d52040630000000648824040000085038810000020264900001412100a300001224800c60000000491208100000182031010000024041200000002098840000000c50388080028882051800000032002200
  | 7 => 0x6490840000000110188000000000070810000021002200000006480c4000000085028800000000020881000001040620000000001802040000085104800000012203100000003440a200000004081c400000004102880000000a205100000000080620000000821024000000085204800000000020081000000000a100000000918240000000c500880000001080710000000000c9102000004290840000000002044100000000208820000024441200000006890840000000850288100042a0242180001493040a300
  | 8 => 0x82182400000008402881000001924090000000048852000000062882400000000032440000001a220900000000000e10400000209924000000101314800000000004082000000440a20000000809084000000108314800000000024082000002100a2000000064882400000000030440800000000708000000000c9104000004080c4000000006028800000018a4210000000000851040000000008208000000030441000001a242900000000080a200000000919240000000d101880800000220510200000000c5102
  | 9 => 0x822000000000204400000018a4090000000000c810400000409084000000000008400000000062082000003140a200000008418240000000003144100000192011000000040485200000004200c40000000c93048000000000248820000031406200000000918a4000000000310400000010a071000000041481200000002000c4040000085018800000020864900000002040a200000000018820400000500288000000024421000000021402200000000018220000000000184000000000640800000010484200
  | 10 => 0x21040000000004288000000000c5100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x78082a060a0502612090180407088401e02070341802058281208038180a04018080200
  | 4, 1 => 0x7060081616
  | 5, 0 => 0x168b4582b0e070382a038a45228138984a071208c44211007c0e1e0e870361b0d0643017
  | 5, 1 => 0xf1007e07098f87a3c1d8e86a211c8e070371b0886a05038d06613168c86231180bc5c07
  | 5, 2 => 0x38c42a5202814a2500a8d49e13131389a4c258449435249208e472311488420290c8441
  | 5, 3 => 0x290a0c42829140c2602f8580e072f0148e5d2e16cb4072c81cb0572b01c0e2225154a853
  | 5, 4 => 0x1a918de35169b8da132d8906e6c351ac6829230b8d469250b8d00533998ca2b3218cc645
  | 5, 5 => 0x291e4be7836098944c088d46221299dcec16210a4ea253a0548a3e3987cce222d1c8e270
  | 5, 6 => 0x118cc67e28001088341204368023114945e3a1fcfc3e2a1f4847c0884484130a9ecf452
  | 5, 7 => 0x1119c263d211c0b06e1887470881ba1c0a6a1c218427e1910886071f86c5c3134a0d0a0e
  | 5, 8 => 0x1f8d4da8b170f9107d2980c84110896cee52098d114191314ca43f4492c3007441707e59
  | 5, 9 => 0x4aa5084932281c8a1a17058386d4919d22150f241008f132391a2523215184a191f88c1d
  | 5, 10 => 0x88942a054001cb01c440a8ca5e3a26026961181c427e191a80e074b8e070213b854bc96
  | 5, 11 => 0x4e01c38911a0c4266c258e00e1810a6c3813350fca63d0389c4e7e00000ce274d0b43099
  | 5, 12 => 0x509043c05460140e8c190c83a3f2ca808e9f038f40a9e109153a231a8d51042230888042
  | 5, 13 => 0x1f9084258538f8aa545312806032329506a4519b8a4052810944151c81c5015491ac381c
  | 5, 14 => 0x3b915580703aa0ae3d55aac364b0381d54a91f8fca626541004e274601c946b219a80a5d
  | 5, 15 => 0x1c11826420b01c38311fac962b0001146e3c57ab8386f02a8900ad380542a130394c4896
  | 5, 16 => 0x5c01d304b151088a07530f8a4375b9506ab65a92870a312a000e0713059684a192cc9e6a
  | 5, 17 => 0x1381c8e07260140e265f0ad7abc118e48407202a864bb190f00a3503ae894b9039a87829
  | 5, 18 => 0x591fd7018380c584b1589086a5a1a8dc800703abd5ec16008848bf228fc8426028d00653
  | 5, 19 => 0x2131c8c13230f86e20230558cc53c81c2c4617ad0947826b1046a8248fd7a1b000018642
  | 5, 20 => 0x3c2e86234518457c52268597a2b099f906656521444c96412132672c17164ab1c1c04483
  | 5, 21 => 0xa88369b4fe7f0c0e40e22670a910830180cdccd3f148a4524b8dd981d49a4d9605
  | 5, 22 => 0x41b448e076809836613601c8c2221280a063182a4ce000a8542a971da287a07269359e80
  | 5, 23 => 0x23120dcd6038fc0a30583540e962589da82902a500e823d160420569b155e392501da4a7
  | 5, 24 => 0x24089b2ab5f079181d1e8f496b2039c00a030181cdc130399c6e131001db0d7098f464a3
  | 5, 25 => 0x588c5684803908c8131381c42b957854fedd1c371b693228d1b4130d844225a230e0562d
  | 5, 26 => 0x2c0c80ae233a90d8e10db65b2a336a5dc0162592cfe074b118d45a0281484df25b789405
  | 5, 27 => 0x3f
  | 6, 0 => 0x758d40e7a1cba83ae929149d0d418b9c0eaa131180acb03b94f0e625394b4e403b8c7a67
  | 6, 1 => 0x7b1280e80403a1eaf47991978f25f84de29855bc1daef211f976ee622ac263976aa88aec
  | 6, 2 => 0x7331130150a815d04522b9426f17cbe5f67e7d114d8f96a21106f8132adeeab7bb95acd4
  | 6, 3 => 0x72aac27007381d1098622a9e301353f9cb0062115e4ed18871fe4376aac0efe72bf554fc
  | 6, 4 => 0x72c1a0a4582311880522914446c16bfa065a6b3c88a987bbddea057f16839020eb11daf2
  | 6, 5 => 0x22b940ee547bc1fafd028140b0a23101e0458499dfceb843c9e4aa1cc1e00ed442ad5700
  | 6, 6 => 0x26915da7e55bf48d0f22bf4530e2d4284a457b04c8d0d7439a190882428450b0e918ce25
  | 6, 7 => 0x54875eef7230144a4633b5154ab89bfdccc44c44956454796a091122c2220075f2a8d8d1
  | 6, 8 => 0x7e9aa2ced792c1da7e03c50ce8f02c5601007ebf51f144c19d1045361188ce57ab911ed4
  | 6, 9 => 0x799140ee509b51d5184c01d56671cb522e98443dcb46c47915eafc0284c8afe7c3948c45
  | 6, 10 => 0x8404cb51773bf5fa4580401e5088d3f43a46351b0847f729b08a8003915ce4d6a3110119
  | 6, 11 => 0x5591556258f47638452291a2a468d969fafe03bb5da880abb5ce07620748cc44c04d30fe
  | 6, 12 => 0x3601dda1385016160590a6130d48b91553000e89cb5206d241ced68faacb40578c120607
  | 6, 13 => 0x7923dcafd4c26214057204c64e509bb40f0a55b6960c40e07022e62948a10454e3b44d1d
  | 6, 14 => 0x7433ddaed92c921b0a853f5fa131ac340f085581cb5231cc5c0a467f33557128a0944a13
  | 6, 15 => 0x95352084623119d0e56223e32464c116524622ca130ab7e9680a984c49c972612bb55498
  | 6, 16 => 0x86c7d88f676bb650c48a2aa0080128164cf303bca09041112d545a719142642231199240
  | 6, 17 => 0x621b1440755aac4a132d261305a09bc1fce802bdde46c958160100802c10111940c5daed
  | 6, 18 => 0x363d236e84c115cb2c0281d008085014cec471bf9e90e03a608ced7433dd0fd781686207
  | 6, 19 => 0x73aad572d7f3a154e57323de4057e351c845621a88c67803bdef0e871188c6c623ec2625
  | 6, 20 => 0x76bb5ce0797c280e4022cb954007eb95f6b51e8f4940578b940e4612b69d05a1284e1c45
  | 6, 21 => 0x743a154ed999689a075591501328926130f71caae62da03c824e07353a260465540154f7
  | 6, 22 => 0x552a426f97c3c95507552a80ee672a600b2112a61001355aae14aa11b71ca4033aa8af26
  | 6, 23 => 0x22cd1ce7e7f3c8cf11223f560e6621188caa03c3a1c1311ba5da40933ed891902c29565a
  | 6, 24 => 0x74b98b41302cd4d4ab78075883f8743954f97ea61d0fe5501552f21a9146ab876b3d1eed
  | 6, 25 => 0x9504c26e51423c3af0038166ce502ba4a40502aad561d7f3c1b4f2232ad56ab553a1d0e8
  | 6, 26 => 0x93c35da4502c80525a7f04d882529200623103a3e56b0804284e253020df4e755055568f
  | 6, 27 => 0x864b8cefd78aa9ca4612b950130292ad5407822acb4e58d9a88a4609b11f0fe5542dca83
  | 6, 28 => 0x8eb102a05403b5da2655c9609194c429fc8f33875fa057c0f4721c2291556eb7cbe5f025
  | 6, 29 => 0x7eaa900151284c0a986a4c9313776bb65a6722969d0356719d10a9769691ee54e01e0839
  | 6, 30 => 0xec38d8e79c2a4265e55aad567f8cca40ee722bdd569c2693530e50eaae5f0b12a0266fd
  | 6, 31 => 0x2d1b2168f10915ce4a7eb140e6c419b1610a03c408af422c4d54989ba3c845a842a93136
  | 6, 32 => 0x4740e2185aa9d0ab03c0156c485352305a6245210452d4640ee584075e00703bd8d539
  | 6, 33 => 0x852ad57207f351d1267591622057923cb4f32d431e00525ba5a8fe72a0de45a232ad390a
  | 6, 34 => 0x3a02321f7b81c8ce822c35f00774168632503c3608f05fcb4cf002d401dae58c2adca5a
  | 6, 35 => 0x7689d311d89969ef0a7f8d632e47ab52668f76815f4742296a08f355119d0c4823a1f098
  | 6, 36 => 0x233100a802d482172d7416a104578b9485114c3f5e61302be4b504984661c45851b1da80
  | 6, 37 => 0x7bb96712c0eba1d06762469552e2101ddaf29b9b2071c6a11a004a82ce9da672316a0e05
  | 6, 38 => 0x54844d8057abc930392291956983540200e77901de04b4012cd45a22a59892403a023314
  | 6, 39 => 0x2304da8fd74aa9d1201f8e5301d55351f2f99e389545a5501dcce50e3a1310e2d4ee28fd
  | 6, 40 => 0x232615515723a1d11302bcd56464781630f088015caf98249a50ed62115cf100e94a4c1c
  | 6, 41 => 0x953b43a0702bb5da9e7cc980ae5232c188bf8a3a236134c4d53098233dc4ae41cc61d042
  | 6, 42 => 0x2855fd354c26201008cbb48c070281c731802b5072e4228c444ed02bb5da4502cc99e13
  | 6, 43 => 0x9c011ef409ba9d0057448e10ed442add05a93bd1d06785311eb1722c9c650e55116513c
  | 6, 44 => 0x7881e5e2680461304a73bdc8c13723108cfc5581c0ad4872fc849894014849879396143d
  | 6, 45 => 0x2e2aa7904214b606f97cb5a3e07252aa4e0573310b4e8353942698743bd54fe362ade45a
  | 6, 46 => 0x9b69300503ccc8a077caa0b46c1eb108a8f7b4f40e45723b49a2203bc9fc1b03cd5e007
  | 6, 47 => 0x743a1cc6a234a18813232aa70aa89ce5528022bc8d8e677b1236e4743a156e67eb91e4f0
  | 6, 48 => 0x33a6a4c222d4900a002281c8c6c233f588d476aac8cfd1a84e32e54c310ce1308915caaa
  | 6, 49 => 0x39729150045213cddaab72a3de1049499d5500133c2124573bb4cec4833f5d025
  | 7, 0 => 0x991a849809cfe46469d11645404c48a110d8d2ad5722a0352834003919d94091cfdd93e
  | 7, 1 => 0x76d091e4622d05a8e5a11188c458050681419104dfafd22c368323234361d1a86d0a1122
  | 7, 2 => 0x91261312276435552209ce88d409d2a88ae622ce93045913e646d49fc6a44ec0291a44ed
  | 7, 3 => 0x231188c469f50a1d0e741168046a104c8b3f86c35ca132304dda4572cfc8a457691a470d
  | 7, 4 => 0x72bb2466a2284c8b3f7611955227304e34057601e34aa229148b1a731aa353ea0d09d046
  | 7, 5 => 0x5591a8446a03b27d409fb940a469d4fdd9239f119d93e764027f3e764fa46f97caadcb41
  | 7, 6 => 0x22d04b41372c348b3fa0c6a82455591a00e54c4fe75424c1188a059fcfc8d3e2d11a813f
  | 7, 7 => 0x233f5f3229d500265a9f919d86a9f402011a9181e7f23764fcb445233b08a5a9faadd142
  | 7, 8 => 0x22916353f2d2ae82fd871151e452d3b6814173261304522c89d93e2d4fe44459d4882645
  | 7, 9 => 0x22cf91eaa22915d93e0391a452255115d93f4c4888a05913a1d11a911148a4691cea3446
  | 7, 10 => 0x232aa853fa1506853f8681e7e45231148a459fa3e44457643556ec9f11a1b3aa043a74ec
  | 7, 11 => 0x9f9164646764fdd91a91bb2453e7691a1046231188b22232aa111a22915f2ab55c8a4542
  | 7, 12 => 0x1d8ec22c8c8a46
  | 8, 0 => 0x2613099148a130991426130984c8c46231142613
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 8 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 3 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 4 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 5 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 6 => checkCutEntry dom_42 roots_42 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 448 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split z5_336 (range_split z5_352 z5_368)) (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)))))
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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 604 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 592 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 604 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))))))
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
private theorem z7_160 : ∀ i, 160 ≤ i → i < 165 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 160 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 165 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 15 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 10 := S_59.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 9, 13)] (by decide +kernel) (by decide +kernel) low_59

def target (x : Fin 6 → Bool) : Bool := (13528738237807009553 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [13, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_129358__k11_aux

theorem PEqualNP.Outside.V_meta_129358__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13528738237807009553 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13528738237807009553 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129358__k11_aux.upper, PEqualNP.Outside.V_meta_129358__k11_aux.lower⟩

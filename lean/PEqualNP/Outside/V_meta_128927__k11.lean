import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128927__k11_aux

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

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x202a2a20202a2a20202a2a20202a2a20202a2a20202a2a20202a2a20202a2a2
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xcc22cc22aa22aa22cc22cc22aa22aa22cc22cc22aa22aa22cc22cc22aa22aa22
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xf0aaf0aaaaaaaaaaf0aaf0aaaaaaaaaaf0aaf0aaaaaaaaaaf0aaf0aaaaaaaaaa
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xa02aaa20a02aaa20a02aaa20a02aaa20a02aaa20a02aaa20a02aaa20a02aaa2
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfca2fca2aaa2aaa2fca2fca2aaa2aaa2fca2fca2aaa2aaa2fca2fca2aaa2aaa2
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaf0aa0a0aaaaa000af0aa0a0aaaaa000af0aa0a0aaaaa000af0aa0a0aaaaa
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xc00fc00000000000c00fc00000000000c00fc00000000000c00fc0000000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xc02fca20a02aaa20c02fca20a02aaa20c02fca20a02aaa20c02fca20a02aaa2
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (3, 7), (4, 5), (21, 5), (6, 7), (23, 7), (16, 17), (19, 17), (21, 17)]
def r1sG : List Nat := [0, 3, 3, 4, 21, 6, 23, 16, 19, 21]
def r2sG : List Nat := [1, 1, 7, 5, 5, 7, 7, 17, 17, 17]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd86d7213d3bc31eccb05f362c57cd5f7b98739f5a7c90e058a1670c087f6a35c5f451fac435130c2
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000fff0000550055f00000f000f0cc00ccaa00aa0000ff
  | 0, 1 => 0xa000a0aa0000fc00fc880088330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x621c4321b46a31463194632146318462174632543421432104
  | 5, 0, 0 => 0x63214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x61fd02a6509e166d582f
  | 0, 1 => 0x250d437e51a99
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe0f80000001f064ffc7f
  | 0, 1 => 0x7ce007c1939b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (3, 11), (8, 9), (41, 9), (10, 11), (10, 42), (32, 33), (35, 33), (41, 33), (34, 42), (35, 43), (40, 42), (41, 43)]
def r1sG : List Nat := [0, 3, 3, 8, 41, 10, 10, 32, 35, 41, 34, 35, 40, 41]
def r2sG : List Nat := [1, 1, 11, 9, 9, 11, 42, 33, 33, 33, 42, 43, 42, 43]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [38633818095873]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 1
  | 4 => 39
  | 5 => 22
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf61a3afc
  | 4, 0 => 0xf1fce97ce70f7961da9e8edbd74b50a8d5cfd886d27c8c12d0ea6063c01780ecbda03d2abcf1f9c5bc5bab33bc0e117bbbba077aba27dbcba940a056a8ff6ce3a25de86fa239009b8d8199878b9b63d785868af37f92c8017da013c7751fc4b173b6a3166b3b80c8668ef89e575ad51c5655956755749f6c4d45e4874b5faed74144b9063f6517e23869959f36835fef3384dd6c2071c0ae12b84112
  | 5, 0 => 0xf14aad25de0dcf38c26cf6d0bda03d2abc0e117bbaa424b4b9e75b0cb4f5a5f5b1a546b7a82f04c78d81998788bebc24859934fd7b039cff54429f0f4f517d914d45e4874c77250b3869959f36835fef1ecaff54126ce0d7
  | 6, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000c0c00000808f0000000f00f000000000030300000303f0000000800c0c00000c0ca0a00000a0a
  | 0, 1 => 0xf00000f0fe0000000e00f0f0000000f5050000050500000000f0f00000000f0000f0000000ff0000000a00
  | 0, 2 => 0xf0c00000f0cc0000000c00e0e00000e0e80800000808e0e00000a0af0000000c00f0f00000a0aa0a00000000
  | 0, 3 => 0xf0f00000f00f0a00000f0aa0000000a00f0f00000c0cc0c00000000f0a00000000c0800000c08f0a00000a0a
  | 0, 4 => 0xf0f00000808e0e00000000f0c00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x1c54c141d20404445050414100f434504041ce040434100941c504c41c130941400cb414100a41c504041c100941c804041c518041440034
  | 4, 0, 1 => 0x7c404041c5003410101d41de05d414100b41c00c9404024b47056c04685040414404c41c56404144040410100941d814141d758041c55544
  | 4, 0, 2 => 0x101580488504046051014161040480504041c5303414130b4
  | 5, 0, 0 => 0x707141014714100351c504031471410105005101011f1c504051c5040754714100b51c5040254715504050071413107144040500714101001c1009444714101475c50405
  | 5, 0, 1 => 0x1de14101471416c051c504051401c500340050402d071415805
  | 6, 0, 0 => 0x1c50404
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe40d06c9e3210ca67210359ab16
  | 0, 1 => 0x37be270fe5d4e901bc068361f210
  | 0, 2 => 0xfdf8060bdd8906bc5b270fe5ab10
  | 0, 3 => 0xffe3b7e8843ff63403b10259bb16
  | 0, 4 => 0x3f96bc43f10
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff03c64f1f3c400e6fc64f192bbf
  | 0, 1 => 0xeffc7cff0d44000fc03c0e0fc7c
  | 0, 2 => 0xf1f3c64fffe824ffffc64fffeb80
  | 0, 3 => 0xfff3fffa0f3fe4f103fc0f193fff
  | 0, 4 => 0x3fe4ff03c40
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 39 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 39 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 7 := by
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

theorem low_43 : Lower dom_43 roots_43 goal_43 7 := S_43.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 1), (4, 5), (8, 9), (41, 9), (12, 13), (12, 44), (32, 33), (41, 33), (36, 37), (36, 44), (40, 44), (41, 45)]
def r1sG : List Nat := [0, 4, 8, 41, 12, 12, 32, 41, 36, 36, 40, 41]
def r2sG : List Nat := [1, 5, 9, 9, 13, 44, 33, 33, 37, 44, 44, 45]
def mpG : Nat := 0xfff
def pool6G : List Nat := [45256758329601]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x48aabf4d
  | 4, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333300000000cc000000cc0330000000000c0c00000c0c222200002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc8cbcc88332888
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe0e3ce20f329df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_45 == dom_45) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 5 := S_45.noCircuit

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00, 3, 11)] (by decide +kernel) (by decide +kernel) low_23

theorem low_47 : Lower dom_47 roots_47 goal_47 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0, 3, 7)] (by decide +kernel) (by decide +kernel) low_43

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 1), (4, 5), (21, 5), (8, 9), (41, 9), (12, 13), (12, 44), (29, 13), (16, 17), (21, 17), (24, 25), (29, 25), (57, 25), (32, 33), (41, 33), (36, 37), (36, 44), (53, 37), (40, 44), (41, 45), (60, 44), (61, 45), (48, 49), (53, 49), (57, 49)]
def r1sG : List Nat := [0, 4, 21, 8, 41, 12, 12, 29, 16, 21, 24, 29, 57, 32, 41, 36, 36, 53, 40, 41, 60, 61, 48, 53, 57]
def r2sG : List Nat := [1, 5, 5, 9, 9, 13, 44, 13, 17, 17, 25, 25, 25, 33, 33, 37, 44, 37, 44, 45, 44, 45, 49, 49, 49]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 45
  | 5 => 64
  | 6 => 22
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfb0bff6af8b264f4e8388615e7b564bde629893ee3cfeec8dae661ebd7c32f91d2d2ee91c5cc8a39adfb103bad129bd7ac194516a21fa38d8c25b8fb8c0877828aee02d672b5e5bb6f3e7fe069f8b8916949163667a98e066640d41765b4c0b85ef3bc5f59c3d39650d24a8c502e6d574e93727b4c006af8417083c840e470693f16e9523e8ad5f33d4cc5803b9e3bfb2e19e91b2d8dd5bc2d01565920d77642192f8f8c14fe8c030b7cfae50af9d98d086a3267
  | 5, 0 => 0xf71871dff68c5e80f4bed769f432c40aed7be3bfeb57d06fe7b564bde3c1d732e335c3d3dde23b6ad2d2ee91c2e5146ec08b79f8af8e79c1af7648c1aeea35629eb4e6f49731bf229234e9358d6b1da8887adca883670f7a80a090ea7b7478507b69c6d27addb373672a002a6523efb0639ce92761c1332d5cc2323a524699ac49ca4845456c2c50452e90c54441741443e2c35c41e7d99e41b0659936f8dac6367fbd943505427434871b0930ead9672e19e91b2d8dd5bc2abb3c5b2aacc0ab28938e01270d52a321bc99d52022cc481bde044016d8fd21149baa76120450361034f2250fd6416d0f6bc1ad0f5945950ddb57af0d165e5a0cfc69740414b406
  | 6, 0 => 0xe3c1d732e335c3d3e054aec2c7ac3e4dc57e2f84c50133acc2be4c71c2a4578bb479dde1af8e79c1a323d1d6938a2981788d02857633680f6888f6dc672a002a653667d8390efd9136487f0130ead9671acbddc71944d73e
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc080c08080808083322332222222222c0c0c0c0c0c0c0c0033003333333333cccc0000cccc0003300330000000000c0c0c000c0c0c002222222222222222
  | 0, 1 => 0xc080c080c080c0832223222222222224444444444444444303030303030303cc44cc44444444470303000303000008800880000000003320332020202020
  | 0, 2 => 0xcc88000088880000000303000003030cccc0c0ccccc0c0f322000033220000c800c800000000030003000000000000000cccc0000cccf030000030300000
  | 0, 3 => 0x44004444444447330000033300000c8c8c8c8c8c8c8ca020202020202020ccc0ccc0c0c0c0c3330000030300000008800888888888b232000032320000
  | 0, 4 => 0xcc00cc00cc00cc03333303033333030cccccccc000000033303330333033308888888800000003333333333330000c0c0c0c000000003300330020002000
  | 0, 5 => 0xc800c800c800c8033223322332233228800880088008803030303020202020c000c000c000c003030303030300000cccccccccc00cc00000000033333333
  | 0, 6 => 0xcccccccc8888888b333330000000000cc00cc00cccccccf322332200000000cc00cc00c000c00333333332020202000cc00cc00cc00cf333330033330000
  | 0, 7 => 0x333333003333330000cc00cc00000003333222233332222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x9048040853514080311408540d409000c40c23c040c238540c214d40c200c40cb08540c228040c614940c814040c608740c614440c20404
  | 4, 0, 1 => 0xc5119478214040c275c419708540db185468214040c2159409814045c214040c534440c03044085016454214040c608c450214040d31404
  | 4, 0, 2 => 0x140111415000440c21c040c50044182151418215040db480454200c40c608540a140040e014040c215f40c234c4
  | 5, 0, 0 => 0x943bc501650ee16d59439ec01650c6085594392b01650e7a80596714059690c21405942140454308502859559c501660c21405942150014390214050c21408d620c21405
  | 5, 0, 1 => 0x943d450143d2714050c21402565140c5150c5031a16515003159439dd71430850045943cc501650c50045c839c501650c5031500308535000c200c4c03085014309d1405
  | 5, 0, 2 => 0xdb08501650c503950c6085016556700c59431a715780c214050c214071659e1400594308535650c200c50e708501430858405dc308501650e734c50f5140a1760e71405
  | 5, 0, 3 => 0x96714d45659c0311596715035659d000c50c21403543085480500314011250e714d59439c0314308500c50031821500085011400215001000c2140494314dc5650c03315
  | 6, 0, 0 => 0x94392714069439c502369439c214060000c214049439c500d69439c500c60259c501150259c5400597a0e714060039c214050250e714059780e714069439c501c60250c503159439c58406de50e71406
  | 6, 0, 1 => 0x250e714d50250e700c59439dd1406a650e714069439c502869660e71406
  | 7, 0, 0 => 0x250e71405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5905426f96a516715ccc3afeff90fc24f140416415c9aa5a94
  | 0, 1 => 0x5905726e96a50ab4ad74c7519befabdac82a1250a021be5a94
  | 0, 2 => 0xd90d42006018bfcff3bb21e849c28080c000001bc0f6b20a84
  | 0, 3 => 0x20d2b5ec87a1377b5eca20a84dfed7b6c86a11041509b21a84
  | 0, 4 => 0x9e2e7c7ce7f9bffe021bfdefed528087fffe516700013c5890
  | 0, 5 => 0x9c2c786f97bf250b120b38a841804702ce2a13fff9f0000fef
  | 0, 6 => 0xfffd4a7f9404278bfffbe50109e2c787ffea5187460ffe5f94
  | 0, 7 => 0x7f97ff1874001fa5f94
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fc0737fffffc7f01cdc2ffbfe00f800f401007a01c1eaffbf
  | 0, 1 => 0x1fc0737fffffc2a0081c07f191e80200f401005000003f80e6
  | 0, 2 => 0xe00f800fe039b80fe33c01f001e80200f401007fc1fe000000
  | 0, 3 => 0x7003fffffe2a80a61fc073000000385ff7fc01f00
  | 0, 4 => 0x1e8e7c7fe7f9bffc0803f9cfef570007fffd007f00803d00e0
  | 0, 5 => 0x1e8e7c7fffffc5039703f80e61e80700fe0103fff9f0001fbf
  | 0, 6 => 0xffffffff401007a3fffffe0401e80707ff839b85c60ffd1f40
  | 0, 7 => 0x7f47fe385c001eaffbf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 59 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 59 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 59 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 59 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
  | 4 => 9
  | 5 => 17
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfefa3e99f435edb8c2e5146ec08b79f8af8e79c1a1ad5b8b7001e01e4bdaa4740a254118
  | 5, 0 => 0xc3a5956ebfcd2f2fb379b7d4b1201d5ea9dddbcf8d96d47a788d02857633680f653667d859e07bb941cda71227f8acc525a9ce351ef1044d1168dbb505d65b6e0182928b
  | 6, 0 => 0xdda09adc6921a5eb66c80b75433ec291
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8c10000000c8100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x41955155
  | 6, 0 => 0x55
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 45 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 45 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 22 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 22 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(10, 42), (12, 44), (14, 46), (26, 58), (34, 42), (36, 44), (38, 46), (40, 42), (40, 44), (60, 44), (62, 46), (50, 58), (56, 58), (62, 58)]
def r1sG : List Nat := [10, 12, 14, 26, 34, 36, 38, 40, 40, 60, 62, 50, 56, 62]
def r2sG : List Nat := [42, 44, 46, 58, 42, 44, 46, 42, 44, 44, 46, 58, 58, 58]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [68437051845162]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xed3379f2
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000005500550055005500aaaa0000aaaa000154015400000000028282828282828284444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc378ff823780999ac5d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffe023fff1d9bcdd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (3, 7), (3, 11), (4, 5), (21, 5), (6, 7), (23, 7), (8, 9), (41, 9), (10, 11), (10, 42), (12, 13), (12, 44), (29, 13), (14, 15), (14, 46), (31, 15), (16, 17), (19, 17), (21, 17), (19, 27), (24, 25), (29, 25), (57, 25), (26, 27), (26, 58), (31, 27), (32, 33), (35, 33), (41, 33), (34, 42), (35, 39), (35, 43), (36, 37), (36, 44), (53, 37), (38, 39), (38, 46), (55, 39), (40, 42), (40, 44), (41, 43), (41, 45), (60, 44), (61, 45), (62, 46), (63, 47), (48, 49), (51, 49), (53, 49), (57, 49), (50, 58), (51, 59), (56, 58), (57, 59), (62, 58), (63, 59)]
def r1sG : List Nat := [0, 3, 3, 3, 4, 21, 6, 23, 8, 41, 10, 10, 12, 12, 29, 14, 14, 31, 16, 19, 21, 19, 24, 29, 57, 26, 26, 31, 32, 35, 41, 34, 35, 35, 36, 36, 53, 38, 38, 55, 40, 40, 41, 41, 60, 61, 62, 63, 48, 51, 53, 57, 50, 51, 56, 57, 62, 63]
def r2sG : List Nat := [1, 1, 7, 11, 5, 5, 7, 7, 9, 9, 11, 42, 13, 44, 13, 15, 46, 15, 17, 17, 17, 27, 25, 25, 25, 27, 58, 27, 33, 33, 33, 42, 39, 43, 37, 44, 37, 39, 46, 39, 42, 44, 43, 45, 44, 45, 46, 47, 49, 49, 49, 49, 58, 59, 58, 59, 58, 59]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [69540872519937]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 50
  | 6 => 1229
  | 7 => 1659
  | 8 => 431
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4accf72eb968abae776916be6f0273ee6e49601e58eb329e067d8c0d3d746a3d028060dcb9c29d2c96e7ee4c1b4bda3bf10cfc7bebbc47db0f052c6afe35483aec1503c9d4e9e6393630e4b8f8dabd58bca190f8516b66081e0f625816aa58a7f70ac407dfbc30d7aa1f0ee7856ede77131217165ea5bd159e287994f8cd8b24e85297b4562c2a03ca60ad9364ed476332ce0a521ebe0461dc8330e1d39eb8d19a6f3ee195e22e117716cc214eaf9e3124f6a360fa732cb08ba3c290540114604674300002c39c5
  | 6, 0 => 0xd48aeaa0d3a40d10d1eac480d0cbbba0d052be50cfb69ef0ce2d5bf0cd27ed40cbf84090cae29940c921fc10c7f6afc0c62855f0c35fc050bde2ca90b8d2f290b84b3900b78f2cf0b69d6800b55dd290b51386f0b2e4cce0a8bc5a20a7f4ee20a6414450a2080a909eb63be09b746fd0943dd24092aaa73092a7be108a7414a08811ef40801263f07b4c6d607a545fc07a0c7ba0787b5e7077a4967061663f40576c925054c2c5804d08f6604537067044c50f703d88c7403d201c103c8df8103b34bc00307b47902fae41702ce194101f700cc01b60b0f01a0645600c78cfd009d3f6b0070b0dc005988590040e00e0034d1b7001b1c23001ad81f0019a9c2
  | 6, 1 => 0x18f0cf6818e3578118da50a118a2a9a418319dc417eb03f117e9672d17db811e17daf72817a3e77c17a15a8b1787e55016ecdc2816b99ca316b7bd07168baaec1634bba215ad68ee152137ad1515303f1510404e14f68a2714b90e551459b93813df367813d2ec6513c88e2013a630fe135769551324e9aa13117ea012d5f097123931b21214c9b711faa36311ec358a11d0a10111c92e9811bacb91118451a5116b0f5e11315fb510fb743510e7a86710952ed11004aad30ffbfffe0f7fec460f2f26e20f1987e10f1699670efd143c0ef0d4a60ed9dbf00ed50ad10ec47eb90e54c2180de1bbc50ddc709a0d857c160d7902060d7363490d72662f0d59098c
  | 6, 2 => 0x27e3101e2760e5092736b9d02708119326d7cafc2675e93625e1c8c625b99fca2585cdeb2582335c2559ffe624e5027224d47ad724cb853724979b832461431a2433863323f5ee3523df970d238ec98923840dc823620fd722dbd68722bcb01f22649c5e223cdded216eb1d7216382342118bfac20c2b35620765c63206cba95202143c5201a669c1ff2102c1ff1e3f51f803f7e1f79086f1e5704281e1a4f5f1de18a6b1dca59811d6c783b1d4a39ee1d43744d1d1872821d11b6e41cec949b1ce17dde1c66caf31c534f441c23e8ea1c0316c31bfd38231be35a7d1b6f4f0c1b6e9d7c1b6871e31b1503341ae48fcf1ad68ad019fc575319d10b7b190badf1
  | 6, 3 => 0x345ad4273448b18633d3556c33c8d1bb33bf6f82339a466f339927ba3389ea2d3341024f333c467d3329850133261cf132fc7e7c32f3176432eb295e32eafe2c327ae4c032656fb132603d583209c3cc31be316231a2f1e23150cc17313b72c230ebba48306460fd30326ad73030855a2ff09e262f8c99692f63aa312f387eb52f16dd022ee557f12ea683b32e9e5bc72e61000b2e3e9ede2e30774c2deacdfe2d250fec2d1d743e2c7d839c2c1d54eb2be8ae892be333822b89bfb52b533c942b27ddef2ac8da2d2a9652ee2a76f85b2a5cb8c42a39884f29f9425f298c2afd2979221b296aa2a9291cef4a28b3f12d282d00c6280fc4af280fc0ca27f56889
  | 6, 4 => 0x3ef935f03ec1f4673eb2def13e9e606d3e8da0723e5c5f9c3e0f30ba3d6f811a3d0b18313ce2c1c13cc096733c7f2ad33c473e6b3c376c3d3c307b343c151c9b3bd2c6a83bc79e7a3b6c5d693b3a508c3b363f783b06cad23ae44e7f3ace6c9f3aa7dbfe3a73c5463a6f94293a3425e23a0db0ff396f02363940fc503920a1ed39149a7f390cc8e038e1fba538ce83ba38938049387b52bb3871643b38592378384c68063842b29638409345383ef5c937f871ec37d811aa375e4ff6373c03493723f062369f127c3670261b3654d61936419acf36309d61361433f735f2a6ae35ed677b35e26a0c35bd9f70356bfc8634e71b0e34cc15d934bd11df34949911
  | 6, 5 => 0x4ad7353c4ad6b8ce4accd0644ab78f4d4aadbeaf4a085c5049f1bf6949cc6f36494fc69649149a1f48e46cb248d3e51748c4bfff48afc1a5489a9d12487a798d484722234815f06f47f8aa5647ab0a85479893a047875c61471cc9e04701a2b446f62df346a905e64688cade466cddad46333c1a4600f82345fe515445c96b7b459f8c4c458505e84562475545206ceb450b83c444dd4b8b44d6ea3a44b5f23c44a6c72b44961f53442d79604418a12f441460eb43952d6a4357266d42d567a842410deb41db520441b22377414480e44101ea7040e165b940e0e81e40d55ffe40d3a2cd40410a5a402b56d23fbdb9f93f9c6ca33f9643383f27c13c3f2774f6
  | 6, 6 => 0x597a57ca590d640858b5dffd58a3698a5872a893586f010d58405f2d57f8662e57b0af5257907cce575f9eaf5738c8965716c69f56ac2a9f563cb1a055be1710552376a754e62d045446ba0354221e1d541d378553fb67d4537f0ed0533a93705321809252a0560952378dbf515ef71e513f3af951306bd251253c2f50e2f5a45034384b4fdc7c144f949d894f8929f54f673c1d4f4b324a4f49731b4ef2e5f44eeacd1e4ee4194c4eb45f814df8ac9f4df21b944ded23b94dccf00f4db646754d8e97e94d7b96584d7af3f24d7361964d67bd714d1ff2134cad02654caa9f0f4c73adc54c63df6d4c3fd8204c2bdac54c0f2eef4bef001a4bb57fd64b72927e
  | 6, 7 => 0x6768206966bf861a6662ed006653a89c6640782b6631e01665c41d7d65bc40d065b460a96543eb246440749a640a84c863e99c5763e1ccfa63d006b16350b78e63413494631e845a62de11fd62bb641e629e7c656286edd26221f75361f3680861e9f43161dd52b96159714261464e05611e80c960e51b1960d6993860d5a3826062430f604a24aa602fe5745fdf58de5fc708ba5fbedbaa5f8e164e5f5c80d45f3c4d2a5f2fcd0c5eff85895ea7463e5e9acdfc5e20bc935ded4f685dea9a3c5d4bf4a85d4066905ce1ffa45c0700345bf62e6c5bca9ea75bc8bb585b94e9e05afb1ded5abc58c35a49d8d55a3b12535a1e72bf59f67feb59f55185598cca01
  | 6, 8 => 0x73f067587366d937734bd574733c942572cdbfff72c57e8772ae08b57252af04723ff34271e7567471e07b3571cb974b71787cbc7140c3fa712f95347115bd0670c3e81470311ce3702b45056fe517b96fd7dae96fd46fe16efe35746e619e266deeac206dce3ec56dc83cce6d66488a6d5cca0a6d58bb746d20b6cc6d046f7d6d0329e96cb49e2f6c605d976c52fb556c3301a06be933226baad2c96b96c0266af3654f6ad999366abee8b26a6c47ed6a20dc896a1310cb69dee43469cc82ed694775d8693cb7676929058e68d6547a68be512068a6316b6893c1b368938c7168799f2c686fcfa06851353067d0eb4d67ae68de679cbe18678acce3677f730e
  | 6, 9 => 0x80a7c6db806bd1358058cdb980321a72802bf86e7fffdea37fae25547fa017a47f77b7a37ecd52bf7eb988177eb639627e7cd0457e2c8ae57e1db8c97dbd35567dbbc39f7d9c65087d5a15497d4c20257d3caded7d0cc8697cde90307cd063437ca77d377c9da9f37c983e247c7e2d7e7c686d067c204bf77bf6785d7bdf45617b40b9687b3832d67b1acca27aff20037abf278c7ab6d2f379e204b079d088d2796887ab78e38bfe78a44247786c39b4785b082d784097ae783b5991782c9b77781da88577a106a6779c93107720ead276f3d06476f1e7fb76b2f317768e701b763df7ef760b20f2755690b5754e121e74d433ae7477ac377452eaad73fef701
  | 6, 10 => 0x8d78dee78d42e7fa8d3c39ef8d1c6ef58c5455898c067dd08bfcac798b8f78908afece998abef05a8a0fddaa89e6c53289d05b23898d05a0898984eb8980353e893ca7da891e12278916016188f3d6cd88aaa630888a45368877c3158830a474882f52c48825b57d87632950874ab7c087347efa868658128614afbf85ab35748572acb68542b6be8534d0798507de0284fe568d84e2da5b84d6037884ab01cb8461ad4f8446379f8443baf484080fe883f894528393586c838d808e837e2b93837725b183661297835beb14833e8868833bb76a82548703824e59c182027b8d81ea047c81e51e22817f4afb817a60d08178f5c38139c9a98137be6980ec7e9f
  | 6, 11 => 0x98d8d5e498789285984e7fbf983f759b97efd198973111b196deb9fb9698851896806fa9966bcbc0965c2cb79610495196053d6d95e46b6a95ca4c439591b830955f2d1795466c8e94c75a8794c70bf2947b8c7a9460cbf3940a026493e481f99357cffb9340fcd59302532d92fd9fb492865cca9280735a925e065a92567b4691db2e5091d2208891b9d70791b6df8091ad8c22917f83fe916c760a9120210c9108504590672e7e904c3d148fb671978faf6a7b8faed73a8f962a668f7d3f358f76f2408f346e288f2c92718f01c5668ec156718eb839138ea9fbf28e9be6868e9500848e8fdf188e8f081c8e3247668e2046c98e13f7218e0d070e8dd46811
  | 6, 12 => 0xa827425ca8053aa9a70b9316a6e94d73a6bbc524a6a389e9a683fe8fa5e48862a5da4240a589e809a567fc8ea5564fb6a5046e8ea4e0cea4a3f9f809a3b8f4e8a3aa8a42a373f138a3548f93a3535a3aa2c29491a25e6beea2372056a214c619a1d9e057a18a7388a1776605a102e467a0d7f350a067d746a05279d5a02bab93a021622aa0107c23a00b9a5f9f5d386a9ebc5f909eb63d339eb398a49e5fb14b9e4f29b09db8a1379d9609859d70b2ea9d5f2b019d13f6189d10fc139d0072b59cb770629c81fb169c6de5c29c1a15d69be2edab9bd15dfa9b88dbb69b6f6d719b5e876a9ac3ed139aaf59b39a6688a69a5b59039a57336399bd0b2a993424ac
  | 6, 13 => 0xb4e178b0b48a2e68b435466ab4228ad7b3f15b4ab3c8a5efb3c41c7cb3b45479b3995386b385accdb38530adb32bfcb1b2fbe44eb2fa9d0cb2eb5cb3b2bbab29b2a91a8cb29ee532b27fcfc3b22ce3d9b22aea37b20da82eb20c714eb1f2c0d4b1eda385b18b9460b115704fb0e98602b0819fd5afef32a0afa8b404af67fceaaf42ab37af2e986caefad447aeea7d7dae4cf411ae2bd887ae2b787cae29191eae0f20a9adf4acefadd40795adc3eca8ad8c6fe0ad7f9f7ead59d44aad40cc1bacbc53a5ac463922ac251fbdac075bc6abedd6b6ab6a48fcab581427ab2f5f8faafed93eaaf85fbaaa8c36f9aa5dabada95f4e08a9211976a9032beca85c7efb
  | 6, 14 => 0xc0d09214c06e26c4c0456a9abfe78c86bfc330e9bfafed3cbf676917bf3b6f72bf2f4170bef84307be53a909be519913be442c7abe319435be217604be1fb40bbdcb0f14bdadc90bbd3387afbcb5ee88bc4de9ffbc4c1ab8bc4b4ec5bc48b084bc449ad0bc160f84bbbbbcc4bb9cd81abb50dab7bb390de7bb2eb139babf2fbdba897ab9ba492b80ba4015f4ba0f5725ba0dca7bba04a7adb9cc5cb5b9bbb933b9a50e93b9707a85b95e9757b8eac0d8b876ec42b841e606b810243bb792a617b783c4a0b7536e97b6acc94fb69f983eb67741ceb640a7e6b626a68bb612a53db5da9890b5ab2a0db59b7abbb591dd9fb58c9f91b5424d53b4f8768cb4ec9014
  | 6, 15 => 0xd2edcc16d2670bf4d244b3f0d2402906d1abedc4d12f78e9d129373cd0bc9dfad0b3776fd0a7aaddd0a43e8dd057efc7cfeeae5dcf82a2becf5b62c0cf3512cccecc734aceb31640ce598bbbce57ec36cdfd02b4cdab6709cd4f7048cd3b654bcd150e54cd0a2ee1cce6b625ccd65c3cccb5aab0cc9c2f6bcc8818c2cc13acf5cbc79adccbac526fcba49ca0cb210aa7ca8e30f1ca1a7e91c8bebddac8a94395c7f6f96fc7c04ba4c761b83cc757de2cc6b6d7ebc672cac1c66b2865c5f8e9b0c5d2459ac5becc7ac5a6899ec5a3aefcc595c9a3c58286cdc523b194c46bd1c1c40cc921c328e83dc295d5e6c2686524c264d206c20c70eec1d695d0c1106653
  | 6, 16 => 0xdf008f5fdeea305adee57e85ded30812de38ed9ade0e9bb4ddf13e5eddd4f4a7ddb72328dd8220e8dd6fe4c5dd67293cdd36a1ecdcea2b18dcc566d3dc488e5ddc45b6bedc367e69dc29181adc019cabdb78e10cdb53152fdb3e0787db1ac53fdb039105daa76f44da514811da4df0f4da1acf36d9dcf1e8d9c46581d95b88c7d932fd7dd908c527d8e85c4ed8d72fadd8b6fc03d890f04bd79ebb6bd77bb035d76846cbd7654915d6ea1166d6baa7f0d686af28d668d086d6519c4cd6381cf3d6039defd5db2bf5d589a8ead515dc3fd4f8d84cd4ee053bd4a0a316d4971016d483bf89d4366795d3f250b1d3cc8a32d39154ded35b58a3d34f909bd2ee56ba
  | 6, 17 => 0xeed68657ee7924ebee19e8d1ee17bbc7ee05e675eddfe00eeda4f82aed7362b0ed6b1631ed026febece83e27ecba3d91ec017c18ebb9014aeb8d6cf8ead85204eacb0fa5ea85bdc1ea5557d8ea389ac9e9dbd2e5e9bfc512e95fc692e92e4e4fe928f3b2e9231bd4e8d423aee8d32286e878e44de8067897e802e826e8006982e7e5fb12e7dec269e7d57377e7d32e12e76a6c40e69b65a5e664aa05e62ff6d8e61ea7a8e6191aece60261e1e5f4c2f2e5116effe50644e0e4cfb047e47f20c0e4212dcde400c7fae3dbd171e3b698c0e39b8b62e34e74c9e2eae253e23ab178e21a3b07e2191df5e1938db7e0b558c8e0455469e03a34f3e023cd52dfd4f838
  | 6, 18 => 0xfd81bc6dfd2f874bfd100032fd06ac66fceeb038fcd6fb6cfcc34916fc2d0fa4fbafc72cfb7e8489fb67b10bfb5fccfbfb24d84cfaee7e76f9e92beef9b2867bf9ada202f99f9daaf94acfaef9393ff2f8d3c07cf897ee73f84b2a8df7fdcde3f7f13ecff7cc1145f6c269c6f68c7318f5e31bdff5e29066f5a0b63ef59588a4f5860eeaf55a1839f557839ef5373735f4b39367f4accf72f4757f11f43181ccf421cbc3f3ef80fbf3eb99b1f393c881f3887b10f33f4a16f3347d0cf31a1c8cf2cbdd8af2b852c7f2b2fbfaf19c1916f1984fcbf13a21d2f1386e7df1224bbaf0d41a31f09dcfaef09469dff04c9b8af012893bef02737cef022395eeed7b14
  | 6, 19 => 0xffe2e623ffd6cd05ffb672b2ff0c868efedd779bfed47ebefec5ee5afea6d984fe6d518cfe4e5997fe1c2488fde70f9cfd8db721
  | 7, 0 => 0x814753607cb813407a7f2940784074c0750f5920749dc2007493bb107316b7306f318bf06d1977a0694c235068efc24067c58150674bcee0641e193063f51ca063ab42b0621d8240620bd3c05f7aa9205dba0bf05aa94bf05a4638705810d2f056af0ba0567fa51050cdc220502b60f04fa6d9d04ec2fca04d618c104d4175504cd92c7047e8d15043d33b90408974203f54c9103d235f903bc2cbf03afd081036d4857036a9062036514f103296f6302f0e92702db817802c4fbd302a69759027dd2a40259d35b02347cdb01dd076b01bcd516018d11ba0188bf72015c9944012ae19900bcc88900a53ed9009978f5007bc488004d393c0033a66f00242408
  | 7, 1 => 0x1182c6e9117646cb115b2e171149c0921105c7e31100bba210cb186510c50912109959ad108dfb001082e40b106602d21044956e0fe3bfab0fdf613e0fcf05c80fcc143d0f747f2a0f6a88660f5e8c8c0f232de10f03289a0efcff2f0efc0cc20ef4e94e0ef0a75b0ee8082b0ed51c0e0eabbbcd0e888f2a0e7ac7480e2bde830de050250d8893c70d7fbeb80d52fdb80d4e55230d152e4a0d0b05da0cfdf2310cd559e60c76b2fc0c6465da0c4e5fdb0c4d96010c1b94cd0bdf8fea0bb355150ae4e73e0a5c89780a5133e10a4b0a760a3edfed0a3643350a128a0009f6c2af097f425508fc760508cdc9ff08c04d1d08a8c36d0895d519086df8bb085cc246
  | 7, 2 => 0x1b13bb7c1a97aeef1a2bcba219cf2ef519c812e719be4d5019b7757919763e0f197293191954cdfe194d45261929eff618e348b818d1849618b26e2218b1b33e18a966bf189dfeec18917f9418889a7a187a62a618666d5b17f4d7db17ebe64817e9dfb717e17fa417be0f8e176707ad173fcca616e4f069165a2db3160d1d451601e6a615e3d4b915b7bc9c15907a5115613a2615527e7c152b3c711517f78b1515e261150c589714fe15a014e96c3f14b04b7d13ff4d9413e9376613b734db138eec7e138bc72e131fe96f131e1067131d12f712d6319e12d14cd912a8bcce12678564125ba482124835421227f09d11f2b57c11d9b63311c99da211a2fa93
  | 7, 3 => 0x25613c1524bc32c92494fffc246a0b8a2412110a23c83e5b23b0b50723760ef32371f15e23450ca4230a61d32308cf9f2297107622656423223ec96b22272e9b222342b7220099e721d8f07921cfe53d21883b57213b829920e11eae20c3557f20b14afe20afdc9a209b8874205a757e203a7a5d2014b8841ff893a91fa9b9161fa3ca1c1f49a3a81ed2190f1ec106fc1eb5d7591e80310b1e7a07a01e74ccbe1e1b1b781df5c4f81df14c881dec902c1de93ccb1de210981dd645d51d714dfe1d64beba1d3a8f331d2997d01cb541a71c9ddb011c92106b1c7872601c6ef0421c6686f61baf7f6c1b9f19061b8f4bc21b85b9a91b67bfdb1b60776d1b23c8ae
  | 7, 4 => 0x2fd4ace72fcef3112fb2927d2f5c33272f44fae92f244e602f16dd022f03ee1d2eee210f2ed106232e80ed852e3934a52e19d2062ded15fc2de664b72d81375d2d7eac952d6c76452d4ca52a2d4599c22d30d8b82d0b08af2cfd4cb22cc6b4a22cbfb75d2cbf26472c13df762c002f4b2b7d88e72b0c54332ad101ba2ab1ef782a71985b2a20277c29a3cdc729676491290c466228fbb79628adde4d28859e65285367de283dfef1283bdc1f282ec36b2808eb3127e35cdc27c09d8e27c003a927b96f1f27af0de92773e4862749052f2748296f2742aad726dbc0be26a601992679978f2675e936266faabc264570c025ea52912578e986256a2da725651281
  | 7, 5 => 0x3a2658b93a12eddc39f7320a39f5ae2a394ce6cf3918d838385e3e023820348c38112901380acf4537d0704f37c82cde37aba67c375fb7bb374701c6371c7d373709d18b36fc3faa36f1a5a336c90eb036a8270e367921303675237c366721783666efa43611028335dc57f135bd9f7035a264d335823129355a85df354c0f9d3532e67c35265444350e8d4334ea9d8534de44863486a1a034824e4b344da3cb344c3214340e40b1340c055d3403b3df33e033d933df7b7b33c27b4033bf6f8233bc261333b3dc6c3393eff4338b145733536a973344fbd332d4864e322a4df631be316231b52cbf31b0b551310fc9ef30fab302303247ff301c9a442fd90f92
  | 7, 6 => 0x44d9b18644c9180e44b0b53e4421a80f440bbfca43ff470e43f8662a43e12dec43db200343a4a4f9436e871f436960f94362df1c435368dd432c864e4303f2f442e4851042e2380a42d567a8425f5478423d3c4e4222f01b418f7b72417ae7e741730c30414f5185410ec54a408708d2405380cd3fd81e2b3fbcee743faa646c3f5fe1ad3f52d66c3f36e8fe3eb0ea633e51fe3b3e4323093e3f28e83dd895033dc651123d71fd593d3c97f43d21d1683d10b9f73cfa499c3cf461413cc2a2333c1c51473c031b2b3bfbc27a3bf742e43bd37f5f3b6671ed3b3a508c3b27d3a13b1437703aeff1ee3ae45aa93abe3cd43aa0f6463a987e5d3a75cc833a6e42b2
  | 7, 7 => 0x4f09552f4eba6ac44eb45f814ea20ec04e7a72fa4e5aaf8b4e4532634e2e2ce84e1ca4aa4e0048744cc3be474cad02654ca1d2c24ca0b7c64c9ed9d94c74d9df4c3100eb4c2e2dab4c2226a54bfbeabe4bef9b8c4bd9d9024b7f91094b59e9114b3060ba4aee95694ae809a44a88e6304a84bee04a7819a44a6005a64a4d8f334a07ce474a058ddf49fdcc6249c16cfa4988577f4983561049693c0a4910e1cf48f220d548efca7f48ee74cf48b14f3c4887d5014881c4db488041ea486b9cc5482ae5294819470e476cf96847623978473a6d9246bf151146a5aa934646e00c463fd8f04627f964462698db45f22bed45e0043845bd00e645a4b3e6451526ee
  | 7, 8 => 0x59253d1f58c7185158bd7e38580aba2258039e4a57d412c6578a7e97578258d0576429cd57359e815710d06856d3c25556bec10956bdef5856ba74a2566667e256662e7d565e118d559b09525551815c5539a68b54d7b0a454b85a21545b3fd8543785335431b23f541ab1ef53be5018539fb7ea53756e9b535e365d535b431e531f29fd52fe543752f219fd52ce996352bc8da35271f78f523c8439520b52db5200f47051ccfdab51a3b229513f75ad5134061f50fcb6f250fc017750e477c750c083ea50b9b30050af841c506f7319506db278504b97f05047705c5028429d4ffb3acc4f968dac4f87c10a4f84e4414f7de5614f68bd364f5a6fd74f2ecd19
  | 7, 9 => 0x645e3d0064545b1d6452eb0d63d803d4636c11e0635f225d6338ce3862e9c1c962d0549d6245d47961db2acb61c7627361ae76a96188f980617feb5d617b54216130f73c605ea918600a66675fefbc7d5fd2e99f5fc954d95fa2262d5f9ac98d5f1e84675f13a1b05ef22cfa5ed778485ec14b6a5e97fd325e88f3ec5e86d97f5e3900465e1f89135e1119b25d9e8de65d470a605ccc3a2b5cc01deb5c90af7e5c4850ef5c1006ce5c0fc8315bf001875bb9c0fe5b9b72085b791fcb5b78f32f5b6d297d5b26719a5b212d615ae5a6b55adffc4a5a9e49cd5a96d7c95a95afcd5a8e3dc25a79a54a5a757c235a106cc359f9d1ae59e3c8af59cb464e596ec7da
  | 7, 10 => 0x6fe1c87b6fad33bb6fa9bfe86f987e2f6f6ddda66f0fbf896eda19446eacfb596e61040b6e550da16e2db2bb6e27620a6dd6706a6da936f06d1f9e616d19a2926d07b0436ca5bfe46c9372ab6c873f416c6b07056c6767be6c55d0e46c4d15d86c11f35b6be1a7606bd4a1b96b97dde56afc23066a9e81306a9126fa6a7bb2e16a6356dd6a5914646a161b4269cae70769c1909169bdef5a69bc6b26699d812669548d2468ff09d968ee331968832f496821124f67bb7b7267a5dec467a33536676ecbc2676ea3176768cb396739e71166c0728d668c7880664606fd66149e46660a03c665df9c01657276706555e603653c54e464c5e90e64a6aa8e64943412
  | 7, 11 => 0x795752d2790b409d78fb876978d0df78786dfc597862d6897823d24f77ee46d777e54d0f77d4988577b386e277af50a9776a2b537739752876dd9dd876bbf7e376af784d7695efda765f42f57631c5f1760b20f275f7d78c75f001ec75a344ff7588598475300ff774fb6bb774e4177e74d2ee74745b7d897452eaad73e5a4f87391f6697371dd9673609e997348088d73372e187322a3cc7307025a72c5acef72800926727f3775724243a3723ff342722d819571faf0d171c45d7b71bf1fae71686d2e716649f27162bd4571541dde71143b037107bc0970f3945670e3047470e0f81a70cd5ae470ac39d17098f8c17079b34b7026e8ed70176ec06fef05cc
  | 7, 12 => 0x82fd8a9982f9f12e82c9e5be82771924823afbf68239b8518232e664822a5526818f240f8176b02c8167be34810bc5d880f16ac480ec46be80e61d5380e5759f80d4bd0e80c6784c806d4965804c46538016013280093cfb7fb3d6507f9b6c157f85800d7f75d5c17f6c93bd7f1f12607ee2a92a7edf668a7ea0af847e9f37be7e9642097e878afb7e7f01357e78e3fe7e62c7897e130d227e0e149b7d96ea5b7d6f894a7d6e9ad67d4a419d7d15484b7ce0be447cca0cc87cbd2ffa7c4f3aef7c3ca1177c34289a7c2146327bde17317bd6c72e7b5ee8917b1acca27b11ecbf7b103aa87ad104f37a91539d7a45e6c37a37776279f15f8f79b956b2798ccf51
  | 7, 13 => 0x8b414eb68b277e8b8b1da96c8afd75c28a7a9db88a65c16a8a2dd9ba8a224c288a1656d289fd92e489c7447a89aec08a89a6aaae8997b88789463607891b32c988d0977b88c5534e888b0dc6888a453688827a8f885da7408856635b884fcae78821a5b48813295a87faff6987f4d5fe87c289838778745f876dd2368759260287347efa870c6b78870c485c870115af86d28a638698154f865f7def86453eb98623f7438609f05b8602dca985c19340859253148574e55285721f6a8534d0798529ebd2851f3e1e8502412484e442d884c63499847224448431031883e19bc583df4eb683cbd3c083b377ea838cae8a836fb0fb8342e145833dca2283079e27
  | 7, 14 => 0x95fd127f95ef59af9590b85b957a9ecf957001b39553881e94fc3fe894e8795694db2646941fa7229414a487940ecf1b9400e2b093fca1ae93bb4563934f67a49323bdfe9320dc5892ed41f29289fbce9246ee2f91cac90e91793ec7910a122a90eb9e8f90e1b68690bd7935905f9f42900c104f8f7d1bab8f7bf8f38f2f8aec8ed3aa658ecc8e8d8ead3fb68eaa626e8e8f081c8e6302838e5910f58e4b49138e29d7d78e0fce5a8db72a9c8d9ceb668d81b37d8d7869e68d4088668d3a98b38d346f488d145d498c97c1d08c8d25288c47312b8c3afb688c236ba78c120b358be58ad68be2343d8bbc70aa8bb63c3b8b90331e8b6e36028b537b518b4c3075
  | 7, 15 => 0x9f7eb5b99f7c5e859f2eb7e69ef9a3b29ed42a8b9ed140a09e99c5e79e6f30de9e57beac9e50b2d69deb9d439d90ff929d3f16bb9d17c8749cebfdea9c96052b9c926e6c9c8ac0209c87a5cf9c7f14889c6d66999c6cacbb9c5e1d7b9c39b3159c233c8f9c224ca49c1ee6b29bfafb0d9bea9eb89bd7494f9ba1dd749b9703f59b751e6d9b6f9ad19b6f6d719b6995939b2dce579b1a9d6d9ab180269a96a7f69a78a26b9a4707359a3c86029a2bf9d799b00cd0993636ee98ea6f1298a20661986e80b79863be11985f075a9836ef2697c2e257977147d6976931c7974a5a39973698589714869996dc14bf96d72ef996d01321965c9589964ecda7962c2147
  | 7, 16 => 0xa7352dc1a721479da7132ca2a7070867a6e4eccba677fb8ba6768364a654376aa63d7091a5ef21d7a5da4240a5cef4cfa5cc6a95a5c927e6a5a85f83a57de989a5789ecba5695ebba50189bfa4fbd245a4ebb0fea4e58793a4a82a3ca46581c7a440ff2ba3e292d5a3b4a789a3aa8a42a3a12717a383d1a0a383bf56a37ee83ca3731f65a33be304a3384dd4a2fbe49ea2dae39ea2a0c66fa235e5eea1d4bfc8a1a97244a17ec228a1746973a160699fa133f4d3a11d0016a0f1774da0eca533a0bf9eaaa0b1fca3a0a58af5a093d74aa0840dbca07e6740a072054ba06bbb55a069f892a05aa764a03a73baa03392da9fffb3829ff98a179fb9dc6f9f846c86
  | 7, 17 => 0xafdb79a8afc2d7e0afacb969af8bb15caf4a1baeaf470c66af36e4e0af1d9f44af16b136af0aef8caee5e214aedbeef0ae8e3c58ae7a07f8ae45eeb5ae16ce58adcd7a96adb3d45fadae2acaad7808dfad6b520bad4fb26fad40cc1bad3a86e4ad05c330acf4fbe3acddad7aac69065bac2fad80ac0d8531abea86aeabe61769ab7e2dacab2984efab185bc4ab007fefaafbbee0aade6832aad1f4a3aab8de38aab60831aaa11690aa970c85aa396a82aa382340a9acf6d8a98d929ba9818b2da9775949a9744f92a93b3cbfa8d0e661a8a83ea4a8a6af9da85e41a0a82bb8c1a7df1306a7de8c1ea7ca9047a7c8dcf2a7b000d2a78974f5a77af1a5a7778458
  | 7, 18 => 0xbbb4f983bba3605bbb96819fbb49c479bb4425eabaedbb09bad3d682ba6ddb7ab9ce2fa6b9a8cac8b8f461bab8b4c543b8847b2bb82ebfcdb827d0a8b8110090b802dc33b7acd4f3b792a617b7067d66b6a525bcb657f013b645a547b63f02efb6187b80b5e1844eb5ca4c10b59cf503b57ac8adb57154edb5627960b56264b1b554a760b54e2e38b4be85ccb4ac9395b48ee649b478dab6b442d94eb4122ae2b3971adbb392fd0bb2dfd59fb2c27464b2a00218b29c2d66b28e60ebb28b9fb9b2295fe2b2232babb21d46c4b2069b61b1ce41b3b1ba6af5b186b1b4b177d426b153004db0e98602b0b0fd44b0443e12b03e1077b03ca71bb03a9b5baffb6fb1
  | 7, 19 => 0xc5d82793c5c2adb8c56a4a65c553eeacc51c6a56c4e26193c4aa3351c489c356c47ed87dc47a8a93c427e45fc3e97801c38bd864c35a978dc34b09bec3409628c32e2226c319e2a8c3140345c2e81ec8c2e577f9c2d474bfc26e9b1ec20283dac1e64b9ec1a1f633c146f4f7c1438dfbc10c93d2c1089cd1c0df4715c0ddf788c0a07d9dc091d8acc05ce08dc0324461c0210169bff61aa3bfd44b99bfbb18e8bfb9dd08bf666733bf52f044bf37afbfbf28eaf5bf195232be994a1cbe991505be620e8cbe4929dbbe45354bbe3bf042be36b069bdfcbc5bbde508e2bd9c56e8bcfe4169bce40fd2bca14594bc878051bc5e719abc2b40afbc29ef1dbbf2c6b6
  | 7, 20 => 0xcf0b2d9ecee9e8f9ced1b316ce8a0b2ece87419dce7e9b12ce766a17ce6a62a9ce314510ce16ae03ce0a5812cdfbffc3cdebb28ecdc6324ccdc18071cdb5173bcdaeeba2cdaa44eccd9cbc7ccd88f915cd65b544cd3ae17acd1ff732cd197cd1ccc52a17ccbf29a0ccadb7e5cc5dabe0cc373c7ccc2a050dcbc67032cbc145bdcb86f89ccb69fc21cb5012d4cb349801cb1fb996cb1e139ecb127958caf5ba38cad7f953ca9136ffca8b2c30ca76b050ca374c7cc9f3d846c9ea613bc9ce5f0fc9ce4e2dc92b194cc90c165fc900de10c8e2cba9c87d6749c85246a6c7e4a317c7d73d4dc736fee6c7213e39c7147b79c6d9a3e1c69e7be3c602485cc5f87b2f
  | 7, 21 => 0xd96769acd9137c0cd8bdf00cd8a821bdd89c90c3d8785702d7c8ad1bd73f0427d734ab98d7120befd6e1b064d6d8e7e8d69eb6ddd6951e9fd68c64d4d6827ea1d6632613d64c4e03d636b048d5ca8787d5b41e40d59bfc3bd5220327d4f171c4d4e7d856d4d627a1d45aab23d41186a2d40806fed3e15ec6d3d3e2c2d3b4ff11d3a8e0f7d3a4ecd0d3833cf2d338bdb8d30a59ccd2d954e0d2b65212d2a175c4d28da698d27b8dbbd260e05bd24558f5d23aedced23889ebd1f4f67fd1cce4d6d18042d5d17926fdd125fadad11efea4d10ff778d0f46623d09cd622d08b7f41d040213bd033f968d02ab901d008a737cff10b82cf89ee0ccf73c5f6cf38f447
  | 7, 22 => 0xe3866ba8e381ec81e3518b52e34e74c9e3182fffe30df211e2ca9982e2b7708de29557f5e27552aee25c2e0ae1f6e0a8e1e47322e1d5d790e1c39079e1b5925ce17ef874e164f719e1547ed3e0fd4b46e0e97a9be0b9caaae0b7f111e0a57a9ee09835b3e07f22d5e02cfd66dffb111edff6760ddf99d6a4df38302cdf0bc77bdf06f67ddec3fd5bdec3813bdeb87221de9849e3de91cd35de4dbcd2de4097e7de3a34dcde38ed9ade29ad41de20735bdde76b1addd8ebd9dd4c907edd2587bbdcc02db3dc8942f4dc7ccd3adc56f92cdc56894adc0b8b92dbc08352db6dff49db5e2443db3dab48daf1b18fdad4760ddaa9237fda1a3f7ed9e0ee8ed9c9b650
  | 7, 23 => 0xee8febc4ee803053ee28865dedf34286ed14e65eed105b43ecff8014ecec8c6fecd30ed8ecb1dcf1ec99ef6dec9398baec8d6f4fec28e3f4ec1d97a3ec1a7a9beba52384eb5c844eeb5983d4eb2fc48eeaceccb7eacca4d1eabefb5eeaab3116ea762c75ea5edef2ea1a58a2ea0fb550ea00f266e9f1eafae9eb6b25e9d791d3e9840b59e98385d9e9827d08e914d0a4e8f6de26e8e13f4fe8cf8ba4e84b73e1e843adcfe833e13ae8216d20e7bd6f55e79d5b38e78ddb80e6d3c175e68f2b45e67125ffe669c3c7e61bbf4ee5b161a2e5877c0ee54ed277e54da7b3e542f83be529b284e50cd6afe4e27e5ee4def21fe4d830d8e4b843a0e4966ad9e462dbeb
  | 7, 24 => 0xf6b5bc52f68ec12af68c7876f66671a5f62cdb18f61f6178f5b82fb1f5aed773f5aca487f585ad9ef563e839f5471d38f51cd0e4f4d2a7daf4b303e2f4a4bab5f42bd9dcf421cbc3f4211c37f4081177f3fd0e68f3b02e20f3a8a818f3892a6cf3733036f31a1c8cf2d02965f2962ebaf2751edcf271d091f26e0304f26d5c46f21939acf1fe0360f1f9061df1e8ab32f1e257c1f1bbfcddf19e8128f1923b7af17420e8f1373a3ef136cbbdf1167821f100029ef0fcd919f0faafcef0f343e2f0e61da6f0e4da2cf0d41a31f0d31038f0cc6f54f0c49457f06c71b1f05077f0f0296f4df01146b0efa2a6e3ef95be8def7db586ef099779eec3a4a3eec1aa09
  | 7, 25 => 0xffd9bec6ffc21017ffbea528ff46578cff3d1588feef942bfe770e46fe69f639fe2c1ca4fdfbf995fdc30601fd9e190bfd68a7d9fd676c26fd103c79fcc3aa8ffc824d00fc457a60fc0d9566fbf1c7fdfbe92245fbc1bc8dfba0aebcfb964055fb50f6a5fb3e6e67fb3e6d2ffb31eed1fb2abd33fac0f34cfabde7d5fab0dfb1fa99b34efa66f597fa60cc2cfa2bdd19fa0187f4f9f2d9eef9b38880f9a363a4f97f64c9f95b18eaf93a5051f9008fb6f8d9e37ef873e697f84a8b11f82ac216f82506b3f7c43d1bf7ae3710f783ba36f7813a1af768559bf751fd83f72f125df723c54af6f03851f6e37eaf
  | 8, 0 => 0x22f2b39022b3913a2290b61e21f40ce020c3fe2c1fe30b431eb180c41e1b1b781db36f6a1d291e511d26fbc01c3bd1d81c1160c61c02e4e51b9b06e31a01f53119ce3c52196926bf17c02815179ba5681723715416ed244d169ad4dc15303b8814c25be714352eb4141f8fdd140ddc3213ec0a3313b478a212a036a611b6e00f1106cdc710af5719108a262d106602d20e56808d0db3a33c0d4c5b2b0d2c2e290cf6d6570cda57470cd4669f0c11c00d0af1fed60a5133e10a4a180909d69a7109c8d28f08cb2a3507a38906075d3abb06fed3e005c078cc0544cdf604be9b5d0451cc9a0306fda902f5fddb020fff7e01dd076b01c0cf2f01737d8800f26ece
  | 8, 1 => 0x432830454303f2f4417604ab4140373440f62fdf409f8ab4405648194027bccd3f643da43eca17bc3e51fe3b3d9cd9ed3d99f5103d88f5423d41059b3ce83b323cc117773c5cd0913bcc4b8e3ba453603a9cdd1a3a4179283a3b4fbd3a1aa6c238495668382614fb36fa74a836aa1577358f846f35895b0434bd92e333dbc03533ac4949326fbc0131c32ec331b30d7c317904b9315f0dca30bf5dbd30a9414830452eee2f1583e82f1086872e67bff12d2b64b72cc710002c8c60822c8995d12c33b3742b180f542aa9504829ac83962900b4f728dc699928a5bcb427a4a9782781934226dddbc7259565192547379b24f1d90e24c639ab249d63ef23937e85
  | 8, 2 => 0x6f36b6b86ea16f056e4243826e04382c6d7b8cdc6d6ed5cb6cd46e566cb455396bf5ec266bf2d3266b3d020a6afb3f026a75398c6a20792e6952e2d9686021f6684ad96a67e36ec2679b211f67416bb96722ad006716b473664a2e4d64d6e24c644d152063e020e461b3740a619f6a456131850560c081b760965ffb608a602b6013f4555f2427395c5597f65b8a9b545b1760205a7232805a0f56b1592b668a58bcfd235883ea5058652e3d57c4634856a6587655da7180555e780a53fc1e2653fb90b353ebb6ee5391b86c52b235145280fb65509f8ca34f85907a4c8d80f449dfd61948a30f484716cec646cd9c5043cfd02243cb072843a4cbbe43a4bde9
  | 8, 3 => 0x9492ddb2943d5a6790dec3a290943691907613238f0950aa8e9d72eb8e3118c78d8425078d452c7b8d29a2818cc74a0e8c5ba5cf8c0b847c8969c355895dd9a188c8f860881c49d6872e521586bb277686ac8c488646d6de861a5c8185b3ccb1857f377784fccbd184135e9583490ab082fc9636824f20f681a2fbbd81127705810644fc8077f719801c3ae37f2d59fd7e67abc27e0ce9f17db0481d7c7dc63b7c3a52057c22c8557ac3e1087a98c0657a6d1da77a076bf2795af538793e990278e4f5a2776f5179773a3b4c76e1ad9c76374ac77596bf2d752fd48174e1c74f742cc55d742c1b0373e927a173be14ec7278be2071e3fb21717e297e70227bd6
  | 8, 4 => 0xba11faf3b9a45e1db981579cb8db3bf4b806c79fb7794bf6b6c414e4b6b375dab63bc650b4ed1118b1f1f8aeb1838f47b141b29ab0b06ff8af8e44b8ae3841bcae08364cad7136f2ab478d89aaea7c7eaad9bca3aa6baa8ba906a98fa8fdcabba8fc3611a8d53ae9a8aceb64a888922ba77db8c7a64e8b36a5ef21d7a5cfa42ba54e664ba3bd12ada3ac4ce7a38fee89a32c9765a312e913a156df12a0c6aa12a039bc459ee8568d9e86591b9e60f45a9deb9d439ddb52d89ca6bdbc9c6b500d9c31e4e49bea8a5f9bce994c9bca85189bb803d99a8d182a99d4553f984600d197e41072979476b8979421729790a9e095cb9afe959764f295546bd094dbd1b4
  | 8, 5 => 0xe183f5d5e042b81dddce86eedd44ebefda5501c4da067d68da025fd3d98ea32ed963f390d8ec7b58d80e38fad753c3f4d676da41d6494dafd5f72ec6d5053b33d4b5a9d7d4034cd6d3ba0645d308e0d5d304bc80d2c7c583d2517d30d1c37e0ed0bc3a17d03a22d3cef2f817cdef810bcddc3d11cc724561cbfdef38cbbcb7cecb78c448cb41d630caf82cfdcad7f953ca37f440c9d81675c9ad816cc88323f1c82a4e78c7abb727c66c1ee5c638f60bc58557c3c52d073fc3753fb4c2d474bfc2157f87c1ad5ec7c169a7a0c13b630dc0cf08e9c026c9e4bfd6d0e9bf75efa6bef995f1bebd2cbbbe620e8cbd880469bd4946fdbcc844cbbbfbc9c3bab4727a
  | 8, 6 => 0xfffdfc59ff123350ff0a3806febb539efe777aaafdf4a2a0fddfc652fda7dea2fd76da79fcbe9363fc4e4806fbc9cfcffac83e9afab21684f9a8b337f8efc2edf8ec2452f85e47c0f8350b36f8037aa5f75ba0adf6b22f67f63e7977f61649e1f5b500def528b1c9f4da989ff46969daf1dccc71f029aa86ef6634edeecba126ee12c54dedacebaced03ec8bece046c1ec854585ec4ae460eb7d2b56eb5f51f7eaa4b7c1ea57a2c0e9877a69e76e1fb8e6527f1ce5f93c5de5685c65
  | 9, 0 => 0xf92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6bc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa42346308f8b65ae8302b3d677cbd1826e42438269904ec95d017f514e31041e4dcf06ac46d957713ef2c9303e51fe3b3ba45360358f846f29b5cb38242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccaaaaaaaa555555550f0f0f0f0f0f0f0fffff0000ffff0000ffa8ffa8a8a8a8a8fc00fc00fc00fc00f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa
  | 0, 1 => 0xffff0000ffffff00ff0000000000cccccccc000c000cffffffff00000000fc03fc03fc03fc03ff00ff00fc00fc00fcfcfcfca8a8a8a8ff00ff00ff00ff00
  | 0, 2 => 0xf0f50055f5f55555ffff0055ffff00553333333333333333fff0fff0ccc0ccc0ffaaffaaaaaaaaaaf0f50055f0f50055aa00aa00aa00aa00aa55aa55aa55aa55
  | 0, 3 => 0xff00ff00ff55ff55f0f00000f0f00000ffff0000aaaa0000f0f0f0f0a0a0a0a0ccddccddccddccddff00ff00cc00cc00ffaa0000ffaa0000f0f5f0f5f0f5f0f5
  | 0, 4 => 0xf0f00000f5f5555500ff00ff57ff57fffcfcfcfcfcfcfcfc5656565656565656fcfcfcfc03030303ffff0000ffff5555f0f0f0f0f5f5f5f5aaaaaaaa00000000
  | 0, 5 => 0xf0a0f0a0f0a0f0a0fefefefefefefefea8a8a8a8a8a8a8a8ffffffff005500550303030303030303ff00ff00000f000fff00ff00a800a800cccccccc88888888
  | 0, 6 => 0xffaaffaacc0ccc0c000c000cffff0055ffff5555f0f5f0f5f5f5f5f5ccccccccddddddddcc88cc88cc88cc885555555555555555a9a9a9a9a9a9a9a9
  | 0, 7 => 0xf0f0f0f0f0a0f0a00000000055555555ffffffffaaaaaaaafcfcfcfcf8f8f8f800ff00ffffffffff000f000f000f000f0f0e0f0e0f0e0f0eff00ff00ee00ee00
  | 0, 8 => 0xfca8fca8a8a8a8a80f0f0f0f0a0a0a0affff0303ffff030300ff00ff00ff00ff0055005500550055fe00fe00fe00fe00ffffffff030303030303030300000000
  | 0, 9 => 0x33333333332233220000ffaa0000ffaaff55ff55ff55ff555500550055005500fffffffff0f0f0f0cc88cc8888888888f0f0f0f0e0e0e0e000000000ff00ff00
  | 0, 10 => 0xffff0000ffff0303ffaaffaaffaaffaafca8fca8fca8fca8f0e0f0e0f0e0f0e0ee00ee00ee00ee003333333333332222ffffffff555555555555555500000000
  | 0, 11 => 0xff00ff00aa00aa0000550055555555550000ffff0000aaaa00000000ffffffffccccccccfffcfffc00000000fff0fff0ffffffffa8a8a8a8ffaaffaa00000000
  | 0, 12 => 0xffaa0000aaaa0000ff33ff3300330033ffccffcccccccccc0033003300330033ffffffff00ff00ffffffffffff00ff00fff0fff0fff0fff0fffffffffcfcfcfc
  | 0, 13 => 0xffa0ffa0aaa0aaa0ccddccdddddddddd3322332233223322ffaaffaa88888888fcfcfcfcfdfdfdfdffffffff00aa00aacccccccc00880088ffccffcc00000000
  | 0, 14 => 0xffff000fffff000fff00ff00ff03ff0333323332333233320f0f0f0f0f0a0f0aff55ff5500000000ffff0000ffff0f0fcccccc88cccccc8800ff00aa00ff00aa
  | 0, 15 => 0xff55ff5555555555f0f0f0f0f3f3f3f3ffff0303ffff0000ffff0000ffff0055ffffffffccccccccfcfcfcfcfca8fca8f0e0f0e0e0e0e0e0000000000f0f0f0f
  | 1, 0 => 0xffffffaa00000000fff5fff5fff5fff5ffff000fffff0f0ffcfcfcfc00000000ffffffff00030003aaaaaaaa88888888ffaaffaa00aa00aa00aa00aa00aa00aa
  | 1, 1 => 0xaaa0aaa0aaa0aaa0aaaaaaaaa0a0a0a0f0a0f0a0a0a0a0a0ffff0505ffff0505fe00fe0000000000f3f0f3f0f3f0f3f000ff00ff00fc00fcff00ff00ff33ff33
  | 1, 2 => 0xffff0300ffff0300ffffffff00ee00ee00000000ffffffccffaaffaaa0a0a0a0ffee0000ffee0000f2f2f2f2f2f2f2f2ff00aa00ff00aa0000ff00ff00ff00cc
  | 1, 3 => 0xffffffff000f000ff3f3f3f3f0f0f0f03333333322222222cccccccccccc8888ffffff0000000000dd00dd00dd00dd00ffaaffaacc88cc88eeeeeeee00000000
  | 1, 4 => 0xf0f50000f0f50000fffffffffff0fff0fcf8fcf8fcf8fcf8f0f1f0f1f0f1f0f101ff01ff01ff01ff00ff00ff00ee00eeffff0005ffff000500ff00ff00cc00cc
  | 1, 5 => 0xffffffff00fc00fcff00ff00ff00ff55000a000a000a000af3f3f3f3f2f2f2f2fffafffa00000000ccccccccc8c8c8c8ccc8ccc8ccc8ccc8fcfdfcfdfcfdfcfd
  | 1, 6 => 0x33333333ffffffff00110011ff00ff00ff00aa00ffffffff00330033faf0faf0faf0faf0eeeeeeeeeeeeeeeeff03ff03ff03ff0300000000fffafffa
  | 1, 7 => 0xfffcfffc00000000ffff050fffff050ff0f0f0f0f0f5f0f5f0f0f0f5f0f0f0f5fff0fff0f0f0f0f0ffff0f0fffff0a0a01010101fffffffffff0fff000000000
  | 1, 8 => 0xffff0202ffff020200000000fefefefeccccccddccccccddcccccccccc88cc88ffeeffee00000000ffffffff00fa00fa0f0a0f0a0f0a0f0aff0fff0f000f000f
  | 1, 9 => 0xc080c080c080c080000ffaa0000aaaa00000000ffeeffee00000000fffcfffc00000000ff55ff55ffff0000ffaa000000ff00ff00aa00aafa00fa00fa00fa00
  | 1, 10 => 0xfdfdfdfdfdfdfdfd5454545454545454fefefefe00000000ffff0101ffff0101ff00ff00ff00ff33ff03ff0300000000ffffffff00ff00aaffffffff000000ff
  | 1, 11 => 0xffccffcc0000000057575757ff00ff00ff05ff050303030302020202ddddddddddddddddffff0000eeee0000ffff0003ffff0003ff00ff00ff00cc00
  | 1, 12 => 0xf3f2f3f2f3f2f3f2aaa0aaa0a0a0a0a000ff00ff00ff00aa0003000300030003ffff0000ffff0505ff55ff5500550055fff0fff0aaa0aaa0fffafffafffafffa
  | 1, 13 => 0xfafafafa00000000cccdcccdcccdcccdff00ff00fa00fa0000000000ffffff0000fe00fe00fe00feff01ff01ff01ff01fffefffe00000000ffff0000ffff1111
  | 1, 14 => 0xffffffff01010101aaaaaaaaa8a8a8a803020302030203025757575757575757a800a800a800a800cccccc88cccc8888fffcfffcfcfcfcfcffffffff00000033
  | 1, 15 => 0x3030303ff05ff05ff05ff05ffffffffa800a80003030303575757570033003333333333aa88aa88aa88aa880000ffff0000ffaaff11ff11ff11ff11
  | 2, 0 => 0x3333332233333322fffcfffcfffcfffcfcf8fcf8f8f8f8f80000ffee0000ffee0f0f0f0f0e0e0e0e00000000000f000f332233222222222200f000f0fff0fff0
  | 2, 1 => 0xffaaffaaf0a0f0a0cccccccccdcdcdcd00fa00fa00fa00fa00ff00ff00fa00fa5757575700000000ffff0011ffff00111111111111111111feaafeaafeaafeaa
  | 2, 2 => 0x202020202020202000f000f0f0f0f0fffffffff00ff00cc00ee00ee00ee00eef0f0f0f0f0f0f5f5f0f3f0f3f0f3f0f3ffffffffff55ff55ffffffff00050005
  | 2, 3 => 0xff00cc00ff00cc00ccccccccccddccddfefefefeaaaaaaaaf0f0f0f3f0f0f0f3ccc8ccc8c8c8c8c8ffa8ffa8ffa8ffa80357035703570357abababababababab
  | 2, 4 => 0xff00cc00ff00ccffff0f0affff0f0affffffff00000055ffff0505ffff0f0f00fc00fc00fc00fc0f0a0f0a0a0a0a0a555f555f555f555ff0faf0faf0faf0fa
  | 2, 5 => 0xaa88aa8888888888ffaaffaaffa0ffa0ffee0000eeee0000ccccccccccccddddffa8ffa800000000f0f0f0f0f1f1f1f1ff00ff00ff11ff110000ffff0000eeee
  | 2, 6 => 0xffff0000ffff000fff00ff00fe00fe000c0c0c0c08080808ffccffccffccffccff00ffff000000ffaaaaaaaaaaa0aaa0f1f1f1f1f1f1f1f1ffffffcc00000000
  | 2, 7 => 0x10101010101010100000000ffffffaaf0f0f0f0f0f0f3f3eee0eee0eee0eee0f0f00000f5f50000a8a8a8a8ffffffffffffffffaaa0aaa00300030003000300
  | 2, 8 => 0xffffaaaaffffaaaa5555550055555500fafafafafafafafafffffffffffcfffc3333333332323232aaa8aaa8aaa8aaa8ff00ff55ff00ff55050f050f050f050f
  | 2, 9 => 0xffffccccffffccccffeeffeeeeeeeeeeffffff00ffffff00ffffffffffffcccc000055ff000055ff00000000ffffaaaa0000555500005555f5f5f5f500000000
  | 2, 10 => 0xffffff00aaaaaa00ffffaa00ffffaa00ffff0000ffff3333ffffffaaffffaaaaaaaaaa00aaaaaa00eeeeeeeeccccccccf5f5f5f5f5f5f5f5ffeeffeeffeeffee
  | 2, 11 => 0xffffffaaffffffaafafafafaf0f0f0f0ffffffffffffff00fffffffffafafafaffaaffaaffaa0000ffffffffffff0000aaaaaaaaaaaa0000ffffffffeeeeeeee
  | 2, 12 => 0xffffffffffffffaa00000000000000ffffffffff050505050505050505050505ffffffffffccffcc000000ff0000ffffffffffffffeeffeeffffffffffaaffaa
  | 2, 13 => 0xeecceecceecceeccfefefefefcfcfcfc5544554455445544aabbaabbaabbaabb000000ff000000fffffafffafafafafaffffffffffffaaaaf5f5f5f5f0f0f0f0
  | 2, 14 => 0xcccccccceeeeeeeeffff5555000000005555555550505050050505050f0f0f0f5555555544444444cceecceecceecceeffffaaaa00000000ffffcccc00000000
  | 2, 15 => 0x3333ffff5555ffff55550000333300003333fffffffffffafffaffffeeeeffffcccc000000000000ffff0000000005050505ffff5555ffff0000
  | 3, 0 => 0xffccffccffcc00000000000000330033ffffeeeeffffeeee00000000fcfcfcfcccccccccccccffffdddddddd00000000ffff0000ffffaaaa1111111133333333
  | 3, 1 => 0xaaaa8888aaaa8888aaaaaaaaaaaaffff0000003300000033ffccffccaa88aa8800000000eeeeeeeeffccaa88ffccaa88000000000000555500000000aaaaaaaa
  | 3, 2 => 0xffffffffaaaa8888f0f0f0f0fafafafacccccccccfcfcfcfaaafaaafaaafaaafffffaaaaffff0000eeeeeeeee0e0e0e0ffaaff88ffaaff88ffff00aaffff00aa
  | 3, 3 => 0xffff0033ffff0033ffffff00ffff0000aaaaaaffaaaaaaffeeeeeecceeeeeeccffffffccffffffcc0000000011111111ffffffccffffcccc1133113311331133
  | 3, 4 => 0xfefcfefcfefcfefcccccddddccccdddd00001111000011110000005500000055ffffaaaaffff8888ffff5500ffff5500ffffffff1111111100000000fafafafa
  | 3, 5 => 0xa8a8a8a800000000ff00ff00ff0fff0ffac8fac8fac8fac8eeeeeeeeecececec5550555055505550aaaaaaaabbbbbbbbffffffffaaaaaa00aaaaaa00aaaa0000
  | 3, 6 => 0x5555555555550000fffefffefffefffeffffffffaa88aa88fafafafaf8f8f8f8eeeeeeeeeeeeccccffffffffffffffccffffaa88ffffaa88ffaaffaaffaaff00
  | 3, 7 => 0xffff1111ffff1111fffffffffefefefeddddddddcccccccc0000000000550055eeeceeeceeeceeecff005500ff00550000000000ffffcccccdcdcdcdcdcdcdcd
  | 3, 8 => 0x5000500050005ff00ff00ff00ffffffccffccf0c0f0c0ffffaaaacccc8888f500f500f500f5005555444455554444ffffeeccffffeeccccccccffccccccff
  | 3, 9 => 0xf5f0f5f0f5f0f5f0000055550000ffffeeeeeeeeeeee0000cccfcccfcccfcccfffffffeeffffffeeaaaaaaaaafafafaffafafafac8c8c8c8ddccddccddccddcc
  | 3, 10 => 0xeeeeee00eeeeee00ffffffffffffeeeeffaaffaaff88ff880011001100110011ffffffff00005555faf8faf8faf8faf8ffffff00cccccc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x20681201002830080708015418190081c20a080705c0207506058300708a83010170081d418160081c20a0c020042015502050260103a83024010384541801038401ea04070041a00506010160100281014090080140808038180aa040180802005
  | 5, 0, 1 => 0x20a4020015a810540103801418010f01c20a04148240200502020022803282002270388140825008004ca040409402065060101001122810102300801444081081c40a040f8040e065040043c07032874100103819408080e01c0ca0c0200436105
  | 5, 0, 2 => 0x202002060aa8101c011b00141835040d00ea04098a44a015040040e0607a81010011981941804008c820a04040840e065020a44a0118a8300808008c1418041781c20a22040040e065020a45c0116a830082500841418040c01c20a2c020040e105
  | 5, 0, 3 => 0x8291280400a350403868075
  | 6, 0, 0 => 0x6010920700111810010f0002a48606020021e190c580813040388e0161e810100710119818450081c00446060043c070890d81804210040e3162081010010010181804040fc0e3160202002200a8f987a04040f002206020040e001d8e9818040401c003960601070250080180808008c800376
  | 6, 0, 1 => 0x6020020718975808081e004005c6021341c25008c5808080096c005a62c8104a01001118b00800878001560615c100103801818042b1540211606010a85303801818160400400156060101001001498a20404094025060601010010013d818080081c624e6060109a01260558960409820024a6
  | 6, 0, 2 => 0x2c810100900801818040100400646318101007188158c40e00878001561e88810010388180808070705000606058c20103801818040f8040e316020200e31028ed8c0042f894020060615802320883d80808038008c5c6020380401000b58080e12804a60060601010012517981c010f0002a446
  | 6, 0, 3 => 0x6010266f0081d818040411c02006060101001371798080800800da5c6021b01001038018080e010040e31606010106b00801818080c0780e00606058ac01038458d40404004d2006021a01025008c581867040040e5e60219810010380183a080700450006020380e11188158ca13040040e0f6
  | 6, 0, 4 => 0x217c0207001e1818042a80400116060d4100103979802000a9101e5c63b8201c010380189a0e008780e00606010ec250080180808070b8022d606010103300015818040400400756020201c0125179818040401c00746021cc102500801818720400400156020201c01388018080e0081c00706
  | 6, 0, 5 => 0x61f01001038018f65f0081c000f60204cde0e0081d808080711c02006020201c01371798d408008780e006060100e00231118c604128046244606010107a008018ce08070040e5e60601026083c81d8c604000540a446040040e3107921818041e00400446160101001038c58021e038c4885c6
  | 6, 0, 6 => 0x70040e312203d8081304038f20761e82002281003d8b0080081c620f6060100200369118080e2109402006022040207002018187f040040e0f606020fc1e0380181804040fc500061a8201c0103979818041794c0e006061f4102500801858040081c224361102002070017181804098202a056
  | 6, 0, 7 => 0x60100207002258c40e0081c620f6060580207189118085804004006d61e810102103881818044401c0005643810100138801808613284c02076022181c010380180808008c42a4860621410010380180813040382a0562c8101084008019060404094020061e8101007410158100e0087850006
  | 6, 0, 8 => 0x400450000797181804378040e006428201c01038018085804004621561e8100207471118080e038000a8060602002280017581804042340e5e606230100100055818043f820021560608802070011180842458940200606010108a000ad818040f894020062c8101001000ad8fe08070040e0f6
  | 6, 0, 9 => 0x20201c8d039798087f0403802156310101c0118855808081081c005c60204d28080081d858040409402006160101018038018f604040040e5e6060103e0114001818932b0040e116060101092000ad80808038800a3e60203802310a9118080e488040e316060100207002418080e0081d1e316
  | 6, 0, 10 => 0x1e81132080081d8080824a600e0060625c10250080181804041500e3160c8201c01000558b2040081c0044606010101c1900192c04040040e00602020020700255818160401c00056060101018038c5808612c0040e316021bc1c0103801818042681c980560601002070810d87a040400466206
  | 6, 0, 11 => 0x4f9dc1001038018180404278002b60601026081a01d8180404070009d60604c10012503d81804040045031630010be0103801818041280422436020201c014e00193604040046215602184fe0e0081d8180114000880f6350040e002203d80808071e40e0060601030070890d8080e00a680e316
  | 6, 0, 12 => 0x20201c01140c5818560c8046411606010ec0103801818041280400a360c820020718971818040081c00a2606020021b0003d818a1040040e0060601070490380193e04070040e00625810be01038c58a204040040e5e6020200233001718180103801400f606074100100275818041081c00446
  | 6, 0, 13 => 0x6020020700139808580081c003a616010102f0380180894040040e00606010344903801808080700552006061141025008c5818042b0c8220560601010a80c001818080c29c0e006530101c01000558080807294020060204c100e1a01d8d404008002a446098201c012503d81804042900e006
  | 6, 0, 14 => 0x418101001038018180800878009d606064020718911808080081c0c3e606010102f038c58080e0081c00ad60605810010d8018181333820021560601010250c00181804042b00200606010103f1900181804008cc00446022ac10015480180865098200e0561e81010015508180808178002a5c6
  | 6, 0, 15 => 0x6010260103a3d8181d2f80400156300102608128058100e0081c004e60602002070017581808008c8004e602094023122171808b1070940200606010be1c00055808080081c00b06578104a0100111818043084c024a6020002a05221718084d070940200604038021e1900181804570040e006
  | 6, 1, 0 => 0x202002aa00171818045a80538006020201c2f038c581804040d00e00606010102f190c596808008780e0063d810be07000158b019040040e3160999c100e008558d4040409402006060103e0103801808082a804005c6060105e070890d8080e598040e3160202002b21697180808038c40a486
  | 6, 1, 1 => 0x216010071881580813070040e8f60204c1001039e180868041500e0061e810020741111818042b0043611604038020700175818043f8200e056020204a01002e58eeb8040040e0060217c0207002dd96c04040040e0060601010253f0018086109838024a62c810102e008b581804178002a446
  | 6, 1, 2 => 0x601010bd038018f613040040e0f60601010bc0380185804040040e0060202108010020980808070d00e00606010264d0081d80858040bc0015604038024a0003d808bb040040e5e60207c1c01038018080e038c40a446062e8100700119818042f804009d60400464000797187a04040a040056
  | 6, 1, 3 => 0x6010ac011923d81804041ac42006610100207001118185f00878001560601010000ab05818042f9240e00602300100103801818042a80400446021fc100e038158c4040701c620560601002b216911896042f80450006022fc1001000ad818be040040e0060606802071883d82c080081c005c6
  | 6, 1, 4 => 0x40040e00078dd8181d040046215606010ac01088ad8180119000880f602160105500801808133f820020760202050000297187a04050940200606010101c18855986080081c000f6060102608468558580404004640061e8109a0e0081d808132683802076021581c0103a3d8180400aa800446
  | 6, 1, 5 => 0x631c1001000ad808081280400c660601010016280181804040bc50006338201c010005580813040391a1562c02002320003d808ab040040e3163982002071883d818040086c624463b8380207000e9818160081c004460601010c40001581808008780e5e606088101c03801818040400464316
  | 6, 1, 6 => 0x4038021e039798f6043084c020760604c100103b3982c58040040e00602020020700335808080700464316020204a01003318180404004629d6021841c0125001808080081c62cb6063281001038c58180103801920f602039900100055818042b01c22c160601002320890d80808008c4565c6
  | 6, 1, 7 => 0x60102608250158181904004360065a0101001038c59a2040081c0044606010be3c0080181804042a002006061141001038c587a1d0d0040e0060202002000a8dd9a004040040e316060105000029118d404038000a4461e810341c038018180800878006d606010100060b3d80808008002a5a6
  | 6, 1, 8 => 0x23544a010011181804008002ac96438101001038c581804148940200606350102500801926080081c005c60601010180380182608070040ece606011a60103801818042f81c00466061c80207001118185f0081c620f6060100e0002a8181804041240e316021cc100118855808d204004002b6
  | 6, 1, 9 => 0x60101034039798b20404094023163001026080081d808130403894056020380200088ad808b1070040e00606010108d000558c60404004002b657810020700111818046c0040e316021341c0103801818040406c000563284cce080081d8080800800563b606010023115911818040435c02d66
  | 6, 1, 10 => 0x624c02070011180808070d00e5e61eb6810010388187a1a008780e006060116a01038c5808080723400156020201c5403801818042f804621560615802110a83d818d904094020064602002070017180808070600e0060607410210380181804040606400602184b001190018100e0087862156
  | 6, 1, 11 => 0x60741001198018f60404210023164996010010380198693040040e00606010101c1980180808458940200606010103c008c581877040040015606011ba0103801808b804005520060601010010037181001188541e5c60602002070033987a042f8040e8e60601010016db59818222f8040e006
  | 6, 1, 12 => 0x60101001189b580808190000a5c60219426084681d9b4080081c005c64f8101001038c5808080081d1c3e60403802070033981808108780e0061e810100900881818220f8040e0065a0101025008018188c0081c004460c820023200171818040401c6246606010104a00015808081280400de6
  | 6, 1, 13 => 0x3182002000a83d8081a0081c003e606010340718815810010f01c623b63d810260803815808086a804002b60617c02280003d8100100054760f60600462152203d808bb098200215606011c2560081d808080712800056023801c0103a3d88a08070940200606010ac013884581001038001edf6
  | 6, 1, 14 => 0x1e810340103a09832080081c00376020200207003318080804804005c606010be2103801818380081c000f60606402320011180813040040eb763b9841c010380187a1d040040e826070043c07088c5808080081c00c66618641001038018c608008780e3160700400110a83d87a04040700e826
  | 6, 1, 15 => 0x20203807100f98a2080081ca00f6318043c000a911818e3040040e006020200e00028dd80808070bc640060217c02070023987a04040040e0662c06410011900181804190000a4460230c100700015818da0081c004460238810010380181804268040e5e606020021e1980181822040040e316
  | 6, 2, 0 => 0x1e8101001100ad8181333820024a60635010010380180858040c8000561e8103401038c5808730401c62056021341c0103979818040081c00e56022e0ac0103a3d83a080081c403e60604c10010f055808080086c005c606010102500979818040f8840e00606010040100391818045a80450006
  | 6, 2, 1 => 0x98201c010f055808e1070040e006020201c25009798180405004002b61e820021e03a09818e8040040e0060218402000a8ed81c012981c000f60601010e700801818042f804660060601012010011181804038000ac962683802071883d808080480400206021fc10010397980813040040ee66
  | 6, 2, 2 => 0x20201c1c0005581804040840e31606010be07188158e6080081c000f6060103e0119801818040086c004463402002071883d818d9040040e0060999c100e009298a20404004a0156060104a01003ad81888008780e00606011d4250080181804040a0004660602002281883d808e90409402006
  | 6, 2, 3 => 0x318040e312203d808580400436006023000207000e987a042f8040e82606088102500801810010f01c403e606010100177001808bf040940231606010100100275808080081c00cb606011da01038c583a080700400156070043c0700201808080081c62ec6021341c01188558082912804002d6
  | 6, 2, 4 => 0x202002001592187a0404004508e602020380718971818042b0442a056021cc1001000558080807004009d60608810011400180808778045000606134021e0393196804040040e006020200e0060971808080081c00de602020020700019808ab040046400668010100103801818560c80422156
  | 6, 2, 5 => 0x7801010010380180808188540a5c62c8101025008018c604008c42a4462c81052250080187a08008802a0f6228201c0103801818042f8055400606010103f000558f60404024020060e820020718971818040400466316020200207410f98080e0081c623a61e81034250080181804098211a4a6
  | 6, 2, 6 => 0x20384a01003cd818040982002f26060100e00609118080817354022d6438101001190018ce0807004940060204c100e4692981808008002a4e6228200200159718085804004002b606010aca500845808f1098204a0160607c02070003d81804040951400606010102f001b580808071240e006
  | 6, 2, 7 => 0x60740207189118c40407004002b67b8101025008018f6042f8700e006021340207188ed808084200400f6606010102510801818040e01c6244606010102f188558081f0081c403e606010ac0154845818040409524006060101001003d58f613338200207606010102e00bd18080e0080056446
  | 6, 2, 8 => 0x60103e0100055818560087864116020200015028ed87a040407050206060106215029118085f0081c008260204c100e00bc981804440040e316020200e0002b7d858080081c000f6060200207003e5808f8070040e0060602002000a9758f61d2f8040e006021841c0154801808580401c00c16
  | 6, 2, 9 => 0x20384a01088c5818047680450006060101007001198ca13040043c076318101025008c5818040100400fa60203800110a8158184500800564463181010000a81587a1d04004502060615802070893980814070040e006020204a01188ed81804040845000606010be2800015808d52109402006
  | 6, 2, 10 => 0x1605810010380181804750040e0060204c100103bed8580404004001560601010254f0018180404004006d60087800152217180808070f00200606010ac01478558180103844860f6060101001550c58180404234940064f810100103801818041c01c0005602038020718a01818040415402316
  | 6, 2, 11 => 0x60101001003f180808009c4005c6020201c01001b58f604098211a076060581001038c583a08008a0005c6020201c8d250018f65f008780e006020203828001718a2040401ca0056040043c0718921808080701c004660636870010380181001000541e486060100207003ad81808008c8620f6
  | 6, 2, 12 => 0x204c100103a3981804008442a4360700400152203d8081f0081c625c63b820020700171818da0d0040e0067e81010250080187a080087850206020205c01169718b008008780e31606088100103801818040407188006021341c0718815808bf040040e3162c02002000a83d8187f040043c076
  | 6, 2, 13 => 0x3103802000a83d81808090040e00606010260800c05808610081c01006020210801003fd818044409402006020201c017900181804040a06205602185800103801858042b0040e1161e810102500a09808fe070040e006070043c071891181804098040e3a602038a60700015818160081c22436
  | 6, 2, 14 => 0x2683802070003d81804009c4004460601010070040d8084212804005c6061c81001038c580813070040e3a606074022800111808730401c000560602030070003d84408070040e00606010382800111808680401c620563f8201c010f01d8080e0081c0102631038021e038c5808080e0a000206
  | 6, 2, 15 => 0x2160100138801818080081c010463502002070003d808f10982002076318100e3102911808bb09820024a6020204a01100f981804170045a4462c810520103801808130403803016040043c28001718080e48804001560081c6244079718080e008011e15602021aa25008c58080e1280400806
  | 6, 3, 0 => 0x601010010041d858040081c62446021341c01000559ee04040040e006060120c02008c581816040940200606010103f6200181804040840e0060601026088280580808008a0403e60605810180380181804040600015602184b001000558180426894024c6000101001038194d404009a400446
  | 6, 3, 1 => 0x20201c2103801808130403a0a016020a44a01038018d40404004001560642810010380187a04040802a05606368be0103801818010f0a000446350043c0700111818042b0040e1061e81010014e08181804040045b0960624c1001038c58080118854885c60403802280003d8180404420022d6
  | 6, 3, 2 => 0x60101001198018180800878360060c82002000a9718080e0081c010d6160641001038018180405094023164d810100138801896042f8040015606010ac1803845818010f01c00a06060100207004318080812804010b606010100100405818040f81c000560604c10010f1298f6042f8040e316
  | 6, 3, 3 => 0x8801010010380187a04878200207625810100103979818c704094020060601002070004195e04040940200606010100187001858040401c00056060641001038c580808070040101606010be09008018080800a70005c6098201c010f12980801038011e3b606010ac5403845818040d004002b6
  | 6, 3, 4 => 0x2348102500801818da040040e316060100e110290d80813040040e826020214a01001718084d0081c003b60606402000a911a2204070040e00606058102f0380180808008a0625c60c8201c01038c5818190400464316021841c011400180865098204a0160606402070890d808080700466006
  | 6, 3, 5 => 0x4b010020700111808080741402006060108401000ad8b01904004001560601011130380181804040058831606022241e038018080812804624860202002a900171818040c01c6244602021aa01000b58080e59804001560202000150292181804040c86205606010029c0011181804440040e006
  | 6, 3, 6 => 0x21601025008c592668040040e0061e8103e010388198404040040e006258881001038018187d04004002b60216010000a81580888070040e00606010fe0812805808086a8040e316020380207004518180404154020061e8200207101758080814894020063d810be250080180808070bc00156
  | 6, 3, 7 => 0x8a810020700111818040e01c00c96060641018038018100e0087894006060114a01001118080e128046244606011900154801818042f804002b6040040e002717194c04070040e316300101084008c58080e000540a4460601002281891181804040240231635010020718911810010f0c8005c6
  | 6, 3, 8 => 0x216010a50080180808070055400606010ac2f190458087f040384a016310101c25008c5808081781c625c606010020718a818180400aa400446310101c000a8158181a008780e316020201c55008018181d0081c00c960204c100103c598f613040043c0761601010010d8018080807005642d6
  | 6, 3, 9 => 0x6010260800c6d818042f8700e3160207c020700171808b80400462156060123402008018080718814885c60601010010046598608008780e006021601001548018100e008c8000f6021341c070001581808008013a0f60601010018c45d8100103800ba5c60601010010d8c581816040040e006
  | 6, 3, 10 => 0x203802b203a3d808ab04004001560601002074790d968080081c000f63501010070001581804040063c00606010111d008b581804044700e0060b0201c0103801818160400464006040043c07000dd8180103800884e606074be01038c5818040086c22436020380401000ad818010f0c800446
  | 6, 3, 11 => 0x6010260803c8981822040840e006060040e0022175818010f01c00c960203802070048581804178c8001160203a4001038018081304038031b62c020020700139808560081d1e5c60203a3e01038c58b0080087864006060105e07189119a204040040e00639820021e038c581804050040e316
  | 6, 3, 12 => 0x200c1025008018086107004640060617c021e038c5818041280400a0606010100718b0580813040380f2260617c02000a83d8e408070040e006060101001250c58080e12804012360625c1001000ad8d4041280400446578101001038019a004040040015602160102f038c580808070a000056
  | 6, 3, 13 => 0x25810260800855819260401c00c1600030080103841408080e2600e00602158b00103a3d818080081cbc0f6020201c01250c581822040046600692810100103801858040081c004460619c1001038c580808008c8625c60649010010380190e0404004001560601010180d8018080807004622b6
  | 6, 3, 14 => 0x403802072f03d8181d2f80450006020201c018d801808c3040040e31606012520103801818042f87050006498201c01038018080e640040e316060116a0100055818080081c01286061141001188ad81804040bd880060203802070049d818560087822156060105c42008b58ce08070040e316
  | 6, 3, 15 => 0x21601001190c591808070040e00606010102589001808b107004002b606074700103801808080c01c005c60601010010a97981804044a80e006040043c310a971818080089c0e00606010701c03801808080081c6237606010100700489808080081c625a6060100232189118180800800da0f6
  | 6, 4, 0 => 0x28810be010380180808070042a5e60601010211980187a040409402f660204c100103cbd93e040400400156020201c07004898092e070040e00606010020718b258192d0982002076060101001960018092b04094020060216002070023d8c004040240200602020a8070017181804040002a466
  | 6, 4, 1 => 0x60103007001118185f00878500069684c100e0081d810010f0002a3b6060043c310a9118080e0081c01326110200207100f98080877805540060403802310a83d810010f01c00df60601010259880181804040bc36006021a01001000ad81804308040e5e606010108d038c5a6004040040e316
  | 6, 4, 2 => 0x60741001140c59b408070040e006024cc10010380181838008780e00631810020015911818042a01c0044606010101c140c580861070040e5e6020201c8d038c587a1a0081c000f6070043c0008855832080700464006021609a01038018c6080087800156060103425008c58f604098204a016
  | 6, 4, 3 => 0x61dc1001038c58080e0081c0123602160105403801808c3041500e00606010100900801818049a00802316228204a0100171808c3040940200606010ac01089b58180404004e2316020201c32000158180409820022b61e81010014705581804040013a05602160101803801818220400400156
  | 6, 4, 4 => 0x60102608009b9818041280400c964f81010010680180861070046215626838021e038c5818040400436006020201c09008018087304094023160602042070003d8081304038022b60200c100103801968040401c00056023001c01038018a208008780e506060101000234d5808081280400376
  | 6, 4, 5 => 0x601002280032581c0103844620f635010020700325844080081c625c63182002071883d818080087850316040040e311d83d818047680554006064dc100103801818350982002076020205e3200171818451280400446070043c5303801818042109402316060126c2500801808081081c403e6
  | 6, 4, 6 => 0x1a84c100e0081d818040f8700e0060602002330003d80808008002aec61e874100110055818042f8940231639820021e0380181804588040138606010102100055818042f8002a0561e810101c100558081304038026e634020021e038c5a5a08070040e00606010be014e001808080700436006
  | 6, 4, 7 => 0x604c10010a83d8c604040046215606010100702979a7204070040e006060105e320011180865040040e5e606010be01140c580808008c42a3b6318043c0718911808c3040bc0e0063180400152203d80808008cc403e602020020718b7d818570409402006060743e0103801818047680400156
  | 6, 4, 8 => 0x20201c070297987a080081d040f6021840207188ed83a08008002a5c602160102f190018080e12808023160203802000a8e9808084200400b7606010100700305818041c0040e3160202038000a9718080812804013a6060641001001b5808081781c003761e8101001102758080e0084462156
  | 6, 4, 9 => 0x20201c07003058080e00cf00e0060601010320030581835040040e0060202042071897180004148940200506020433b0380187a080087840156060741001038c587a04041240e2060622002070003d818190400462156098201c010a83d8180404004dc0060601010003681581804040700e316
  | 6, 4, 10 => 0x20380253038c58181d008002a446040040e20078f9818220401c000560e8201c01038c5818040e0002a4460601190011900181c0103801000f6020201c013700180808070700e3160202002004e97181804040045b3f60607c021e03801808080081c013e606010113d03801818040400538316
  | 6, 4, 11 => 0x25041c0103801818041280400896060108401000b58080e0081c014060202002331897188a0807004002b60613402072603d81804042940231602020920700171808081280400df6020201c310a81585808008780e00606010c213008558185f0081c005d61a8201c010380188a080081c005c6
  | 6, 4, 12 => 0x18042b0bc2215602184260e008558a20409820020760203802000aa018180404004014360601004010050981804008013a4461e810340700015808010380088cb6060101001548c581804098208e0160204cd8080081d80801000ac885c6
  | 7, 0, 0 => 0x601240010380088e04040384a01000c5e880c020204a0100383008080081c003e71e830081f0081c00e0c020200228000c5c180432820020718b830ac190081c00117061581001038009ce3d040040e0007971c080812804002b2e383008080081c013f72b0201c010f01c00e0c2b020021e19001c090630838020700383008f1040040e007
  | 7, 0, 1 => 0x611410250081c00e0c021580e0008815c180404084020700383008080081c014a700030021e0005488c0c02158102f038c5c0808070040e00a4b81010016d81c625c7020201c01038011ee04340200207000c5c180404520020718b800100e008780e316a38101c910081c00e0c02020020718d19c08086ad140207003800100e008002a0f6
  | 7, 0, 2 => 0x2194100e0081c62e0ca7810be0103801c1934040040e3107b830080800800222b70601162080081c00e0c02538100103801c100e00ac80e0007b80018042f8040e316065340801038c488e000615802070883d818080081c004307b80018040d09402006a6010100103800b8e0c0202002070052dc08f10403802070038f41804040040e827
  | 7, 0, 3 => 0x1e8200207000801ee3d0202002000a971c0808070040e00a9b800181d0400450006060101152038000ae0c02544020700111c1804a8004a60700383008081280440317060043cb20380088e56040040e0007971c180404000401502b810100e0081c003e70003008080e0a000c0c020201c0718815c0004040391a0700303008250080089237
  | 7, 0, 4 => 0x655408080081c00e04a70201c0103801c7a0c02020020718b8300813040040e31700030ee080081c00c04128040e0022171c000c020205c0116b0109a08070040e0070002002071883cb8c0430820020700169c19540204c100103b8f4180103800880f7060104a01000ac88e040401c003102971c960c0202002310ab98c08010380062447
  | 7, 0, 5 => 0x2158100100054b8e0c022200207002ddea804098201c0103bd60080800a600e00716010ac080081c00e0cab810100103801c195602020020718bd3018040081c0044706010102f0380062e0006010ac010885581816040040e0021b8328e0404004500071e81011450081c40e0c0202002000a90dc963d02020020747383008016d81c62447
  | 7, 0, 6 => 0x60100207001124ee0c0215802b203845c7a04045780207003d741804040040e3171e8101001000802ae3d020201c01038c5c081304038020718bd700808070040e00700010c20e008002ac601e810102500801c1804040940231283830ac0103800880f706012b6080081c00f5a020201c0100055c0808070040e00acbd1c0868040040e007
  | 7, 0, 7 => 0x300207189101ec00022ec26080081d81804308040e0021b8120c0812804005c706010ca081280400e0caf810100103d4dc7a0c02158102500b832a008008780e007060100e001881488e000202002310a971818080081c000f5bb8300856040040e3170003008421280400c0c0243c100103801c7a0404006a4070038f41804008002a447
  | 7, 0, 8 => 0x6010ac010384486e0404005640718971c08612b0040e002e398e8e040081c00447000380207000441ed5806010700103801cf60c0e8200207003800c6080081c000f62b1601001038001ef4d4d8101001038c5c180404004002b8bb83008080380212057021841c015901c00e0006020021e140018f60c020203807003800100103800760f6
  | 7, 0, 9 => 0x3d83008081280462e0c0215802000a911c0865040384a01003d801819040040e007ad0101001038c4b8f5806010101c03801c180470020020747b810ac08070040e3170601010db038000ae0ca381026080081dc000c0217c4a01003030085604004643171e83008560400450e3d020200207001e1cf604040950801003800d008008780e006
  | 7, 0, 10 => 0x18c021e0380088c0404038020700209c000c02004621522303008080081c01627061dcc2080081c00f4f020201c01038c5c180404210020015b832a804040040e00706020021e0384462f6106010100103801eb00c0206802070038301001000442a0f700010100103801bec7b1e82002070003deb00c0e820020700383010010f01c00507
  | 7, 0, 11 => 0x6011c00800aa400e000604c10010f01d800040700400110ab03008086a894020070601026081280400f470204c100e0081dc00630202002000ab010ac580400400157b18301001038001ee0c4982002b203801c180483094020022383008080081e3000700030085f008a000c04040385c0103801ec00c020200e0002b8000808008002a3b6
  | 7, 0, 12 => 0xad0300801038c488e0404038020700589c080e00ac80e0008b98c080800ac80e007aa010100e0081c00e0c020040e000890dc00040709404010035941804040040e007020200207000acb8e04040056407000edc0808070040e00b2383008015901c6244730030080a1280400e0c020200e0026015e6868040040e0007b81011450081c00487
  | 7, 0, 13 => 0x216011450081c00e00098201c010f01d8000c0c82002000ab0300856040600e00702184ac580081c00e3d020201c2500801c0813040384a010038101d45640040e007020201c010380062f4406010100103801c0004308040e001db0300808008c80031706010100103802ccf6006010100162001c181602020020700383008080081c01167
  | 7, 0, 14 => 0x20201c01038022ce0c020040e002248dcf608070043c07003830320800ac80e0070601011680081c62f6706010100103801c18042b020a8070038101d450081c00447061341001038c41ef5806020021e03801ca20c020204a0118b92c7a042f8040e00730010102500800b8e002881010010394187a0c02158102f03b8300801038c488437
  | 7, 0, 15 => 0x6012a0080081c62e3d020200e0002971c0856040384a010038300801038005644700074100e0081c00c0c02158100114001c1804040040015b5b800084d070040e316310101d450081c00e0c02384100103801c0004040383807003010102500ac8005c706012d413040040ee3d020201c0114001ed20c02020029c00383010012981c000f7
  | 7, 1, 0 => 0xac030085f0081c00e560c820020700171c195f02020020718b812d413040380207706020021e000c42ae00020201c25008c581822040040e001f38000808070002a0562c81010250081c00e00060101001140c581808008780e007d380018560c8040e1160606410010380086e4b020200207000f9c1804040040e00b6b83008080081ed8007
  | 7, 1, 1 => 0x20040e0018910b8e0c024d0100718815c0808072c80e0002b80018042b01c220560601010070001486e3d06010102f03801c194702020023200383010010f5bc0e00700010d0080081c62c60060104a0100111c18da0400564070039ec1001038001e5c706020021e0380100e0c02022dc2500801ca20c040043c07003830084d0400462157
  | 7, 1, 2 => 0x10100718814b8c0c02159660103801c18040081c00443c3800c6040081c6244606010102500801c8e0483020020700171c003d040040e2007b032be04488040e0071e83008070001488e045c02002070023dc7a040401c002002b810100103802125c7060120c080080056e0c0209402b200111c08560401c00052e39807a04040040e007
  | 7, 1, 3 => 0x653c0813040040ef5806010100103a09c18560c8040e00223cd010010f01c005c706020021e4c01c00f5c02021de0103801c000c040040e0027312c180404005540070202002db03800b8e0c020200207188e9c197002020020718b80018080087864006060101001038028ce4b1e8101001038c5cc74f020040e0022381010d500ac80e007
  | 7, 1, 4 => 0x60101021038007ce0c02020020718dcdc18042b0205e32003830100103800c80f743d1c08080081c00e562c064100103801c18042b01c0005223da418042f8040e0070003008081781c62c0c025a8100103801c180404006e4070038f418042b02002327065c40808008002ae7b060040e002203ded20c020200207acb83008e0040040e317
  | 7, 1, 5 => 0xa3810020700110b8e0c02020037703801c1804830040e002238300808778040015706012a0081280400f4f0204c100e0081dc18040401c00055bb8300808008005644706010102500801e6e0cbb0101001038c5c003d0202002200ab03008010380212447060101001038c6eae0c020200207005d1c0856040385e0700380018080081c005d6
  | 7, 1, 6 => 0x1e81010015901c40e62060101001000adc180400b6c0e0022383008080081c017970018c0808038000ac0c02020020015ce1cf60404038020718b812d408070040e00702158b008038000af340403802070003dc1804a8020a80700380018040f8040e0060001010070001476c00060100e31029118197802020020718bd601804040040e317
  | 7, 1, 7 => 0x6010102500800a0e3d06010100119001c18040081c0044bd38328e045a8040e0072083008080080056e3d06074100100055c96040403802000ab83008080086c004371e83008080e0002ae0c023e0100103801c0004340204a0100303008610400552007a6030081a0081c00e0c9a0043c0700111cc00c020280207003800080e0380022056
  | 7, 1, 8 => 0x25830e4080081c00e0c020204a01088c5cc004040040e002e38300808008cc003e70002002070003c90c0c0202000110a815c002c020200207003032f604040040e007060040e00222001ee0c02020020015901cf63d020200e0002b800021e03800885c602540d0080081c00e0c02050100103801c000c02158020747b180180404004002b7
  | 7, 1, 9 => 0x24d0d008038000ae0c040043cdb038c5c9604040040e312e38001804098204a0160003008080081c62c0c020204a01003d1c7a0c0202002004ebd701804768040e0071e83194080081c00f6306010100700015c180404005640015b830080800dbc0e3171e8101001038016ee0c0202002db00425c18040409402007b3800c6041280400446
  | 7, 1, 10 => 0x202002070010cb8e000202002000a9218000c02020023218b010c334070040e007060101001038c6fae0c02004001522201c0808070040e0097b80018040081c22436000380207001101ec4b1e810100114001ca20404038020718b83008081295402007001601001038001ec0c020204a01590b5ed20c02020020718bdf01804040040e007
  | 7, 1, 11 => 0x2158100e008c800f5806010102500801c1804268200e3102b800c40e0081c000f606012a0081781c00e6006010020700111c0934040040e312e3830080800a600e31706328ac080081c00e0c02022dc0103801c7a0c040043c000ab8f4185f0081c000f70001026080709402c0ca6810100138801c7a0c0202092070038000808070040e316
  | 7, 1, 12 => 0x101c01038011ec0c020200207005fdc08b8040040e0018b80008580400400156258300801038c488e0c0206a8a0103801c19470202002310ab83008fe040040e00706020021e038c488f7e020201c01038c5c18040414c0e0002b9ec080807094020070202002b20380090e0c0400400152203dc1808008780e312638300808008011c157
  | 7, 1, 13 => 0x2184100100054b8e0c02020038303801c180404038020015b8312734040040e007060101001c101c62e0c2b020021e00055c198102020020700383008080081c0102706010100103801c8e045f8204a0103801cc40c040043c0718b83008612b0040e8f70602002070003c7ce000203802000a91181804040040e00c039881808008002a0f7
  | 7, 1, 14 => 0x3010010f0c42ac7b020200e0002971c180404094020040383009340081c62447061341001038001ee5106010102500801c080e00ac80e0022383008080081c0186700188080e008002ad8502020020700171c18040081c004421b83008081280400fa7020204a010017308e3d06010be0100055c0858040056407003811860800ac80e007
  | 7, 1, 15 => 0x601010011981c00e0404094020016971c000426838020700303008081280400ff70216010010380086e0c021584a0103845c9604040040e31283988080e00ac80e0070601176080081c62e0c020204a84008c5c1804040040015a4b8001804040600e00600010c2580081c00c0c02021220100055c180404094036f0038300808008011e157
  | 7, 2, 0 => 0x26c0808008002ac08008780e002e621c18040400401530ab830080103800887073d83008081781c00e04340200207003e9c1804c3820020700392c7a042b02002077a7810020700110b8e0c0202002000a8f9c18040451402a90038329e046c0040e0071e83008081e00400e0c0204c100103979c00040081c62442e303010010f2c80e317
  | 7, 2, 1 => 0xb48300808008a000e0c02134100100055c1985020040e002238117608070040e3170602002070003f10e0404094020718971c19340c82002070038300861008002a4470601085450081c00e0c02020020700625c006a020200207003010c208070040e3171e8300808038008ce001e81010071001587a0c040040e3107b830080812804622b7
  | 7, 2, 2 => 0x10100e008a000c0c020040e00222ddc0019040040e002e3012a008070040e007a603008080081c62e0c020204a0118b59c18080087800152e380096042f8040e006020201d510081c62e7b060100e0002911c08130403802072f3a6c080800ac80e0070601314080081c00e049a0204a0100171c1804040940298003d7018040400554007
  | 7, 2, 3 => 0x2581026080081c00e0c02020020700635c1804c602002070038f418040400462157ae0300808008002ae0c0202002070062dc18040401c0005323830080800802b2157af810100e0081c00e0caf810100119001c1856040040e3107b8300808890040e007060120c250100400e0c02094020016911c18042fd140207003810c20e0081c008f7
  | 7, 2, 4 => 0x60201c01000541eea6258101c0103801c08080081c625c1f383008086b894023173d8303401038001ee0c021581001001b5c18080081c008207b81010250081c003b71e83044080081c00e04040040e00b5971c1804128040e3122381268080701c0005706158021e0380022e0c02020020700435c1804040040015c4380018450409402006
  | 7, 2, 5 => 0x664008080081c00e0c02158100118855c10010f01c00312e380018190081c0044606010ac080081df4e0c040043d5203801cf63d020040e002238101001038031e5c70601010550081c00e0c040043c0010055c080e128040e0008b830100e008780e31706010100103e3800e63020204a0103801c1804044c4020700383009341280400447
  | 7, 2, 6 => 0x16032080081c00c0c02020039203801c0004072cc0207003030086104004500070001010070001490c04700201c0103801c1804c8820020700383008e0040046400706010100103802eae0c0201c000522201c1804040040e00b9b800082500800885c6020201c010380074e5106010ac080081dc084d040040e312e383008080081c005e7
  | 7, 2, 7 => 0x1e8301001140001ee0c02021660100055c00042c0200e0002b580181d040040e00706010102500b6c62e0c02184ac01038c5c0808070040e002f383326040400400157b003008080e01c00e0c040040e3107971ebe870202002070038101145008002a5c700010100e1781c00c0c024181025008c5c000c020205e32003011c0ab040040e007
  | 7, 2, 8 => 0x303401038001ec3d06010102103801c7a0c0217c0e0002b81011960081c005c7060101001ca81c00e0c02134020718911c08080081c005cc23830021e0380062447060101084008005ae0c020200207ca001c00040701c00052230101001038c4b9887ac010100e0081c00e08070040e001883dc1804040040015b238300801038031e447
  | 7, 2, 9 => 0x6010100103801fee0c020204a0118911d4c0c02020020718b8300945008002a4470601010840081c62e0c020204a0118931c1804040002a05223830100103880620f706010100118854b8e040403a8a01038c5c180404004002d15b8300888040040e00700188080e038000ac0c021841c0100055c1804040040e008a383010010f01c01097
  | 7, 2, 10 => 0x3103008081280462e0c020200207188adc18041c00564070038300808038000a3e7310300808000540ae04043544a0103801c00045c020020718b1440808070040e0070003008080e0002ad9706010100103801c08080700400310ab810102e6a89402007020201c0103801f4e7b06010104903801c180800879b6070038101001038005a5c7
  | 7, 2, 11 => 0x1e874100103800b8f69020201c0103801c7a0c02020023300383008080081c019a74d810100103802d6e0c0202038b203801c7a04040700e002e398018040d0040e0073001010254200400e0ccc810100103801ec00c040043c07003d601804041240e0070601010250480400e0c024d01001000adc1804040040e00cc3800181d0400400156
  | 7, 2, 12 => 0x60101001a901c62f7e020201c0103801c08080081c00642e38301001038c4a00f7021841c010380062e00020200200159718180404578020718b83010010f01c004c706010ac010380074f9b02020020700171c18040400440310ab83008080081c62d673003008081280462f6006010103f03801c181d040056407003830084d0401c00057
  | 7, 2, 13 => 0x60101025008022ee0c3282002070003deb40c02020029c003830080812805643171e830ac080081c1ee0ccf0101001038c5f320404038020700380008080700464006060120c020081c00e0c020040e0016911c1804a802002077d3800180404004009d6020201c0103802fae0c020200207ce801c1804040073807003830080801004002b7
  | 7, 2, 14 => 0x601010010380340f47020201c0100055e9a040400400152e38f408080e01c00207002d008080081c00c0c02022400103801c7a040409402071038101c015914c0e007060101001038c4f0e000611410010380187a0c020200e3102b83008088f8040e317020204a010017310e0c0202002b203a3dc00d00202002070030333e04040040e007
  | 7, 2, 15 => 0x651c08560081c22e00060100200159118180405094020700383336040081c004473d8301001038c41ee0c02020023128055cca08070040e0007b830ac19040040e3171e8303a010380088f9e020201c01038c5d3e04040040e001d38300808a28045000700030be01038001ec3d0e820020700081c7a0c020700e002238300808038000b887
  | 7, 3, 0 => 0x60109a0e0081c62e0c0982002070003dc0008070043c000ab0101001038011c5c73181010010380062e0cd10101001038c5c0059020204a0100303118080081c0164706010ac08038c40ae04040040e00188edc08615c020020718b8f418042b020021571e820021e03800b8fa106010100103801c180404094020091b810d008a28040e007
  | 7, 3, 1 => 0x60101007002080ae0c040043c070010dcc604a28040e0022380018042f804001560653408010005488e0c021584a0100045c004b0204c100103b5340808070040e3170601010010380348f4702020020718971c180483020020718b8334604040040e007020205c2500800b8e0c02158102f00055c180421005640700383008610400464007
  | 7, 3, 2 => 0x20201c250080056f69060116a0103801c1804098228a0103b95810010f01c005c706010102500801ace0c020201c25008c5c18048d0204a010038326808008780e3171e83008612b0040ee040403aa20103801c180404038001502b8201c010f2c80e00700030ac010f01c22c7b06010340700015c7a0c0202002aa0038f408080081c403e7
  | 7, 3, 3 => 0x6010ac082a80400e00040043c0718971ac00c02020020718b8001001000541e5c61e830021e0380088e043f8201c01038c5c1804040040e31bd3810102500800625c71e820021e0380040e0c0217c02b203801c1804040040e00d2b830081a0081c00b770606410010380062e3d0403802070003dc2608070040e0007b830080812806a4007
  | 7, 3, 4 => 0xa6010100e0081c00e04098201d450081dcf63d020203807003830082e1280400447020204a010380090e04309941c0103801f37300202002070038300801038011c447020201c016d81c62e0c020219001038c5c1804040074c07003810100103802925c70003008080081cbcc0c0204c100100055c08080081c008f2e394418080081c620f7
  | 7, 3, 5 => 0x27c08080081c00d4702038020700045eb83d020200207103958100e0081c000f7061581001190001ee63a3810100103801c08080081c005c1f38300808038c40a5c70601010d71280400e7b1e874100103801c19560202002000abe6d3604040040e007a381010010380076e0800ac80e0007971c1947020040e3122380018040401c00466
  | 7, 3, 6 => 0x601162080080056e04040380e0018815c08080081c005ca53800180404004006d606010c2130081c00e3d06010102800015eba0c0202002000ab830ac010f01c0044700010100e0081cbcc045c0200207000e9c7a040403802000ab810260807004001570611410250080056e04040040e00a9971cf63d020680207003810102e6a8040e007
  | 7, 3, 7 => 0x601002070023c88e0c024b8100103801c0008008780e001db00018010f01c624460003002000a9101ec0407094020700111c18041280400312239800808420040e007288300808008c42ae0c040043c07002ddc084d040040e002e3800100e0081c620f606058ac080081c00e0c02020120103801c0858040940207003811c0b8040040e007
  | 7, 3, 8 => 0x2184260e0081c00e62020384a0103801c000e008780e0008b010100e0081c01a87065340808008a000e60060101001038c5c0063040043c070030300899040040e007b4dc408080081c00e562c020021e03801c180404094020084b8300808d3894020070601002070011292e0006010340700015a9a9b0202002000ab83008088409402007
  | 7, 3, 9 => 0x1e8101001038c4b8f5c02020020700171c1804040043607003830080812805b60070003044080081c00c0c020040e00220f9eb4040400400152e3810100103802b25c706010100103ea800e042b0201c0100055c08080081c00201f383008080388062057d483008080081c00e0c00ac80e002203dc18042b0bc0e0008b8f40861070040e007
  | 7, 3, 10 => 0x60101001038c486e0c02184ac0119001ec60c040043c070038120c68040040e007b003008081280400e0c02134020700111c0906040384a01003d3018046c0040e007060101001038c756e0c040043c0008855c00040403802310ab1ec7a08008780e0071601010010380086e001e810100103a39818040081c0153223832fc040400462157
  | 7, 3, 11 => 0x10c20e0081c62c04558228a0103801eb40404038020718b83008080081c012374f810c2080081c00e0c020200e3128015c1804040940200263810ac080081c625c79a1a010010f01c00e0ca7810ac0103845c7a0c2b064100103b8300808a2804640071603008080081c00e001e8103401038018080807005640718b810c256070040e007
  | 7, 3, 12 => 0x2020020700208b8e049a02002070037dc000c04004500007b53c08080081c625c70601010250080270e0c02194100700015cf63d0217c0207003832a0080081c000f71e83008560401c0ae0c020205c01000adc00590202002070030f418040081c62447ae03008010380088f5a0601002000a911c18040081c0159223d8018040400450007
  | 7, 3, 13 => 0x601234080081c00e04040040e00b2171c000c02020420700300018042f81c000560661408080081c62e001e810101c03881818932b0200207003904180404094020070601011ad0081c00e0c02184100118855c0068040040e0007b0309a08008780e31706010102e128045ae0c0202003ac03801c18049a0940401003810102e0081c005c7
  | 7, 3, 14 => 0x60200207001401ee0c026c0100103801cf604040040e001f380008080081c00ec63d8300808038c40ae9b0202002070054dc180404004003115b8300808128040040702194100e038000ae001e8741001038818180404006300015b83008081280401af7065f810010380292e0c02020020700359c180800878a60700383009ae040040e007
  | 7, 3, 15 => 0x3d8f408080081d04e0c024d0101c03801c00630081c004407b0300808128045a317060109a010380086e0cd8810100103801c1804040040e315bb830100103844620f706010ac011900022e3d020204a0100171c08080081c00312e380008bf0409402006060101151008c42ae3d06064100103801c18042b0040e31223810100e0081c002b7
  | 7, 4, 0 => 0x18c08080081c62c7b06011100103801c1804170040e002238128a0103800885c70607668080081c00e042b1601001038c5c18040081c0082223832be04040040015730010100e1280400f4f020200207000edc194f020040e3122383008130401c000571e810ca080081c00e043284c100103801c0004040040e311db03008082a2c80e007
  | 7, 4, 1 => 0x601002070059088fb206010100103801c08080709402b200380018042b0940211600010101c03800b8c0c020204a010010dc7a040400450002e3d3c080e0081c001173d820021e03800b8e0c0202030070010dec00c020205e0700398e9e04040040e007000101c010384462c000604c10010383d81804070040e0047b8f68e04040040e207
  | 7, 4, 2 => 0x20201c0103800f0e3d06010100162001c08080081c00312439ec7a04040040e3171e810100e038000ae04098201c0700015e720c020200207003810ac0812804005c7ad0300808008a000e000e820020700171818049a0204a0118b80018040400466006060101001001402ae0c228200207000adc7a0c6d0200207003800080e0081c003a6
  | 7, 4, 3 => 0xac0301001038001ee51020200207000f9c00040409402312e314418040401c62057258f40808008002ae001e820021e0388180004040002a052e30f4180412804004470018c08010005488c0c020040e0018911c000c0c820020718b0002608070040e0f606012a0560081c22e0c0202003b303801c7a0404094020010383008080084462157
  | 7, 4, 4 => 0x24d0d0080081c62e04042c80e0002971cc60400ac80e0022383008e004004001570601011b40081c00e0ca6810100119001cf608070040e0007b800180409820021560657c08560081c22e560c8201c0103801c180404094040118b8300808008002a3a7061583208008c800f63060101001038c5c18042683802070038300808d38040e007
  | 7, 4, 5 => 0x6010ac0800b1000e0c0204c10015901dc1804db0204a01003810ac080701c00057da83008080081c00e0006010380700111818042b020640002b83008080081c636b7000300808178002ac04070040e0018911c1804044744a010038f41804008a0004471e83008080480400e7b060043c0700111c7a04040045000103810b0080081c00317
  | 7, 4, 6 => 0x60200200188541ee0c020205eb203801c0004040380e3102b010fe08070040e007000300861098040ec62020380207000c5c000c0222002070030120c08070040e00706020021e03800c8e0c040040e007d03dc0004098201c010ab03008561280400447020201c010380212e001e810100103a0981804040067807003800181d0081c00446
  | 7, 4, 7 => 0x204c100e00ac80ef4702020020700121c1950498200207003cd0100e008780e0071e83008080081c86e0c0202003b803801c00040409402001db010100e00b6c0e007000300825008c488c0c04006de070003dda14d02020020700383008080081c63b77060200207002001ee00060100015029118a20c040040e0007b83008081280400b77
  | 7, 4, 8 => 0x3008561781c22c04040380207005e9c00043084c1c0103b0300808a28046215706010102f0380086e04308380207000e9c7a0c0217c380700383008b2038000a447000101c010380100c00060101055008018000407094020008b03008e02b0040e1170601010012981c62e00318101025008018000c0202002b216b010ac580409402007
  | 7, 4, 9 => 0x288300808008002ae00040043c07001218000c04004640007b1ec0861070040e007060043c070011100e7b1e810102500801e8e042c02002070038300941040040e0070601010010380280e042b0205e0700171d3604040040e0018b811c061070040e007000101001038807cc04040040e002e6e5c7a0c0e97c0207003d8018040400464007
  | 7, 4, 10 => 0x65c408080081c62e0c0e8200207000f9c000c0b020020700358c1804040940200706010101c038007ce4106010100103801cf604040040e312e3d8018ca040040e00700030084d0081c98d34040040e0007971c180800a600e0007b8300808008002a8070601010180081c00e0c020205c01038b5c18042b020021b003d1c080e0081c00447
  | 7, 4, 11 => 0x1ed3c08080081c40e0c021084a0103801c18042b0bc0e0022383009500401c000570601026080092800e00070043c070011181804171084a01003832fc0404004001570016010010f01c00c0404006ee0700171c0934340204a01003da4180404004001571e83008080080056e4b0202002000a971c19500c820020700398a8e04070040e007
  | 7, 4, 12 => 0x601010010380086e7b06010020718911c1804268204a0118b80008680401c000560601003720380088e0c020237401038c5c19340081c004407b800c40e008780e006ae03008080081d1ce3d0617c021e03801c08615c158020700383008083f0040e007000300808140000ac60020201c0103801c1804040040e00d5b8300808778040e317
  | 7, 4, 13 => 0xad0300808008c800e0c020200e0028015c18042f894020700392c1804008002a4471e8303a080081c62e04098201c0125001c180404008020016b830080812804a600700030e4080081c00c4b020201c01038c5c1804045440e00b2383010010f0002a44702158b0081781c00e3d06010101c038c5c18042b020020015b8302667040040e007
  | 7, 4, 14 => 0x18c08070001488c0c023b68a0103801c0808070040e0021b83008560401c00c170601010011900086e0002020020718971818040401c223102b83010010f01c003e73103010010f0002ae0c02020020718991c000c02020023115b0000207001101e5c60666c08080081c62e0002021aa25008018a204040040e312e3830080800eec0e007
  | 7, 4, 15 => 0x602002db038c41ee7b020204a0100171c184d040043c070039ec08080081c625070003008130401c0ac000219426080081d808560400464002e39ec1819040040e0070601010010380378e0c020204a0100509c093404038020718b83008080081c007070601010020081c62e0ca3810100138801c266704038020700380018042b00464116
  | 7, 5, 0 => 0x60101001000acb8e0c020040e3122201c18042f8040e001f3830080800ef40e317288300801038c488e0c02022a20100055c0004008002a442e3030080824ac80e007020384a020081c00e7b1e810ac080081dc000c02418040100303008bb0400400157060136c080081c00e0ca6810100118855c1804040940200c23df808080081c625c7
  | 7, 5, 1 => 0x601010421280400e003d810be0103801808015901c00442e3d6018040401c000570601034010380104f85020201c0103801f7c0c020204a010039ec18da040040e007000300801038c488c001e810102500881a9e04040040e002438f41808008780e31702184100e008002ae3d0602002000a83dc0004040040e312430000813040380e056
  | 7, 5, 2 => 0x30087f040040ec042b0200207000ddc000c020284a010030300813042340e0070670408080081c00e0c0202003c003801c1804040b84a0118bb401804040040e007060200207189101ee0cdf810100103801c18042b00464002239ec08080701c0005706020021e0380310e0c040040e312603dc08bb0403802000ab8f418040081c00c97
  | 7, 5, 3 => 0xa7810b0080081c00e04040384a01000b5d680c020200207003810100e0081c00b770601011c30081c62f5806368100103801c003d0202002281030000858040040e31606010101c0380062e4b06010100114001c18040f8040e001f3832fc040081c62447c0810100103800b8e7b060104a0100111c1804040040e31e13800188c040040e006
  | 7, 5, 4 => 0x1e830085f0081c62f5c06010be0103801c180404004002015b83008081280400647021841001038c4b8e0c020200e007d015c18040d0040e0018b830ac08008780e31702158b008008c800e7b0204c100103801e9e04070040e00223830ac08008002a0f70601268082a01c00e00020380207189118c40c040040e3107b8303a080081c00317
  | 7, 5, 5 => 0x601010910081c62e049a0201c2500801c7a0c0e82002280038300808008c49815706010116f038000ae62a78101c0103801c000c04004621507b010100e128040e3170601010070001500e3d06010101c14001c00043f8201c0103b14418040401c000570204c100e4681c00e00310101c01038c5819c40202002070038300808000c42a057
  | 7, 5, 6 => 0x20201c0103801ccf9b021a0100103801c00040400450002e30003208070040e0060602002b2038c41ee000606410011900180950040040e002e383009c6040040e007060201c010f0002ae7b06010020700281cf60c0d0043c0700383010010f01c0082702022a201038c4b8e5906010102500801c180404004621522383009c5040040e007
  | 7, 5, 7 => 0x1010250080090c0c02184020718911c000c02020640002b0300825008008880706010114500aa800e0c02184020718931c009b02020020718b02002070003cb9887af810100103800b8f4d020200207003b1c0868040040e00323cc29e04040040e007060101001038c47ce0c020b8840103801c09065c020020700398818040400462157
  | 7, 5, 8 => 0x20201c01038031ee04832fc102500801cd4040081c004440383008612b004001570202002070017316e0c02544020718911c1808008780e312e38328e0404005380070651c081a0081c00e0c04004001507971c180404005340718b830085604004e2007020201c0103802d6e0c020200207006ddc09340401c00052e383008084c01c00057
  | 7, 5, 9 => 0x101c250080088c00530101c0103801800600202108010030109a08070040e317ad0300808008c42ae04040040e001d171c0808008002a5cc438201c010f01c003170003008011400088c00060101009008018006a020040e002230300934040bc0e00700010b0081280400c3d06020021e14001eb03d02020020710383009500081c00447
  | 7, 5, 10 => 0x10102f03800b8c000601002070028187a0c02158101c03b8f418042f894020070003034010f01c00cd0020200207005adc09502c0200207003812a0c3040040e00706010be010380062e0c2b0040e000883dc000c0204c100125327c1804040040e0073d83008080080056e0470020020700171c195f020040e00223d701804040040e317
  | 7, 5, 11 => 0x60101001e401c62e000604cce080081d8180800d480e0007b8001804040043600606020021e0388062ea606010100100055ebe042c02002070038300808cb0040e007060200200100541ee0c0403802071883dc7a0c0e958100103b810100ea2804001570601268070001488e0c0202002070071dc1804040040e00c23800c4040709402006
  | 7, 5, 12 => 0x601011c90081c00e0c020040e0022435c18040409402001f392c7a040081c0044700030085f0e01c00c0c02381900103801c00045c02002000ab000080700014885c606010102e008005af5802020020700171c7a0c0217c0228003800081304038024a6060101025008027ee0c0215a8a0103845c100103800620f2e383008f10409402007
  | 7, 5, 13 => 0x6010100e008c42ae0c02134102500801c000c020bc0e00223011e20807094020073d830081a0081c62e0c020205c01038c5c0808a28040e312e3811700800ac80e0071e83008080081d1ce000999c100e0081d8c604128040e00223da47a04040040e20706011c0010380088e0c02158020008855f7c0c020200207003800181d2f8040e006
  | 7, 5, 14 => 0x2020020018854b8e0c020216601038c5c19470217c0207003811c058040040e00706020021e038c4a0e04040040e007d171c1990020040e00223810100e0081c002d7258300808008c800e0c020200207e5001c1804588204a0100383008130409402077060101001140007ce0cc98101001038c5c18040457802000ab83008086d81c62057
  | 7, 5, 15 => 0x1e83008081280462e0c0202002000a9e1c18080081c010907b8f41804040002a05700010b0081781c00d5806010020700111d4c04308380207003830ca08008780e0071e830080800a7000e3d0615810010f01dc180103800624407b8f408bb040040e007022ec26080081c00f5f4d810100103801ca204040040e002e38333c040400400157
  | 7, 6, 0 => 0x61583208008002ae000617c021e038018000c020200e0060b03009450081c62447cf010100e008002ae0c020200e3102911c18042b020380700383008081280401887060101007189300ae3d0e8201c0103801cb20c0202002070038339604040040e007b4810100103800b8e3d020201c1c03801c180430838020718b81026080709402077
  | 7, 6, 1 => 0x60101001e681c00e04040040e00be971cc6040451402070039ec1808008780e3170657c0808009c400e0c0202003cc03801cca08070043c07003810100e0081c0064706074ac080081c00e00020201c01000adafc04040040e002e383010016d81c000f7060103e080081c00f9b020201c0103801c1804040040e007db81011450081c003b7
  | 7, 6, 2 => 0x601002070011228e00060741001038c58a20c020040e002238300856040002a05700010100e0092800c0c460228a0103801c1804008006215223810c2b80400400157310300808038c40ae0006010101c038c5818040081c00fa2238000808008c8005c61e8300808008a062e000601026084681dab80c0202002280038101d450081c00117
  | 7, 6, 3 => 0x300808188540ad4d020201c0100055c1804a704c100103bd1c0808008002a5c71e830084d040040ee0ce8010100103801c18042b020020747b8302608008780e007020201c0103801f6e00060103401038c5818040473c020718b83008080081c01ce7001ec0813040040ec0c11010100103801ec00c040040e0007b83008560409402317
  | 7, 6, 4 => 0x6010100103803a6e0c021581001038f9cf60c020684a010038120cbf040040e0070601010250080104e00061141001000adba40c0202002070038f41804040fc0e0072c8101025008005af6906010020700111c18080081c004c07b800ce08070040e0065a01268080081c00e000204c100e4681d81872040040e003c38300808e88040e007
  | 7, 6, 5 => 0x202002070017340e0c0202002000ade9c0004040040e002d3030ee080081c003a71e83008080081eb2e000601002320011187a08070043c0700384c100e008780e007060101001038c6dae0c020040e00225f5c18042b0200207a9b83008085901c6205706013a8080081c00e0c0215810a500801d6804040040e00323832fc040081c00447
  | 7, 6, 6 => 0xa3810100e0081c62e0c020204a018c001e9a04040040e312e3810100e17094020070601010c8008002ae5106020021e038c5c1804070040e001d3810100e0081c008e700020021e00054b8c0c0202003d603801ec00c0202002000ab83008560400552007000101001038006edd506010100103801c0808038000a5cc438129c130403802077
  | 7, 6, 7 => 0xc020204a0118971c000c020040e0064b0f418080081c005d702022a20103800b8e0c02020001502971c10010f2c80e002e3830080800800981570651c08010005488e00021601001190018000439820020718b0300856040fc0e007
  | 8, 0, 0 => 0x3008080081c015970651c08080081c002081e8300856040040e0083d83008080081c008280003010010f01c005c7060101001038006250800030084d040040e00731030080800ac80e0080003008610081c00447000013604040040e0060003008080081c015370601010015901c004480003008080081c003e700188180404004001570651c08080081c005c80003010015901c000f7
  | 8, 0, 1 => 0x653c0856040040e008060126808a28040e0080653408080081c016b8000300856040040e3170003010010f01c0020700030100e0081c000f70657e8e04040040e008060101145778040e00806010c2080081c008f83d83008080081c00318ad030080800ac80e0080003008080081c018871e8329e04040040e008000f41804040040e317005701804040040e0070056818040400400157
  | 8, 0, 2 => 0xf4180404094020070003008080081c0031706010100e00ac80e0083d8328e04040040e00806614080800ac80e0080003008080081c01647000300808598040e007000332604040040e0070003008080700400157001ec18040d0040e007000300808170040e0070001011450081c005c70003008080081c00827000329e04040040e3170601010250081c001185312c1804040040e008
  | 8, 0, 3 => 0x3008080081c4031706012a056040040e0080000018040409402316000001804040002a0560000018040d0040e00600030085604094020070018818040401c0005700010100e0081c00317000f4180404004500072583008080081c00788001ec1808008780e0070653c08080081c005c80003009450081c00447000300808038000a4470003008080081c625c7000300861070040e007
  | 8, 0, 4 => 0x601010015914c0e00800030080812804005c70003008080081c62507060120d34040040e0083d8f41804040040e0080051c0808070040e0070053408080081c005c706010c2080081c003180601010250081c002b80666e9a04040040e008b48328e04040040e008065340934040040e0080003008085901c000570657c0856040040e008060101025420040e0080653c08080081c00208
  | 8, 0, 5 => 0x12c180404004001570003008081280400207001ec1804040040e3170003008080701c0005700010ca08070040e0070003268080081c000f70000018042f8040e006000329a040081c00447ae0300808a28040e0083d8300856040040e008000300856040bc0e00700000100e008780e00606011c056040040e008000300865040040e007000f418042b02002077ac0f41804040040e008
  | 8, 0, 6 => 0x180103800880f6001441804040040e317000000808008002a5c6000300856040040e007005741804040040e007000f40808070040e007000102608070040e00706010102ea28040e00800032ac04040040e007060120c08128040e008b48f41804040040e00825830080800ac80e008000f41804040040e007000300813040040e007000001001038001e5c63012c1804040040e008
  | 8, 0, 7 => 0x3010010f01c00117000000808070040e31600032fc04040040e317001ec180404094020070601010250081c004480056808080081c005c700010ac08070040e00700030085604004640070601011450081c003180001010015901c005c7000001804040040e3160651c08080081c00118005353604040040e0070653408080081c01538ad0300934040040e0080601011450081c01648
  | 8, 0, 8 => 0xac1ec1804040040e008b18300934040040e008000000868040040e00600032be04040040e0070000008080709402006000300950040040e007000300808a88040e317000300861040040e31706010c256040040e0080056818040081c00447300300808128040e0080003008015901c00447000001804008002a4461e8300861040040e008310300808128040e0080053c0808070040e007
  | 8, 0, 9 => 0x30100103800620f70000008130403802076ad03008080081c015981e8300808a28040e0080003008e0040040e00700000180409820020760003008080081c003a70012c7a04040040e007000000808038000a5c600000c6040081c004460653c08080081c001180003008080081c2231706010100e128040e008a60329e04040040e0080003009340401c000570653408080081c00318
  | 8, 0, 10 => 0x6010c2080081c003a80003008080081c00807001441804040040e00700030080812804001170003008080080062157258300934040040e0080003008080081c00fa706010102e00ac80e008000300808a28040e3173103008080081c00318001ec0808070040e00706010ac08a28040e0080601010010380062448000001804038000a44606010100103800624c8005601804040040e007
  | 8, 0, 11 => 0x1268080081c005c7310328e04040040e008000000808070040e0060601268080081c006480003008080081c017d70666c0934040040e0080601011450081c005c800032fc04040040e007ad03008080081c003180651c08080081c004483d8300861040040e008005a41804040040e0070012c08080081c005c70601010015901c0031806011c061040040e00800030080800dbc0e007
  | 8, 0, 12 => 0x329a04040040e31700000180800878001560003009340081c0044706010100e0081c00318065340856040040e0080601010250081c002d8ae8329a04040040e0080651c080800ac80e008001881808008780e0070601011450081c00208a61ec1804040040e0082583008080081c008e80012c18040081c00447000328e0404004001570003010010f01c004471e8329a04040040e008
  | 8, 0, 13 => 0x66168e04040040e008005301804040040e007b00300856040040e00800030080800b6c0e317060101025010040e008000117608070040e0070001010250081c005c700010c208070040e007000f418080081c000f700030080812804002b7000300808a88040e00700000080103800885c60003010010f2c80e007b00f41804040040e0080003008bb040040e00700030080812a1002007
  | 8, 0, 14 => 0x1881804040040e317ad0f41804040040e00800030100e008780e0070653c08080081c00448ae12c1804040040e0081e830080800ac80e0080003008080081c624470003008250081c004470003008080081c624c70000018080081c620f60003008080380062057000f4180404004001573d8300808a28040e00800030ac080081c000f70651c0808070040e00806011c008a28040e008
  | 8, 0, 15 => 0x300808008002a5c700010100ea28040e007005681804040040e31700010100103800b988706010ac080081c0043800030080800ac80e3170003008612b0040e007ad0300856040040e008000301001038001e5c70657e9a04040040e008aed681804040040e008000300906040940200706010ac0800ac80e0080000018040400462156310329e04040040e0080003008560400400157
  | 8, 1, 0 => 0x300808af0040e0070003008080080040157066169e04040040e008000300808070040e31700180180404094020070601268080081c003180003008560081c0011700188180404094020070003008080081c002b73d8329a04040040e0080000008b8040040e0060601010015901c005c82583008080081c003180003008081280400447002981804040040e00700030100103800400f7
  | 8, 1, 1 => 0x651c0934040040e00806010102e128040e008001ec18080081c000f7530300861040040e00800030ac19040040e007006780808070040e00706012a00800ac80e0080003008080081c00787000f418040401c000570601010015901c002080003008081280564007000333c04040040e00700010100103800625c70651ee204040040e00800030080800d480e0070653c0808070040e008
  | 8, 1, 2 => 0x5801804040040e0070003008080081c017a70003008080709402007301ec1804040040e008000326808008780e00700030080800b6c0e0070601010250081c003180601011450081c001180000018040401c62056005340808070040e0070051c08080081c005c7000300906040040e0070003008080081c010970003008560401c00057000300801038006244700010c2b8040040e007
  | 8, 1, 3 => 0xf408080081c005c70651c08080081c014980651c0808488040e0080003008080380040057258300856040040e008001801804040040e007060120c61040040e0081e8300934040040e0080000018010f01c0044600000100e0081c000f6258f41804040040e008000300808038000a5c7ac030080800ac80e008000328e040081c00447ad1ec1804040040e0080000010010f01c005c6
  | 8, 1, 4 => 0xf418040081c004470666e9e04040040e008000f408080081c00207000000861070040e006005680808070040e00700010ac080081c005c7060101001592600e008000300934040040e31700010100e00ac80e0070000018042b0040e1160003008080081c00437b4d681804040040e0083d83008080081c00b78060126856040040e00800000080807004001560012c1804040040e317
  | 8, 1, 5 => 0x329e040081c0044706010ac08128040e0080000008080081c003b60000018040081c6244600030080812804002d70003008080081c00b7700030100103800220f706010c20800ac80e0080003008560081c00447001ec18040401c00057000330a04040040e007b19ec1804040040e00800030086104004001571e8300808128040e0080053c08080081c005c70000008080081c625c6
  | 8, 1, 6 => 0x126868040040e0070651c08080081c003180601010015901c001180003008081280802007a65681804040040e0080058c1804040040e00700000080812804005c606012a134040040e0080003008080080022157001ec7a04040040e0070003009340409402007000300808128040e3171e83008080081c003e800000080e0081c0011600000c604040040e00600010ac58040040e007
  | 8, 1, 7 => 0x1ec08080081c005c706010114500ac80e0080601010250081c00208000300808a280400157000001804128040044600030084d040040e317310300808a28040e0080003010010f01c00317259ec1804040040e0080000008080701c000560003008080081c018f70601011450081c004480601010250081c005c8ae0f41804040040e0080003008080081c016b7060101145640040e008
  | 8, 1, 8 => 0x653c08080081c003180000008080081c005c6000300808038002205706010100ea28040e0080003008080081c0064700000180404004002b6000333604040040e00706010ac080081c00318000f4181d040040e0070012c0808070040e007000f41804040700e007001ec18040081c004470601268080081c00fa8000007a04040040e2060003008080081c002d71e83008080081c00318
  | 8, 1, 9 => 0x6010c334040040e008000328e04040040e31700030080817094020070601010015901c0109800030100103800880f70003008080081c008e706010100103800625c80651c0856040040e0080000018040081c00446000f41808008780e0070000008080081c0048606534080800ac80e0080003008010380088807000329a0404004001571e8328e04040040e008000126808070040e007
  | 8, 1, 10 => 0xad03008080081c017a8000300808008002a4470003008080081c014970003008080081c008f7000001808008780e316000001808008002a0f600010100e128040e007000300808128040031700000c404070040e006000f418042f8040e00700010c2080081c005c700030ac08008780e00700000080e0081c004460018818080081c000f7000000858040040e006
  | 9, 0, 0 => 0x601011450081c00e0c02020020700045c18043082002070038000808070040e0060003008080081c00c7b06010100103801c1804040040e001038001804040940200606010100103800b8e0ca7810100103801c000c02020020718b0300856040040e0071e83008080081c00e0006020021e038018194702020020700383008080081c00317
  | 9, 0, 1 => 0x180404094020700380018040081c0044600010100103800b8c0c024d0100103801c960c02020020700380018040401c0005606010100e0081c00f5a06010100103801c1804040056407003800180404004001563103008080081c00e0c02020020700111c000c040040e0007b0329a04040040e007
  | 10, 0, 0 => 0x1804040040e006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xccb038eb8ae333aaeac936745bf513ec3c0fddb03c3ffff0900ffe40a0fbbfe4da6e90abb00f0000e83fc00c13c3f0224fc3c2aeac9369ba42ae
  | 0, 1 => 0x3dbfc006fd7fc8ff0041000200ccb038e80a0003bfffffff1000200c07c0007a1ff007c8ff004f83fe00cdbc3fea2e902bbc8ff004fc3ff00
  | 0, 2 => 0xc57c3f27b5ff7c7fff0fc9ffe40f1334fc714751ccc7ccfffc4f038ec0fbbfe4da6e90abb15f0fc989640f1a22b0012609080299ac6cd9864251
  | 0, 3 => 0xf23fc013f1ffd4704f090089240a0fffc24026e9028304f0fc089240a0ccf03bef8be337fc8ff004f038e00fbbc2403fe9028315f0fc9897f0f1
  | 0, 4 => 0xc13c2403b5ff7c43700ffb67dbdffcdbc3febaeff3f9985c6cc701be50cdbc3fe81100407fff0900ffffdf1c13c3f03b5ff7c6aeac9361000200
  | 0, 5 => 0xc13c240224fc283befcffefbbfefe89a824ca2e902bbfffffff10402513243c0145100c07c8ff00412c020ff23fc012609080332c0e3a82a008e
  | 0, 6 => 0x3beff6bb32c003a028000efffc3f27ffff7c715f0fc9ed7fdf1ccb038eb9bef77f22c0832e2b8c8e5454db25916f54667a39338fe41af
  | 0, 7 => 0xc13c3f0224fc2800000000645bd51fffffffe6e90abb36f0ffa8bbf0fe0dc03fefbfff7fc330003b02c000f3e83c0f9da03c3bc8ff004f83ce00
  | 0, 8 => 0xc9bc24ca2e902b8fb0f03f128020effffe417ff90e843700ffb03c00ff04401b24010014788fc004f83fe00fffffffc5100c04c90f0051000200
  | 0, 9 => 0x334fc714741cc80000f036001bf0ef67fdb37f1ffd454053000641bd00fffffffe64fcbc322c083282a008ec13c3f0224f03800000000ec3fd00
  | 0, 10 => 0xfffc2403ff90687eeff936ffbffaec9bc24cbaeff2bb04f0f00893f0e0e23b0013e0f3800cd3f1c51d44220fffffffdd16fd4551536c90000000
  | 0, 11 => 0xf23fc012609080011006c9645bd510003dbfc00008380000000efffdffccb038ebbeff7f80000000ed3fdf0fffffffe6e90abbeeff9361000200
  | 0, 12 => 0xfbbc24026e90283cdff1c51140231febff8fbcae3b3805001c10140031fffffffc4f00bffffffffffc3ff00f33fff13f4fffc3ffffffffbbfefe
  | 0, 13 => 0xf33fe4126490a8333c0efbe6fbddf330fc410741cc83eeff93692a028ecdbc3febbfff7fffffffff13802aeccb038e80a0023bfaffe3e1000200
  | 0, 14 => 0xfffc24efff902bfc8ff004fc7ff01330fc710741ccc0fb0f03f7680f0ef67fdb344000803fff0900ffe4dafccb020cb8ae3238370093203c00ae
  | 0, 15 => 0xf67fdb35d16fd4704f0fc08d7f1f1ffffe417ff90a83fff0900ffe40f1ffffffffcae3b3b36f0ffaebbfcaec13c3c0224f0380000000066c0d0f
  | 1, 0 => 0xffffe4d84000803ddfffcdfd7fff1fffc24efff936bf36f0ffa0000000fffffffc4100806aeac93692a028efbbfe4d84e00ab8260093203800ae
  | 1, 1 => 0xa32b24126490a82aeac93699242a0c13c24022490283fff3909ffe4da1e23f00104000803ccfffc49d3f3f00dc03fec0e003fbc8ff004fd7ff31
  | 1, 2 => 0xffffe413ff90e83fffffff13802ee00000003bfff7bbeeff93699242a0ffbc2403fe902838cfcfc4993f2f0f23f0013f0908003700ffb03c00ee
  | 1, 3 => 0xfffffffc4b0083fcdfffc5993f2f0334fc714641088332c0e3ae2a008effffe410400080340d3000e43bd00fbbfe4dbcae3a3bbeecf3e1000200
  | 1, 4 => 0xc57c24022590283ffffffffd3fff0c9bc3fcbaeff3fb05f0fc1897f0f11dc0ffec1f007fc3700ffb03800eefffc2427ff902843700ffb02800ce
  | 1, 5 => 0xfffffffc4e00bfbc8ff004fc3ff51088000c80a0003bcdfffc5993f2f0fbbfffd8400080332c0e3a82b80cec8b038cb8ae333b37f0ffbebffcff
  | 1, 6 => 0x351c4c7fffffff1040211f23fc013f090803fffffff1140231e33f3f1264fcbc3beecf3efbbceeef27fc017f1ffc040000000efbfdfe
  | 1, 7 => 0xffbffff84000803fff393bffe4dafc13c3f0225fc3c704f0fc9893f0f1f33fff1264fcbc3ffff93fffe42ae1040c007bfff7ffccfffc41000200
  | 1, 8 => 0xffff2413ff90a800000000ebbfcfeccb03bef8ae337f32c0e3ae2b8c8effbffcf84000803fffffff13802fe3a83c0d9da03c3bfbff03f12c020f
  | 1, 9 => 0x88000c98a03038000f036000020e00000003beff7b80000000efbfdfe00000003b1ff547fff0900ffa40a00dc03fec0e002bb88fc004983f200
  | 1, 10 => 0xddfcffefbfff7fd10506c8601bc50efbf3ff84000803fff3901ffe41a1f23fc013f0ffc47c9ff0051000200fffffffc4f00abbfffffff100025f
  | 1, 11 => 0x3baff7380000000645bd51f23fc013f1ffc04c90f0051000200dcf4fbef9bef77ffff0900fba40a0fffc2407ff90287c8ff004fc3ce00
  | 1, 12 => 0xf33fff1274fcfc28cac90499242a00dc03fec0f002b801000010040001fffc2403ff93687d9ff6cd1040251f33fff126490a83eeffff6ffbfffe
  | 1, 13 => 0xebbf3fd8400080333c0e3be2f8ccff23fc01260fc8000000000efffda00d803fe80e003fbc9ff005fc7ff01ffbffff84000803fff0900ffe71b1
  | 1, 14 => 0xfffffffc5100c06aeac9369ba42ae3203c0105000c01d95f6cd745bf5180280002209000332c0832e2a008effbffffbeeffbfbfffffff1000211
  | 1, 15 => 0x1100407d9ff00dfc7ff01fffffffe6090800c90f005745bf5101400704351c4c6aaac8369aa428e0003dbfc006fc3bc9ff0c5fc7ff11
  | 2, 0 => 0x334fc410751cc83feffffeffbfffec9bc3fca2efc3f8000f63e001bf4e3ec3c0fdca03838000000002c000f330fc41064108800400fc0ed3fdf0
  | 2, 1 => 0xfbbfe4da64fca8332c0e3ae6f8dcf09803fc80e003f83700ffb03800fe7657db344000803fff09c1ffe40b11044c304110c447aefc936fbbfeae
  | 2, 2 => 0x220300104000800330003b66c0d0ffffffffc4f00bb83600f3a03800eec13c3f0224ff7c705f0fc1897f0f1fffffffff1ffd47fffffff1040201
  | 2, 3 => 0xf23c0003f0f300332c0e3ae2f8cdfefbf3ffa6e90abb04f0fc1893f0f1c8b038ca0ae033beeff936ffbffae3643db345100d46efaf9379fe43af
  | 2, 4 => 0xdc03ce80f003bbffff936ffe4faefffffffc4000947fff3909ffe4daf0d803fe80e003f8ea0f036128020e5cd4dbed9b6f57f26f0ff28bbf0fe
  | 2, 5 => 0xaaab20da4a80a3beeff936fd3ffa0ffbc2403ee9028332c0e3ae2bbddffbbfe4d8400080304f0fc08d7f1f1f23fc013f1ffc44000f6ff0018e4e
  | 2, 6 => 0xfffc2403ff902bfc8ff004f83fe000c8000e80a0003bfaffe3efebffcef23fdbfc400097eaeac93699242a0d17cff0635fc7c7fffff3e1000200
  | 2, 7 => 0x1040c00411004040000000efffdaec13c3f0224fc7c78cecf04f93cee0c13c2403b59028226a0932efffdfffffffffe6490a80c80f0041400300
  | 2, 8 => 0xffff24dbff90ab95153000645bd00ebbf3fda6efcbfbfffffffffbfffe334fc714641c8c2aeac9369ba42aef23fdb37f0ffd44730303b66c0d0f
  | 2, 9 => 0xfffc3cebfff33bbfefff3efbbceeeffffe413ffffe83ffffffffffceee0000dbec006f57c0000000efe40ae0000db24006f54755f3fc90000000
  | 2, 10 => 0xffffe4126e90a83fffc904ffe42a0fffc2403ff9c6c7ffff936ffe42aeabab24126e90a83beecf3ef2b8eced57cff27b5ff7c7fefff3effbffee
  | 2, 11 => 0xffffe4dbffffebbaefcff6993f2f0ffffffffffffe83fffffff9bbf2fefbbfe4dbfe90a83fffffffffe42a0abab24da6e90a83ffffffffbbceee
  | 2, 12 => 0xffffffffffffeb80000000000005ffffffffdd103c0451030096440d01fffffffffafff3800006fb001bd5ffffffffffefffbbfffffffffbffae
  | 2, 13 => 0xeebb38fbeaf3b3bbefcffefbbfefe5414d821906f502afac9f79be42bf00001bec000017feeffff69bbf2feffffffffff90abb55f3fc9893f0f0
  | 2, 14 => 0xccb038ebaef33bbfff3fc910000005454db24006c140510300966c0d0f5454db25806310336c0f3ae3b8ceeffff24d84000803fff0f3a1000000
  | 2, 15 => 0xc447fff3fc9ffffdf10003c314000cc47fffffffffbfffeffff3cfbfff3bb80000000001bd5f000000019103407fff3fc9ffe40a0
  | 3, 0 => 0xfebff8fbfa90a0000000000140031ffff3cfbfff3bb80000000ebbfcfeccb038eb8aef77f73d3efb0000000fffc2403ff902b841130c10d47131
  | 3, 1 => 0xaba824ca6e902baaeac9369bbffff000003040000047faffe3e9aa428e00000003aef33bbfafc836fea428e00000000006f54400000008ba40ae
  | 3, 2 => 0xfffffffe6e90abb04f0fc08bbf0feccb038eb9be373ebfac93f9be42afffff24dbff90a83beecf3e993c2e0fbbfe4dbfeffebbfff0932ffe40ae
  | 3, 3 => 0xfffc2707ff902c7ffff904ffe42a0abab3ffe6e90bffbeecf3efbbceeefffffcfbfffffb800000000443111fffffcfbfff3bb845131c10543131
  | 3, 4 => 0xefbf3ffbeeffbfb32c3efbe2bbddf0000c304000c44400006c90000051ffff24dbff90abbfff3900ffffda0fffffffc510cc4400000008bbf0fe
  | 3, 5 => 0x89a824c80000003c8ff004fefff0feabf38da6afcb3bbeecf3efbbceee5014db01906f542aeac9369fe73bffffffffe6e90a82aeac9049ba42a0
  | 3, 6 => 0x5454db259100003feffffeffbfffefffffffe6a90a3baefcff69bbf2feefbb3cfbeef3bbbffffffffffffeeffff24dbff90abbeeff936ffbffa0
  | 3, 7 => 0xfffce707ff9c6c7ffffffffbbfefedcf4fbef8ae333800000000040051efbb3cfbeef3bbbc8f3000fc3fd0000000003bff33bb73c3e3be6f8dcf
  | 3, 8 => 0x44000240100007c8ff004fc3ff5ffebff8fa60fcb03fffc936f2a028ed03cc003b0ff40151506086458c40ffff3cfbfff3bbb32c0efbe2b8cdf
  | 3, 9 => 0xd13cff03b4ff7c000036c9001bd5fefbb3cfbee90a8333c0e3be2f8ccffffffcfbfffffbaaeac936ffe4fafebbf3fda4ae0b3b72d3e3ae6bbdce
  | 3, 10 => 0x3beec904fbbcea0fffffffffff3bbbeeff936febff8e004003040100047fffffff101bf51ebbf3fda6efcbfbffff904f2b8e80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc3178e388e3332afacb770000000ffc140bfff03c2fff00000ffc0000fc3fffe388ff3f3f0ff4a8e23fc08003ebf4000fc3d2afacb77bfed7ff
  | 0, 1 => 0x3ffffc00ffffff0ff4a84012800fc3178e10042003fffffff4012800ffffd2bf8fff02ff0ff4a8e23fc08fc3fffe388ff3f3f0ff4a8fe3ff08
  | 0, 2 => 0x3ff00000ffc000003ce871c771cccff0ffff8e23acccffffffffffffffc00000000000000a82b0082f8b5c22a0ac020be2d708
  | 0, 3 => 0xfc3fd2a3f8ffc2000000000000000ffc00003ff0000000fafd0003f0f4fc3178e388e3333f0ff4a8e23ac08ffc00003ff0000000fafd0003f0f4
  | 0, 4 => 0xf00b571dc03f7fc3fffe388ff3f15f5348f5dd2b03fc3fffe1774ac0fff00000ffc0000003ebf4000fc3d2afacb770000000
  | 0, 5 => 0x3ebf4000fc3d3ffffffffffffffa82b2dc288b53f3fffffff401280003c0001c7700c0ff0ff4a841d2803fc3fd2a388ff023f0c5e38e238ccc
  | 0, 6 => 0x2ffb5ffff0c54284010800ffc00003ff0000000fafd0003f0f4fc3178e388e3333f0c5e38e238ccc5414d221004a002a0acb70a22d4fc
  | 0, 7 => 0x3ebf4000fc3d000000000000000ffffffffffffffff0ffff8e23fcfc03c02d5effb5ffc0f0000701c0003ffc140bfff03c2ff0ff4a8fe3ff08
  | 0, 8 => 0xfc3fffe388ff3f3ff0502fffc0f0bffc0001fff00c0c0f00b5701c00f7000000000000003f0ff4a8fe3ff08fffffffd774ac0c0f000070000000
  | 0, 9 => 0x3ce871c771cccc00fffff003fffffc3fd2a3f8ffc2150534884012800fffffffd00fe3d3f0c5e38e238ccc003ebf4000fc3d00000000be2d708
  | 0, 10 => 0xffc00003ff00c0ffffffffffffffffc3fffe388ff3f000fafd0003f0f4fc3b50a3f8f7c200f3a1c71dc7333fffffffd004a00150534884012800
  | 0, 11 => 0xfc3fd2a3f8ffc2000000000000000003ffffc00ffffc0000000bfed7fffc3178e3f8f7ff00000000be2d7fcffffffff88ff3f3fffffff4012800
  | 0, 12 => 0xffc00003ff00003ffff5ef41d2833fc3ffae388eb3300f0014701c0033fffffffd074a3dfffffffffe3ff08fc3fffe3f8ffff3fffffffe23fcfc
  | 0, 13 => 0xfc3fffe3f8ffff3f0c5e38e238ccc03ce871c771cccffffffffe23acccfc3fffe388ff3f3fffffff41d28f7fc3178e10042313f0ffeb84012800
  | 0, 14 => 0xffc0001fff0000ff0ff4a8fffff0b03ce871c771cccfff0502fffc0f0bfc3fd2a1004a003ff00000ffc070bfc3178e388e33300f00b5701c00f7
  | 0, 15 => 0xfc3fd2a1004a00000fafd01dff3f7ffc0001fff00003ff00000ffc0000ffffffff88eb333f0ffff8e23fcfc003ebf4000fc3d00000000bfc070b
  | 1, 0 => 0xfffffffd004a003f0ffff8fe3fffcffc0001fff01c2ff0ffff84012800fffffffd074a00eafacb77a2284ccfffffffd074a3dc0f00b5701c00f7
  | 1, 1 => 0xa82b2dc2f8b5ff2afacb77002d0f4003ebf4000fc3d3ff01008ffc0800fc3fd2a1004a00000fafd01c3f3f403c02d5c00003d3f0ff4a8fffff3b
  | 1, 2 => 0xffc00003ff00c03fffffff41d28f700000002ffb5f33fffffff403f8f4ffc00003ff000000ffafd71dff3f7fc2b0083f8b5c200f00b5701c00c4
  | 1, 3 => 0xfffffffd074a00c0ffafd7003f0f403ce871c771cccff0c5e38e238cccffffd2a1004a003f0d74a8e23ac08ffffffff88eb333ffedf7f4010800
  | 1, 4 => 0x3ffffffffe3fffcfc3fffe388ff3f000fafd0003f0f403c02d5c07003dc0f00b5701c00f7ffc00003ff000000f00b5700000c4
  | 1, 5 => 0xfffffffd004a3d3f0ff4a8fe3ff0803c0001c070000c0ffafd71dff3f7fffffffd004a003f0c5e38e238cccfc3178e388e3333f0ffff8e23fcfc
  | 1, 6 => 0x7714ccffffffff4012800fc3fd2a3f8ffc23fffffff41d2833a83fbfc2f8fdff3ffedf7ffffdfffffffd2bfffffc2c0000000bfed7ff
  | 1, 7 => 0xfc3fffe1004a003ff0100fffc0803003ebf4000fc3d000fafd0003f0f4fc3fffe100fe3d3ff0502fffc0f0b00000002ffb5ffff0ffff84012800
  | 1, 8 => 0xffc0001fff00c0c0000000bfed7fffc3178e388e3333f0c5e38e238cccfffffffd004a003fffffff41d28f7ffc140bfff03c2fffff4af41d2803
  | 1, 9 => 0xfc0140a3880302000fffff003ffff00000002ffb5ffc0000000be2d7fc00000002f8b5c23ff00000ffc000003c02d5c07003dea0fe4a0be3f708
  | 1, 10 => 0xfc3fffe388ff3f150534884012800fffffffd004a003ff00000ffc0000fc3fd2a3f8ffcefffff4af4012800fffffffd074a3dffffffff40128f7
  | 1, 11 => 0x2f8b5f3000000001dc0303fc3fd2a3f8ffc200f000071dc0303fc35fae388eb333ff00000ffc0000ffc0001fff0000ff0ff4a8fe3ac08
  | 1, 12 => 0x3febf5c77fcfdea0acb70002d0f403c02d5c07003dc0f0000701c0003ffc00003ff00003f0ff4a84012800fc3fffe3f8ffff3ffffffffffffff
  | 1, 13 => 0xabffbfdc0048003f0c5e38e238cccfc3fd2a3f8ffc200000000bfed70803c02d5c07003dff0ff4a8fe3ff08fffffffd004a003ff00000ffc0000
  | 1, 14 => 0xfffffffd004a002afacb77a22d4fc03c0001c7700c0d5f5348f5dd2b03a82b008288b5023f0c5e38e238cccfc3fffe388ff3f3fffffff4012833
  | 1, 15 => 0x7700c0ff0ff4a8fe3ff08ffffffff88ff0200f000071dc030303c0051c7714ccea0aca30be2d7cc003ffffc00ffffff0ff4a8fe3ff08
  | 2, 0 => 0x3ce871c771cccff0ffff8fe3fffcfc3fffe388ff3f000fffff003ffffffc140bfff03c2c000000001c000303ce871c771cccc0000b50be2d7fc
  | 2, 1 => 0xfffffffd00fe3d3f0c5e38e238ccc03c02d5c07003dc0f00b5701c00f757d4d23d004a003ff00000ffc0000000482000008003ffffffffffffff
  | 2, 2 => 0x3c0001c7700c0c0f00007bfc070bfffffffd074a3100f00b5701c00f7003ebf4000fc3d00ffafd701ff0f7fffffffff8ffc23fffffff4012800
  | 2, 3 => 0xfc3150a3f8e3023f0c5e38e238cccffffffffffffffc00fafd7003f0f7fc3178e388e3333f0ffff8fe3fffc03c0001c7700c0eafacb77bfed7ff
  | 2, 4 => 0x3c028400700313ff0502fffc0f0bfffffffd004a003ff01008ffc0f0b00002d4000003d3ff0502fffc0f0b57d4d23d074a00c0ffafd701ff0f7
  | 2, 5 => 0xa82b28c288a1333ffffffffe3fffcffc00003ff00003f0c5e38e238cccfc3fffe1004a00000fafd0003f0f4fc3fd2a3f8ffc2000fffff003ffff
  | 2, 6 => 0xffc00003ff0000ff0ff4a8fe3ff08fc0140a38803023f0ffeb8fe3ffccfc3ffffd004a3deafacb77be2d7fc003ebf4000fc3d3ffffeb84012800
  | 2, 7 => 0xbfed7ff003ebf4000fcfdff0edf78fe3dffc000000000000002a0acb70bfed7fffffffffff8ffff000000001c00300
  | 2, 8 => 0xffeb2ddfffb5ffd50534884012800abffbfdefffdfffffffffffe3fffc03ce871c771cccea0acb70be2d7fcfc3fd2a3f8ffc215f0100f41c0803
  | 2, 9 => 0xfff178e3ffe3333ffffffffffffffffffd2a3ffffc23ffffffffffaccc0014ff7c004a3dc0000000bfed7ff0014d220004a00150fbfd84012800
  | 2, 10 => 0xffffd2a3ffffc23ffac020ffed708ffc00003ff14ccfffffffffffffffabeb0082ffb5c23ffedf7fe238ccc543eff6100fe3d3ffffffffffffff
  | 2, 11 => 0xffffffffffffffeaffeff7003f0f4ffffffffffffc23ffffffffffffffffffffffff4a003fffffffffd2800abeb2ddeff00003ffffffffffffff
  | 2, 12 => 0xffffffffffffffc000000000000f7fffffffd004a00150010084000800fffffffff8fff300000b57002d7fffffffffffffffffffffffffffffff
  | 2, 13 => 0xfc3b78e3f8f7f33fffffffe23fcfc5414d221004a002afacb77bfed7ff00002d5c00003dfffffffffffffffffffffffffffffd50fbfd8403f8f4
  | 2, 14 => 0xfc3178e3fff7fffff5348840128005414d221004a0015001008ffc0f0b5414d221004a003ffc5f7fe3f8cffffeb2ddd0000003ffc5e384010800
  | 2, 15 => 0x14ccfff53488ffd2800000e871c001cccffffffffffffffffffb7dffffe33300000000002d7ff000000000000003ff53488ffd2800
  | 3, 0 => 0xfc3ffae3f84a000000000001c0033fffb7dfffff7ffc0000000a22d4fcfc3178e388f7ffff0d7eb84012800ffc00003ffb5ffc00120801dc7333
  | 3, 1 => 0xabe128c2ffa1332afacb77bfed7ff0000051c00000cff0ffeb8fe3ffcc00000002ffb5ffff0aca30fe2d7cc0000000000000000000000bfed7ff
  | 3, 2 => 0xffffffffffeb33000fafd0bfff7fffc3178e3ffe3f3eafacb77bfed7ffffeb2ddfff00003ffedf7f403d8f4fffffae3fffff33ff00b57ffc00f7
  | 3, 3 => 0xffc0051fff000cfffff4a8ffd2800abeb2ddeffb5fffffede38fffdfccfffffae3fffff3000000000000000fffffae3ffeb3300f121c701c2033
  | 3, 4 => 0xfc3fffe3f8ffff3f0d7eb8e23accc00048200000800000000000000000ffeb2ddfffa1333ff53488ffd2800fffffffd004a0000000000bfed7ff
  | 3, 5 => 0xa82b2dc00000003f0ff4a8fffff0ba83fbac2f8fdf33ffedf7fe23dcfc5414d221004a002afacb77bfed7ffffffffffffffc22afac020bfc0000
  | 3, 6 => 0x5414d221004a003fffffffffffffffffffffff8fff32affeff7a23f4fcfffb7dffffe3333ffffffffffffccffeb28c3ffb5f33ffffffffffff08
  | 3, 7 => 0xffc48203ff08003fffffffffffffffc35fae388eb33000000000000000fc3b7de3f8f7ff3f053488fe1280000000002ffa1333f0c5e38e238ccc
  | 3, 8 => 0x3f0ff4a8fe3fffffc3ffae100fe313ffacb77e2284cc543ed22100fe00150414084010800fffb78e3fff7f33f0c5f7fe238cff
  | 3, 9 => 0x543eff6100fe3d00053488003fffffffb7dffff42003ffc5e3fe3f8ccfffffffffffffffeafacb77bfed7ffabffbfde88e9333f0d7eb8e23accc
  | 3, 10 => 0x3ffed428fffdf08fffffffffffffffffffffffe3ffcc000000000000003fffffff4012800a83fbfc2f8fdff3ffff4a8e23ac08
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 471 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 471 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 471 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 471 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
  | 5 => 60
  | 6 => 2849
  | 7 => 4718
  | 8 => 968
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xff8a1d55fc04f3b7f892028af6cc2499f1d56bdbe37b0da1e1dcce3ade57a49cd20b5245cdd6019bc8405c35c5709cdac53635e0b6d821a9b5a82bdcb4d24be1a974edc39d1e07a288b73a29872b340584e306758179562c798dc5ef7904cc2e780d17bc7612f1567599c7ee757fa290753b5b277046d3726e0a57bf6b69ebe8673e695765f1248b65b80e0f64e9755460ec1a1e5f5707485bece3775bbd010e5a51a939588f03d550deedd0502713244d59c4324750b07441ef09c03e69e0223cfb018d3ccdbbb83c1768723bf352563b579d082b12a3d4264306422389879520045df71acb8ed9106e178f06f786ca
  | 6, 0 => 0x65bbaa005fcea2e05ed05d005dff95705a3018a05810d2f055517d5053f3f980536a4c50517acfc0502b60f04e6bdd804c64f8d04aa2d2e0461186b044bcfce041e47d903fef6ae03fa624903e2a58d03ddfe9703885b8b03651fae03444e840335d959032c551703296f630321a40d03093f300306fda902fecbca02fb5a8202ed76e002c18bff029724fd02911c0a0284de4a0276619a0260f10d0238ea670230046b0211667a0209839601fd8ed101e5a0b501df7fda01d4cfb501d122d001c7e74a01a1d9b1018fecda01864c9501766d810153d159013b111700e3cfa400d8e5c500bf18a700b4c38800b2690e00a74a55009148370090f864001609f9
  | 6, 1 => 0xbd83bfb0bc737ec0b0f3a8c0b0daf590aa3eb5c0aa1a23b0a9a61b40a940fb30a93a10b0a92cd800a91ee100a8428a30a53072f0a33c9650a3301e80a2b0d600a251e460a19ef0a0a128a000a055b2709fa4f0909d8efbc09c52c6f09b4aac8099ca627099396f5097f42550979a5d30972c2030967f97a096185f4094521e00931d57309235e290902f8a808a0be65089a8dfb08770ba60859d6bd085988c50850c8ed08506198083b37680802035c07f2277f07f1c28d07ecc34007d7695207be37f407b36a6707aa159807a6b97b0795dee8078a6716078686de07852d86074919b6073ad00d07294c5e071dce9c06cc847a069f9659067eff1d0665a223
  | 6, 2 => 0x119b0e4c118ac7001182c6e9116ff8ac114b126c113c04951128a7b511223361111be18e10e6005910e2df2510d1afae108dfb0010847a1610792ca5107746ea106e178f105bcefb10592d601044956e10420008102299770ffe01830ff5ac130ff0ac860fedb94d0fe024cb0fc0ceac0fb71aff0f8ec4c40f49d42c0f3a50d10f195fa10efb0d980ef4e94e0ef296860ed3303f0e9c3c6a0e8ccaab0e6509d00e53b7d80e3c34370e2920120e2146200e08e9c80dfee0fb0df4831b0de9af9c0de6e4db0dcc0bcf0da61c740d7cd8ff0d66e6bf0d5a56170d4c08a10ced10d60cc74f310cbe03f30cb806690c75a06b0c21cc6d0c0de3a70bfaf1b30bf57683
  | 6, 3 => 0x181589e117fe318517fe276517e1af3c17ba9f9317b5b07c17a3a484177e0b3e177c24c6175dbf02173fcca61702824f16e3371f16b5fea716ab8c8d16904f3f168e5fc916597d231655d70b16412c54162c244c160db2ac1607994715fce94515ec555c15e6266715e180e215df752215cdd64715934ec9158d7e8315514a9d151d21c3150b221914fe15a014f3f4c114dbbea714bb8afd14a7a0cc1480bc4714478a1214303153142e4e4c1412265313ec458a13eb17d513bc8c8913ba7a1213b734db13881569136ac925135594e51327dd8d12fc169e12cc4f7812b7036912a8bcce129be7d41263f20b1242351f123e4c3611f3b8e911bd647811a9e07e
  | 6, 4 => 0x1e35f1351e0626e51de864821dac9b8d1d9eed4a1d953d711d8e05b91d63ed4c1d0cd6191cf8dd4c1cca76471cc77e9a1c9c5d091c69b91f1c660f9a1c63c9c91c61a3181c4192811c22b9e11be3b4b71bdc203c1b93bdd81b8aa3251b5eb7141b5b351a1b286cf71b086a1c1ae6def11ae4d3311ad793591aba87fd1aace10f1a97ec0a1a97aeef1a72bb771a5240631a2257451a20f3cd1a10112f1a06360f19eeaacf19e11cb619e0fc1619c0e90c19b7757919b1a3e719b00a5919a4c687199d01ba196a26af19339620192382621922e6091904e5f818d5651618b71c4c18a966bf1895ed8c18917f941873e0491871ca07185ae160182bc5e6181c152c
  | 6, 5 => 0x236ec4cf236605b5234c6c35234297292325acc6232524232312637222fe47cc22efb20022ce829e22ce41002290b61e228310292281005622274520221dfd8f21f40ce021f2f4df21e366f221e1c0e321d3f31821c87ec521a84b1b21a567cc21a14247218f1827216dab4320e4e60920d921aa20d5e69b20c3fe2c20a6edd1208e14f5208a8efc202fe2d6201f99c02019907e2018682a2014f6ab201237421ffe550e1ff8660e1ff74dc51fec0c171fd528dc1fd3f7b51fbbaa661fba5ed51fb935101f82f79c1f68bda21f601c511f49a3a81f32b6a61f2fd40e1efcf4b71ef721761ebcd0161eb484661e7d35611e737ab11e6218d31e5d01b71e586d1a
  | 6, 6 => 0x291e459a291b9e3429050fa028fae0a628c3a71228ae58f328a847bc289ef19f28794e8628605ff2285367de28468ebe28345cfc2829c60a27fe60ee27ce617927a09885277e5b22277c87dd276e594d276b60322743b8c42742aad726f438e726ebcebe26c2811a26ad7698268f39bd2688c7112684488a2665619b263975c925d2b93525bb152525b1c41325b02021259f769a259f09352597f2df25855005256ecaf1256e4ed12555f472252bcef5251486ed24f8fca424e3bb3024e339e424c288092494a752249238b02478677c246206822445ca24243f13d3242b90e424268b892402d8e52401f32a23f8352f23e385be23a2db5d237b1fe723760ef3
  | 6, 7 => 0x2eee73662eaa1d3d2ea300dc2ea287422e9707072e7becfe2e67bff12e598f562e4d61b22e19594a2e1150ea2de1ffaa2da2fb2e2d9dadbe2d80ed182d7eac952d7b5bad2d71a5902d4599c22d34342f2d10b0b92d0262e82cfd1e302cf723472cc618002cae2f452c9a64882c9221e72c7b4d532c7381fd2c6eb9c12c699d0c2c42b1ae2c3fd7872c3fa33d2c376fca2c3249a42c0f63802c05dd8b2c0109802bf875492bf12ccd2bedc5d12bb2d4a72ba65ff12b4fd7bb2b28d4a52af765792ada82c32ad82ba32ac1cca62ab3b9702a7c70472a6414de2a6214da2a183a302a16faaa29c9f84529b5cb38298fc0a2298ea3ce29428977293c0c33293a4a23
  | 6, 8 => 0x3484ee323478671c347817ff34702ab8345752c03405dbf233fa896633e5ce0d33d88edc33d11c9533bfb3f433aec93d33a83f6633a49a4b339a36b63391bb1a3371cfdc3347b365334196433314490c330bd1fa3309a5be32fdf6a332aa5d3832a0d3e9328071023254efe732378d5032171f28320cd1983207400031f9c8dd31edc88f31e978d131cb760f31c3429f31a2c8ff315cea5b3157b3d1314416a0313b8def31356484312d387830e08aa530c4243430bf5dbd30b7d244309d06c43090e23a307cd31a30688ded303610c6302d4a9e2fe2eaf32fd7a63b2fd2dc832f748e8a2f6ea22b2f60deb62f5b95102f2983782f1e7d5a2f16c9d62efbabc9
  | 6, 9 => 0x39e2049e39d9c13539d7878039c7bc0d39c4ea2239b2d81e399e07e6398ac993396a8bb73963a892394e7d433945753c3938a6c7393339fa3930bd0c391c9e2738f62a6038d273d938ca24fa38c7a8c838c2cc773899f7bb3869b98a385f4f11384a469a3846f4523846ce0c38441d2f37fff31037f9b7c137e207d437d0704f379a7acf377ee7c73752cd1737471223371e03d436f8db1836abd66636a8270e367b0c0c3665b481364999113613157d360edf1435f5e74535ec365b35e23bea35b2ca9f35823129354a7cac3542c72a353b6ed53534e38835038bc634d6ff5b34d217e134bd92e334bb2bd534b896fe34b49b2d34b1b3d93490825e3486b20e
  | 6, 10 => 0x40bdac2d40b46f8240a7d54b4074bf5d40678c31405a7a1f40598f0b405380cd4046341140429616402e5661400e05e93fb9c1a73f44b7273f25fd303f0c43733eb0ea633e6b7bd73e5cff453e51fe3b3e33910a3e2254b73dce92e03da9cd1f3d89dfe43d83b6793d7c4ca93d6089e83d5352743d36283f3d24a8ba3d22d0e43cd089e93cc2a2333cc117773c579fe83c29442b3c176cf93c1244713bd37f5f3bcc4b8e3bbcdff83b906bea3b8b87c13b7f63f93b79e6d63b7415ff3b68483b3b62dad13b4049113b2d00c53b049e013aecec3c3abf8c893aaaf6cd3a9e2b143a9af2043a92dbbe3a75cc833a39318839f7395239f5a06e39efa32739ec9a3e
  | 6, 11 => 0x44abd04444a1a15a447e59e4447c581544685b02446087ef44491e4a444539fc443c538c443059c94411a18243dff54e43ddc76143dbadf643cfd02243c2e5f243aebfc643a42c2a438c44e14362df1c433f33df431ad065430ef3fe4303f2f442f5c25942eabcb042e2380a42d6572542c2b69442b448c742ad9c6542961d7b4272e4f14270447b426ebeb5424fcd574248c24f4241c450422ec18642178eb041fe87a741fbee5241fabde641e6cd9641e3fe3041dd45c941d7788e41d4295041ce453441cb40a141b1ee6041a5844a419e578a4194db9a41940152417ae7e7416bc0e2413b39d340f62c1740f26d1a40e9ca5c40e78f2440d5f86d40c35c7e
  | 6, 12 => 0x4adb16964ac1eb5a4a9ebfef4a9d2c794a8831514a6fca164a4b1d0e4a1ce4d54a00c0a249b12e53499ee0da4984ba45496e3531496db91149539613494d6eaf493542c649073c7948facd0148e3257048b9ec8148adba2d48924b6e4891a2f048893a7a487c5bd4483aba70483103de482ae5294802432547d0ab9d47c30cac47b805d247623978475a6c234759fb6947481234473888144717834046fdeb9346fab708466eefc64663e31946542abe4647e312462cdca046175dfc45fd289445f9726a45ed2e8c45d842c745aa23ee45839410456faf1f456af01c454ce933453d238f453591d24503f0ff44fe701144f5795d44e9cab544cdce5e44b2fa0c
  | 6, 13 => 0x50ca877f50c31e4750c083ea50bd579650b2f7e350a1d270509a0cc1509488c7508cbf0e50850a0b507904ff5011b0c74ffc86634ff7df894fe26dd54fa2981a4f9f93a84f5a6fd74f54bb4d4f50b4a84f283ee54f02de604ef9f2914ec31ab64e838fd64e4d46fe4e3b60b84e2e028e4e2c24574e1594024dde65a74ddac3214dd8a9c94dbeceee4d8edfa44d5361564d2dbb9b4d2725ab4cecaf294ca413f14ca1d2c24c856c514c7fdca94c73db3b4c5fca324c5c3f0c4c5b5e5f4c4a8e2a4bf903914bf758e34bf0a0494bf01d774bd884004bd3dfa04bad83a54ba433104ba3b4bd4b93b2714b6882954b5fbc0e4b581beb4b44e83d4b0d745b4af7ec89
  | 6, 14 => 0x54ae798154ac38c3549d2a635493002254890c655488f0e55483357b545fc3a0545b3fd854472c4154114545540d898a5407e6fe53d9aec553961bf65391b86c5374aa335358fa9653508384534cd2c353465784532cafce532a69ab52de9b2a52de191052d11a5d52cdc40e52ba233552905a605280fb655273b4635272caca526d780c52316226522d1047522a1f4c521f33005219045e5212daf351b439c451b3f8a051ad7e7851a9a99151a3b22951a2656e519890625196a3a65183784051685cab5164ba3751551b205150442a5139631b5138d3ed5125cff4510ac10d50fbe2dd50f68d8750f454c850ec4a1e50ea6af550e4481950e2d22d50cb2099
  | 6, 15 => 0x5acd8b905ac8ad9c5a7232805a34e6ba5a29798f5a127fbd59f2b43d59eb066759bb48c259b234df59963db2597e1e05596ec7da593b011e59356f4c591b68275902f60658bcfd2358aab1265891a2905883ea505871b25c5867ac79585c5e36582114615803963e58000af757aaf68e57830f165781023c577b15fe575b519d5744ef595717321757090ffe5701912e56ef630456dc140556705c53565f733156545a27562c596856228eee5605d34f560238e355fba6e955f6fe0555ea480555a88e45559fb6e4559994145596772e5581ff625570ef455553c729553f5925553af82f5534cec4552f9f5454fb75e554e701cd54b74f3654b6468354b154c5
  | 6, 16 => 0x600a66675fd2e99f5fb177735faf0f7b5f8af2015f513ba35f501ade5f4d8cfe5f26e13f5f2427395ef79c135ef59bed5ee889085ee6db735ecc03995ebef6c95e91370b5e817e555e7128b05e5ce93d5e4f25675e0196315dff2b7d5df2503f5ddacf3e5db67c015d4a40a05d0753bd5cfc81f05cf2a95d5cd50d035cd1fa5f5cb4d9595cb1fe155cb0f5ce5cab12795ca490f75c96a81b5c86ba0f5c5c1e835c5438d55c507e365c2f64355c2909735c16bf1f5bf5ba785be172145bce51b95bc4ff2e5ba8e3365b92744d5b9029a65b8f12025b8021f05b782ec75b73e7945b6c088b5b61d19a5b5a07325b4019dc5afc652f5af2db7c5af05dc15ad2066e
  | 6, 17 => 0x64f1c9e064eb439a64dc587464c6c51664b32a6d64af73ea649c1a1e64942dd76480c7a56471e372646f66566466010e64647746645769236452eb0d644ea833641d25ff63e9a22463df2b3263c8d42363c6577f63a790a663a464ab63a03fda639a7dc163621523635e23ba63515b986344a95e63233ff66321610d631bb4406300600d6300508362facecc62f7cb0e62f63c5762cf3e8962bcab6062ba083162b4383f626f50346250829f624ccc7e6249ac6161fc355961da81d361d813c061d3c4c661ae76a9619577526183ef186170bb1c613a98ba6104987860d94afb60d6268160c081b760b8f10e60ae35ba606d1861605933fd604ea758602bb2d3
  | 6, 18 => 0x6bd141466bc9dc136ba768e56b9dc4316b7336dd6b497c536b33b41b6b26b0e36b11a1c96b03e4a16aeeda3e6adb84a06ab6a0986aaf57586aa78fd66a9542f26a7e2e306a7a09036a6d66326a4fe1986a09f29269f8dcaa69dfe86e69b52f6969a98e2e69a95f9d699d3853699b283769904ec969828d8369616e35694fe006693e1d4e6934a9b368c1f05d689b96dd68714766685b4e1a684c0f0a684bc7a86804630567f4e96a67bb5db467ae2a066788768d676ecbc26769982f6738a9116737576a66ad06a5669bffd36681bf626677cb84666677fc661467a165ed64c465e76d9d65a97dd865a4ee8a656bf11f656b2b226540d93c65334e9364f952e7
  | 6, 19 => 0x70c0867170b3346770b2846f709c894f7062238a706017ca7048b57b704561d4703d6bca703495747020915d701f0a57701330a3701232277007e7996ff442ca6fd531076fd2fc726fc2539f6fb763c76facede56fa6b2516fa648aa6f5c614f6f5c0fb26f5ac7b56f3c2da56ef1c6096ee241d66eb32ee56ea6c4f46e9f84676e752a236e6707666e4d8bd16e4243826e376fd66e162dc86e13b8366e04f38c6ded786d6debd47b6de07b1d6dd9e4066dd3a7396da70a7f6d90ce7a6d7530a76d6428216d5764f86d55df3e6d50cf2f6d47fe956cfe03c36cf84e0a6cefd1f86cb2f87e6c76c0d66c5aedb76c599c326c55d0e46c20c07b6c0720976bea0fbd
  | 6, 20 => 0x764a84d976106c19760cee1f760633f37603815e75e96f3575d2637675c276da75aa47fa757f59797575c011756750b074ef608374e917c374bcc1d674b9dc5274a8f86174a33f53748cfa43747a456a745713447430492a74297a2b7421b2ed740cbc6e73e2144b73de753973cbf33d73bbd38e739a50ef73854b0c7374d993737338d6736c3eab7365239e733cef7d7323c79773022f9172f7a84272ef6dca72c5acef72b4c9f1729dc93472694e7672608d437259cf00724edc517242c333722e3f22721e6ccc7207d3f771d3a2cb71aeadd871a8095371a11702718e49e47168d3457164ed3771619f3f713a57af711934cb710f027170d679b370c63db4
  | 6, 21 => 0x7d34a39b7d1774af7d0b9b267cf97f407cf2492e7cc623967cc0f2277cbefd5d7cb131b67ca423e57c8d09807c84406a7c83ee097c4d32697c3b301c7c2cfebf7c208ca97c207ea17c1c200c7c1610f67bff8d237b8df8217b818a927b5c7e547b3e7bde7b2978327aeecd447ad79bca7ad0a7227aa2ef677a9c648d7a98c0657a6f5a907a5e7e7d7a51d0647a3bca627a2269da7a08242279cf110c799f2124799ae176792e5bdb78e4d34078c7b0ce78b9448078b5b0c37868fef8785ad3b078478a87782f5f22782415f17813bed577ea5190778aed7b77869c7077837e86776f5179776a2b53770b309576f7c15176f4471576e1b51d765d2d8e7654fb45
  | 6, 22 => 0x824212e9823172d8821d4c27820ffc8d820b8bb382064d6581e42a9981beffd981a2cbfc81a1dc0b816c7166813a63b2812e194081209a198105d95481035d2280dbdf5c80c7fa8580bdcc6b80a888ea8091c2f1808545538083098080610487805d8d598044f6e580439be880337f4b7ff10f017fd2b31c7fd002ff7fc976477fc04b4e7fb80c6d7fa84d767f8a21047f637e1d7f5b88137f5955507f4c68d77f36a5307f1c29d27effffba7ef826717ef7cba97ef6d6377ed45e937e7b3de57e78e3fe7e7658d47e616cb17e5dc07f7e4bf3c27e28e3cf7e0e149b7e09b8877dcaccc77dc74acd7dadcc8e7d80c0ab7d79a5877d52f4a47d4a436b7d43a69d
  | 6, 23 => 0x881c3b6d881ae44f87e90c6487bda01f87bd450b879e68a4878faf85875d8dfa8755af518746ee648746baa8874461dc8743ee6b872b34058722aa3687199b8187191cef870591cf86f8ce0486bf661c868bcae086810dd98643348c861c37dc85e0b11f855bb7f98552ead48541e6c584fccbd184d9857284b750ed849fcae6844dc60e8444869b84446621841c5199840d7ccc840a70b5840206a983ee022b83e0258e83d7f89b83a9c062839bc22b83998e3383949de3837eafbb836d6fc983539e958349beaa833ad394832cfcc6832ad8b7831cf515831c8a5a8301c05c82f9f12e82f225d882e9962682d62f5382b86d38828a34ff827da7818272df24
  | 6, 24 => 0x8d0f9c0a8d0dc9b98ce7849e8cba81518ca51ea08c9b011d8c76a8d48c4ca8018c4b794a8c236ba78c1fd62d8c1170878c0b847c8bece2fb8b85933d8b766b3b8b6e36028b50371a8afd75c28af97dc18af066f98aeb8fb88ae36bc98ac5c1458ac24bb58ab6b36e8ab2318f8ab217bc8a9fa6db8a81f4ad8a7089a78a65e23c8a5695df8a3672408a34f76c8a2cdbc08a29cd3e8a18fa238a0dacb28a0c08c08a08d4898a0383b389f5b81389f5a01189f3db7e89ea70d589aec08a8989ed4889852c93897c50e58946dd2689166d87890747af8902efa188db829f88c5b79a88bcbace889b845e8888c9e7884c423188272ad88821a5b488214ab8881dc090
  | 6, 25 => 0x93288cfe930ed38a93010beb92fa54c592e6819e92c7dcab92b7f21192b2a43392a96043926671a6923926aa91ece2ad91c045f391aab75291aa09ee91a85148916b9017915b3060913906f79118f2329114ee2a90fd6e0390fbd24a90f9298090efa89690df8fb490bd79359081cf049077781090714ea59070b4e690263b669024cf4c90202abb8ff423138fe699348fde104f8fc0c99f8fc0a4598fadd5768f7d1bab8f6426488f53ba7f8f519b948f447dd58f39f69d8f35e3838f1d20158f0a0c458efab1808ef3a4378ed5b2bf8ebdfd798ebc48e08e14f8928e0bd8058e00af7a8dfc68998dcf62c68dc238eb8db263448d87af068d58e6fc8d2a1b62
  | 6, 26 => 0x98f1138d98e36c7b98da140e98d8bccc98a83f59989e508f984b93619847a1c297ee298a97e52eb197ca9a6f97aba2fb97a946fa97a7848897942172976b5180973c59bd9719da8497199c2396dc14bf96d3f7b596c4db0596c1fd469688fb58966817c596643784965bfea79622af47961a948995fd127f95eff2f295eda7e695ed75d795b9be8f95a7e49695a5790b95805ebf9577e7ad9562efe795521fb294fd869194f0157894efa3f894e7b02b94c441ac94bb91039493f1df946814dd944feb839436267f9431702c941a65ec9408bb2293fca1ae93f6784393d266b293bb99a093a4b7de936a0d26935332f5934ca058934c3598934a29489337456f
  | 6, 27 => 0x9ee9d86d9ee979ca9ee8fdaa9ee51bae9ee2fc6e9ed2a53b9ea89ca69e8382ac9e77b9f19e69a7589e68bd399e656f6a9e5e6a099e28f5ab9e0ce7899dfc41e39dde94449ddc19c29dccd3d09dca5ceb9db24b729d90ff929d8eef8d9d7d87be9d754a169d68777f9d65bf3c9d1ecbc39ce0ec429cdd57e49cc4a53f9cb504549ca475579c8f176a9c7f14889c178adf9bbf1e349bba215a9bb891569ba4fc3a9b6995939b5749969b2f8cd09b1a4f849b060d6e9abb8a289a9a95f79a86eef69a8600cc9a651a409a3c86029a2fb5dd99ef1dd799d444bc99c114d899bf2c9a99a362359999a4e4998fa584998ce61b99808c24997d0bbc996f14ab99467567
  | 6, 28 => 0xa3f894eba3d25992a3d01b5aa3cf6d3fa3c5c7bea3b9a375a392878ba37ee83ca35cfd3ca2e8a713a2b342f0a27aa825a276c6ada2677bfaa255130da2503d3da234e404a22ea5b0a218710ea1fe1088a1e2e4d8a1df63dfa1db0ecba1d8d714a1d0c07ca1ca3707a1c2b12ea1a474e3a192e0fba1892180a14d63d6a133f4d3a126f679a11d0016a0d838d1a0d7918aa0bf9eaaa0993809a08c73c0a0608de1a05e96c0a05d14d2a045d3e7a045bcaea03d2ff3a03bbf51a01b8a4ca018c897a00bda35a004a711a00375ea9fe8bea99fb9dc6f9f9563d29f8ae0a09f61f4489f58deaa9f51878a9f3f73b09f2eb7e69f2c72ec9f1a25739f16bc9e9efffede
  | 6, 29 => 0xaaab048eaa79f4fcaa3296a5a9f0d01aa9dbbaafa9a7f977a98398f3a975e4dca95b2239a9534a23a9196e18a907b8e3a8ff56a3a8fc3611a8e9ea14a8afd1fca8a8ccbba8940282a87131bda859443fa8436620a82bb8c1a82ab8f3a7e64a35a7add957a78e6534a76cda09a75c0c5aa72733eaa71daa07a7132ca2a6e117b6a6bd5cd7a6b533fda69db951a695848da693bc8aa67db735a671d220a65948dca64d09d5a63d7091a63adfd7a62254c0a5cef4cfa5ca1ca6a5acf87da5923b57a58245dea5732422a56874aaa537ae56a5363430a5200459a50cac8ba4edb26fa4e0dc78a4d7ca91a4c9e637a4bd6be9a4a3837ea4a181b2a455c42aa455b929
  | 6, 30 => 0xb0526245b04e3721b03febd2b03ee8f2b03ca71bb0215703af905cebaf8dc456af7880bfaf70961eaf62f02eaf543c18af2d7978af16b136aedefcb9aedc7ea8aed68aaaaecbdfe5ae7e3a9fae7c8b0dae70d188ae6945c9ae62d9dcae4c6ec9ae3841bcae0d16f2adf73ae4ade9db15adda46ddadb14b5cadae2acaad9436ffad798a0ead6b520bad4cd646ad464766ad3a62cdad20936facddad7aacdc3372acaac1f4aca39ab9ac9ab39cac845497ac508047ac269518ac2537c7ac1d4406ac0e0113ac0d8531ac08f2b4abcf9ec0abb5cf26ab99d814ab81ec76ab3b9560aafdb8a3aaf87f51aac7e744aac54d61aac31883aab63cc8aab0fb75aab0135d
  | 6, 31 => 0xb54e2e38b5399280b5285203b5185c72b506369ab5002bdab4ed1118b4e2c7f0b4dee07db4d962f6b4a79634b49fa8edb496a211b496305cb4790ae8b454be15b448d530b43a3b62b437a193b42a16c7b400acd4b3de4772b3d47f07b3c18191b3afbc26b3a9f0a8b38de71cb37bcea0b37bab2eb373e073b33f98fbb31c17f8b3009e7ab2d9db6db2d51cffb2d2fc5ab2cebcccb2bcc0f1b2ae8922b2a92f9db2a0de32b2a00218b2974d00b295deb5b219bac1b20e1843b20b4245b1f3cf1eb1dbf2fcb1ca4aa8b1b13b0fb179d1a8b15d0503b15cb6adb1558f72b153004db1428448b114986bb0f3a269b0d72c80b09dde73b0980c22b092519eb088540f
  | 6, 32 => 0xbbc765d8bbc34193bbb6214cbbac305fbb95a876bb6abbc0bb698a2bbb5f7bf1bb552d25bb335c9cbb301855bb2c1d5cbb203323bb19fc71bafdb843bae66fbbbaca7039ba9c419dba831871ba39020eba26b787ba170c41ba093f6ab9f73a42b9f439cab9e25cb3b9cf17beb9ce2fa6b9cdcf3cb9c62239b9b28669b9b0acb7b9a0df85b99d1b60b994bca9b98347cab97fc8ffb95247afb93fb681b93c7dc9b9181cffb901f20eb8df4fbfb8940125b81d72ecb7dd04f8b7b2899fb759fa36b74c0a98b74941b9b71c1498b6de4355b6db549bb6db38c1b67a28a3b65dd52eb6555e1cb64ff35db6491b28b63bc650b6370bfdb5f47901b5c0453bb55a2621
  | 6, 33 => 0xc120879ac11888b3c1089cd1c0fd80ebc0920075c072144bc068d010c062c9cfc05fca4bc050b0ecc0454128c04388ffc0380dfcc0170c47c00c2e55bff548c9bfe8a085bfde7888bfb60e33bfa874abbf89dc63bf80ccf2bf80a1adbf742143bf66c695bf60f91bbf5e68cabf3de6f0bf24d2c7bf0577aebeebbda3bee0f14ebec8e22ebebd2cbbbeab1a85be83e5c7be810c77be646024be52d43ebe3bf042be28c417be17c171bde89ff2bde2bd91bdd81e3ebd7aae14bd74dacabd3d36f7bd296e9fbccf67a5bcc04fe2bcb5f9c4bcb3df96bcaa8655bc4c259dbc4bdfd8bc284b3ebc2468d7bc09aeb6bc08d026bc0764febc0704cbbbfbc9c3bbed9928
  | 6, 34 => 0xc6103066c5fd5e6bc5f9dab6c5e980e8c5e477c5c5c8d6c4c5bdb057c55c1023c55415dbc548339dc528327ec52120bcc51c6a56c502a5a5c4d6fbcac4d12d3ec4c90100c4c61fd4c4b8e231c4abd64ac49c84c8c48b5772c47c520fc45cd715c4566b67c42cd1ebc42b56edc429f759c418ffb0c413d900c3f0f301c3c9ac7bc3c4a733c394d591c37ad6e7c35714dac33bb8e8c336e130c33360e7c32e2226c31a3ae5c3193a52c302b53ec2e99638c2dc00e2c2d474bfc29c3dc3c2966069c282ececc266d834c25b12c0c2285febc1faaf82c1fa7685c1f9021ac1f2a3d0c1d63ea7c1c9a6cdc1c59a38c1b5e0ecc1b56949c1b47ffbc13b630dc125c4ec
  | 6, 35 => 0xcbb07abdcb99a2bfcb69fc21cb68b120cb36e57bcb0a94cbcaf82cfdcad7f953cacde328cab7d73dcab49e3dcaae937eca9d2391ca966c7eca8b0d94ca801a3eca62abceca58b31cca38066fca297d51ca285b07ca1205f5ca0653c0c9ea613bc9ce5f0fc9c633f1c9b8048fc9a79702c9a2699dc98fb786c981b01ec936baaec913813ac9082f62c9013045c8da44a4c8d66e65c8befbcec8bcbef2c8b8b8afc8b2d8f2c8a4bdc9c87d9bc2c8597a77c848c5bcc83b9290c831541ec7fbb09ac7f28ae1c7f02834c7c5d55ec7c0a464c7b238dec75974f2c7490dbbc72df7b2c7213e39c7098e7dc6f3f95ec6ac6b3ec6a1d484c6675e02c6456ce1c637a140
  | 6, 36 => 0xd08cda4ed070319ad06a11ddd048f25fd03cc628d02c0498cffd794ccfe8da34cfe19cc8cfa5e112cf994254cf89ee0ccf7b966acf683322cf54d149cf352890cf1a65bdcecf783ccec94ed1ceb5b1c6ceb30e0bce9837e9ce822151ce81e96ace7c5a4fce7b1d89ce7a4a4dce6a62a9ce61b0a6ce5a5944ce3d56f9ce372ff4ce30f55cce290eebce1dc8c9ce132102cde62272cddf4c90cddb5110cdc134ebcda92b94cda7723ecd9cbc7ccd9382a8cd830333cd70f087cd579a6fcd56adafcd20e4fcccd97be5ccb4ea86cc8bbd41cc72991dcc724561cc3dbb03cc2be02acc1b0ff5cc1369a4cc10aa7ecc0061bfcbfdef38cbdf9e0fcbdb2f12cbd332f2
  | 6, 37 => 0xd7710efcd758d46fd70008bad6dec0add6d4fb16d6b08874d6ac95d0d6a3a6bad693cbb4d6695fc5d65d26d6d62b251ed627e941d5fbc634d5ca8787d5acb028d59bf783d58c1c7dd55c8165d523920fd5222653d4e0d2fad4ddf7b6d4b2b3b0d4919ab1d4878ce1d4619254d42f64bed41e9489d4105446d3e83490d3ddd85ed3c9dd3dd3c105cad3bd32c5d3a42868d334160ad3315ec6d2b4ab54d2977613d260e05bd2517d30d24eb135d223065dd2190398d1de03e0d1c5a1a2d1b2f675d1b1407dd19c6ca2d19bc33ad1934c55d18e0737d1847a6bd178f44ed169122dd161a9ead1539e41d1424602d11892ced1073426d0fb6d0dd0f5aeced0936b12
  | 6, 38 => 0xdde30a25ddd217fcdda03d9add8c0758dd87fb4add86e255dd866151dd82b20add6450fddd4c9cc4dd467f02dd3090c6dcff4198dcf96d59dcd8d293dcd70201dcc9e4eedcab40e7dca7e015dc9deecfdc925490dc873a2bdc845821dc715342dc3e167adbe06c38dbdc6f38dbb1f3dfdba5c180db90b566db852712db6f24b4db627d2ddb3c0411db22f5a4daecfb10da73dd4eda720627da5501c4da452de4d9f9fb5ad9d121cad9beb243d987feffd96769acd92f344dd927bc43d8ec7b58d8de4abdd8da2f5bd8bade24d8a555bfd86083a6d85376d6d83bcf6bd8292509d8001714d7fc7df9d7e05fd7d7c8ad1bd7c3da68d7b51be9d7abb641d77fb036
  | 6, 39 => 0xe37a1297e3563328e35483dee33e0e3be33296eee32fde42e329e21ee2fde3a9e2ec2995e2e21da2e2a1366ce29ece69e2523253e2377910e2306b14e221046ae21645b6e2146329e20a0008e1fd7feee1cc9e32e1c6bde3e1c56b03e1b627efe1aac905e1a0f5b8e19fb2dae17f4306e17ecef2e177f88be172745ce16a16efe164f719e0f600fbe0e97a9be0bfa669e0b33483e096e3e6e07966dce03d9a2ce031f405dff178acdfe126d5dfda47cddfd9be02df9ff68cdf396e97df392962deffab2fdefd2283defd0105deddbc76deda826fded18057dec3813bdeb166f9deb01a64de29ad41de16c8f7de167681ddfcf380ddf97424ddf6ca15dde76b1a
  | 6, 40 => 0xe9d2dd78e9c3f23be9b06a39e9a6b234e98ce100e986d3dae985b134e980dfc8e95e0499e95b9990e94dab4be915fa77e8cd8504e8b84c71e894e4f0e8878dd3e87df76be833e13ae7f60c43e7e1b63fe7c37208e7a6d6ebe794125be790dca1e7772d12e7682746e74469afe707d935e6cb7e08e6b25624e678b29ce6527f1ce651a793e6501e5de629ed44e6246915e5d59c90e5d34e12e5cea4bde5c50478e5c29de2e59b6f54e56e9872e54da7b3e54d6a48e5218b8fe51701ade4def21fe4d78f2fe4d4de3fe4a9a4d7e4959b00e48bb2bbe486e758e477a166e4514970e43bcd28e411b750e3fad28ee3f5d5b4e3d70c28e3b57873e39955eee39119ca
  | 6, 41 => 0xf101073ff0e4da2cf0e3c17bf0d8e625f0d7245cf0d5394df096bf7ff086c4e1f0500f92efca198eef8dd24fef6b2279ef4b19afef1429c6ef0e005beee05a1eeec41fbbee9da24cee9955b2ee894bbfee7d97d0ee578ae0ee5702fbee3471c1ee12c54dee0ff952edbdfa38edb6f254edac6687eda42904ed8799a6ed4de9dced2150faecb79e56eca63f0bec9ca69aec854585ec58e4b7ec54ce04ec4f1286ec06c373ebf14246ebe74499ebd47dd9ebb20972eb9cda82eb8dc3bdeb865a11eb70d61ceb6d6717eb411ffeeb361b82eb2ae8a4eb22c9f1ead5e889ead486ffeaaa5a3bea809976ea78207bea60ca56ea3970c7ea29b5d2ea180f91e9f08e5d
  | 6, 42 => 0xf723c54af6ed0248f6ea8336f6e774b1f6e568f1f6cda37df6b306e9f6b278b9f69881caf635b228f62c606df61649e1f607b859f5e1b276f5d9c62ff5d5c256f5c7e142f5c17eccf5b4feaef5a7ad98f596cee5f585ad9ef55cb6a8f54ddd4ff548098df528b1c9f524d58ef51cd0e4f4bea8a3f4aecd9df4a180dbf4839b2cf47d59d8f473c11ef458f860f42c5ba6f4161fa1f409828ef3d9d5d8f39c7508f34f9705f34e55e5f3272677f3181916f30425ecf2e946dbf2de105ef2a008caf27aec1af26e4afff24a30d0f23cc139f22cba0cf2079b14f2008400f1f05dbcf1e3add1f1deb6d0f1d855c2f1b3eecdf18935c8f1750596f160d5c7f15cb466
  | 6, 43 => 0xfc7745b2fc4d9efefc2ca49dfc1db866fc0c1ba1fc02cecffbfc1191fbeca1d7fbbda95dfb9ff99cfb97c578fb964055fb6d2ecffb641540fb58f667fb3b1451fb2a6b1bfafa525cfadc0168fac83e9afac0f34cfa9ed8c5fa9b48f2fa92033dfa71cf93fa593483fa41f163fa37a257fa2bb521fa275381fa0eab61f9fdb023f9dbda56f9c70b72f9acc7fdf9ac1b36f9a8b337f9a14696f9963cc4f9838d29f97de288f975cd10f97145d3f968b674f94ab1d8f93b72b7f9115a08f8dbcbfcf8d42d78f8c8145af875955ef85db49af82506b3f7f5ecbef7e2eeb6f7b61aa5f7b59f11f7aeb607f79b8283f7945398f7878f59f75bcadaf7457ba0f741f9a6
  | 6, 44 => 0xfff0983cffc21017ffa334e7ff684333ff4d01f5ff4ba807feff5658fed666d2fea4e05efe8ba7b7fe869be5fe8511c5fe777aaafe5ebcb6fe4b9551fe333b6cfe2195f3fdf9659afdf4a2a0fde9de4efdc052c7fdaf27bcfdaefc54fd850624fd76da79fd142868fcf672a5fce81ea2fce5d8fafcc8363ffcc2caf9fc80ee86fc7a3de2
  | 7, 0 => 0x399263e03643482033ace870335143e0331cac6032ca92b030e9c200306fda902fbbdeb02f5fddb02f038a702d3625402d338cd02d2858002c57eb202aba4e8029724fd028e484802828f6e0265ec620247b4ad023e5948023e56a5023cbf6c0229321f02210919020a349501e806dd01e1719001dfe0b301dfbe0f01c4f96a01c3b20001be086c01a5ef43019b811a018fecda0186b89e01766d810170881c016d7b82016a5eb10165b3a3015f4010015cdda00142eaf2013fb68e01271ba701189fc600d64fc300d0a89800c5072300be1df100b2c0750095323c008025c0006c8901005feef2005018a900419cc8003a91c200252651001f2388001528ba
  | 7, 1 => 0x7f8a01807e630a307e435f007b8122807a1618d07983db6078c515207852a5a0779d67f07609fd40757b04c074e33b2073325e0072330e4071ebcc607053cc806fed3e006e4120e06e0c14b06dc1cba06d133fa06be2fdc0690e69f068d4b13068794180682030e0672c3e806623baf064c071e064820340630021d062c153d05e0f05005c6c8a205c4941a05b8ad5a05b2eac505ab6a7705a43f9e058b24640573298d057257a40564b381055134650544cdf605406a460532d2370518bc3304fbc89704e13ce004ddb57304715e160455f5dd04375bdb042b32e20405c08203f64fab03e863b503ca3a5803c4280903b6a79003ad58cf03a7a7ad039ed434
  | 7, 2 => 0xb2284d00b1fc7dc0b0d46330ae3d8e80ad8cd4a0ad79ab60ad1cc270ac78f9b0ac3454b0a9cd3050a9b02040a92e5090a75aa570a6f545e0a5db90d0a51d1c70a4a18090a3a77c00a38ebc80a2632930a200d4a0a1c88f40a1992710a18d2fd0a17f4570a0eeb570a01adfb09c8d28f09c7201e09bde8e109baeccb09a2b5fc09980d660993718c098a34cd097a53e009778f68096465950962c96a095537f9094cec42094ba77a094a91aa0931d26309313f1d093090f1090b2c30090422d80903c1530903393f08c88bb708c07176089aa0f8088669570883b66b087d45640858d1ca08359101082b9e3d0828fed7080ade8608028ac807fd770407f8bba5
  | 7, 3 => 0xe41de8b0e3c34370e2d6bf20e14c05c0e1170b10e0b84730e0b78ed0e0866650df384db0dd6cf3b0dd55dce0dbd20e90db9ad4e0db6ae630daeef0b0d6a41550d55105b0d54b8f90d4b6ee40d4180e80d385e100d2f75e70d243b880d1b217c0d16ec7b0ce919930ce474970cdeb64a0cd48c5c0cbb9b490cb671530cb31c320cb2fd630cb2e1170caf6bbd0c9f1b370c952ada0c9328990c8fcf4b0c7a3c4a0c761d620c7515ce0c3025590c26e5a30c1f09b30c1ebdea0c1de1fe0c12948d0c11c00d0c0603c10bd00f4f0bba67360bb0c8990bab8a350ba8a9e60b7770420b70e1e80b66943c0b5d6d290b56d81a0b51b6a80b3f3fcc0b32c2c30b236e97
  | 7, 4 => 0x1268a31c1255565b123727b51231c29f1229b727122391de1218d9d31205328f1204560911fff64c11e861ff11e7921f11e39ce011c9fc5911c80e9c11ab685111a63a90119a205711781a331158bc8d1149f22211428062112ec5f5110084d010f945ef10ec675010e2c1d610c7913810c3b4c610873aff1079dc01104dd56b10473869103db42410391595101cf3100fb89c5c0fb172a50fab0ce90fa701a80fa478c80f9da3060f8f22d10f7d0cdf0f4d50c40f4449ac0f41f2140f39231c0f3426420f2b53bc0f27162b0efb34120ef2837c0ed4fd100ed4b88e0ebd9f7e0eb3ce750e9b16d60e86711a0e7b5b730e61175a0e5684bd0e499dbe0e4468b3
  | 7, 5 => 0x15befc2915b8d2ee159e41e5159dc5ad159b56a6159b4cde158cf507158c99481583f47915822a4d15653d681560131215554fd0154ef378153cb61615303b88151be2a114e7f92b14e08dd114df93dc14d1b9a314b7c4bd149a4ea1147be17a146907d9145be6f114572b6314352eb41425a526141f8fdd141a49b2140ddc3213ec0a3313c8287413c64d7e13b4922613b478a213b44d2d13ac2e7a1383ce79138177d5137f72bf137eabf91357233a134f3e6a1345c7c513450253133bd655133647571332ca01131b18441308754612ee61b212e4a74a12d7b18312c08b4312a677d41294c1ca1293ecd8128f0b3b1288b046128628ed12854d6e12805c6a
  | 7, 6 => 0x19ac22b5198257a31981400219728323196c97d4196926bf1968ee0f19689e57195e4838195297911950e2f9194d07b41947f11a1944fd5519324a8919257c81191c880718fc4ac618f64aca18f4e10a18f4153718ecbfe918e7236d18e2799218c367c318b98c2018b812dd185ae160185455b6184e84e3184d3c36182077a4181b6ec817ec8ed517e0543f17d900ce17d3862217bee38a17bc20f01796a80717919cb61769b9701747ce40172c0c58170706f51702826616fd86d616c879a316c4ecbb16a73b5f16a13f01169ad4dc168319a4168300691682538b167bf1121662e90c165fb2a61656f99b1635ced6161b607615f1c55f15f0416f15ebf2fa
  | 7, 7 => 0x1d0839f91d00799c1cc877551cbc6c011cb356241ca711891ca1fc5c1c9476741c9385c61c880e4b1c7f660e1c7962b61c743d161c70d8431c5f3cfa1c567a591c54452b1c166f5f1c1160c61c0377111c02e4e51bf4b44a1be6d4a91bdc203c1bb8628c1ba9074c1b9b06e31b9aea6f1b91cdf61b77905d1b5aa7ce1b57338b1b4cc9951b3cdc8f1b30b0d61b249c4c1af7262a1af0de741ac426e21a939d131a8dde0a1a7cb64b1a76b50e1a4d4b5f1a34d3201a2dd4781a28899f1a2448241a19db761a0a201f1a0397ba19f1274919ed676819e3796c19e2304119dee4d419dc4f5a19d6e25419d3606619ce3c5219bfab7f19ba77fe19b3ae6b19b15e68
  | 7, 8 => 0x20bd10b420b6d82820b4d99e20b45b6820814bc4206d00e32062b85a204cfb9c204499a9202d9691202b40b22011cf641ff8840e1fe30b431fd0b1ef1fcf789c1fcef5c61fc35d531fc1b3651fbbaa661f9748ee1f90ee121f904b671f8d1cd91f865e5b1f601c511f11a9931eff0ac81ee037e11edc361d1edb94fd1ec8714f1eb906901eb1f0a11e9a33da1e85d81f1e82e74f1e6974ea1e6353211e586d1a1e56cbc31e495c2b1e35e4141e2477dc1dfefc6d1df3a9141dd9276e1dc7c5df1dc40f4c1db36f6a1dac9b8d1dab82391daa88951da1c6791d84f2641d7fe65b1d6e0d671d66143e1d57bc371d443b771d3ed48e1d21fe5f1d1e25bd1d1a31a9
  | 7, 9 => 0x23dff6a623d67e5123c39e4c23aa133923a558352399309c2394a64e237ae32f2363757d2357c923232fdfb7232443282316e1e1230a68762304e19022f2b39022e36ade22ce1c6622b12ef022b0f35f2296124d2294f1332290b61e22712332226f3018226708832261afbb225ae870224012e62237d75a222383cc221bd38f22111fa621f5914321f0ebfc21f0c94721da66e821d8acf321d6d25821c06e8b21be55de21a1417421905012218bfd292185dc3721701c6821677a512161cccc214d3e8521315ac7212934402125b1672118d8ca2112506520ffcf5a20fb4f1320e5fe2620e5768320e3556c20dc7ec920da045020d3d93220cb0c8a20c3fe2c
  | 7, 10 => 0x2726dd4727240048271db6fd27183cec2716b42b2709b68a26e2372a26d06c1026bb68d426a960d4269d048526716826266674dc2653362d262e408226288e0a262615ab261a3a6d26144d3626099ed52602006025fd7cc625f8f98325f197ff25c7bf3b25c57f8825c5372925b4bc8e25b0202125a5bd0325a39e99259e3e1c25836aef257d279f2575f2e525720095256f056d255eaa5025537b9c2549209625203864251bbbf924ebf29024de429724d5ba0324cbfbe924bff09524aa78c724a7070224a4de902485e17f24831ff62473a81e2472918f244f7a0a24308e45242a74e02422aaa3241a1c8a241a19e72405f5cc23f4969623efb98523e95a46
  | 7, 11 => 0x2a5af2ea2a4e745f2a3e98622a05480829ecb9ad29d7aeeb29b5cb3829a3eab4298caa25297cc0d429767615297400f8297019d6296a6fd9293af780293a4a23293089a8292d555f292cb8d429282edc291e417d290449ee2902148e28f8703f28f432d328f2496d28f04e5128e9a04528e07b2128dc699928d0b9a828ca102528c7a7d928b7dffc28a5bcb4289b7f93289b69732899599428992b9b2871e97b2870b3da28708577285b1271285080302841347c283f1c4d283877c8281da14c280aeba427f2ae0427e375cc27d27a5a27c3b72727bc39d027a4a84927872db92780111f2766e82827591a1a2756ac29273cfc3b273c4f3c2731a4422730f4cd
  | 7, 12 => 0x2d48cd4d2d47d4242cfda1512cfceecc2ceb381e2ce1c72b2cd9d1a82cd48a3e2cb128462caf149f2caf054c2cadaf6d2ca863242ca651be2ca5acfa2ca409f32c9aed5b2c93efd32c8c60822c87d0ef2c8637172c7be8862c7696b32c6d96192c60eef42c2419fa2c1418762c05dd8b2bfbe86e2be59ae32bd14d9c2bcb8a6b2bb14cc92baf016a2b8260c92b7940bf2b77caf02b6d142c2b351a482b32ee6b2b32a9b92b3290202b27c7bc2b27727f2b235cdf2b20bb712b180f542b08aee72aff1c0f2afbe5a92ae781b92ae6ef722ae3339f2ada82fe2aca669f2ac865b32ac5b9242abf74ef2aa950482a9ab5fb2a97eee72a7f6c962a7b5da42a71ab6e
  | 7, 13 => 0x307c5741306bc8b9306461c73045a0523044b910302f8f99302a0ae3302014d83013e9e230056e012ff39f242ff0c8502ff00c9c2fdcce072fca040d2fbba9302fa0d4092f9ebac62f98e42b2f928bce2f8a205c2f7e31ac2f5b45012f4bfe372f3d7c162f33f4072f26c8002f1086872f0ad7e22eff80e52ef501342ef118992ee11b4d2eafe7402ea3657f2e8cc1e52e67bff12e46958b2e43c3c12e2cb24b2e1f778a2e1d68462e1add622e19b6e22e11824d2dfd8d012dee6c4c2dea309e2de05b922dd5e4112dca65fb2dba570b2db8ca292dadc47c2da1094b2d9b9f0a2d9502332d923b992d882fc62d7c04de2d76f53a2d727c8c2d6782ad2d528c3d
  | 7, 14 => 0x33ec372c33e34a7d33d9a15133c4485d33b8069c33b2c29e33addc963397ecf433945ad2338c9ad2337ef3c9337098c0335b2d88333fecef3330131b3326806b33102a5c3309ff4532f5b1f632dfb21b32cb9e9132c69f3432c2068732ac8e81329e3a8f329c2557328aacd032887c6f3282650a32681bf4325efc5732559f433247800a322dfbd03209779031f51ede31f3ad7631eb022d31da1a7e31ceea5331c32ec331bdaf9d317904b9316e3c87316df46d314f8557313e553b313d76fc3139c5a83138e2b431382bd0311656bb3107d3ae3102705630ed24d930ec4ec230dd2abe30da716d30cc38d730c1fa1330bf5dbd30b123c5308f3f3f308ead5a
  | 7, 15 => 0x37a11493378a8f7f378a135f376a4f69375c328c374f82cb374100aa372231663721b0ba371fff31371be02136f0ecf736f03f6536d40a5d36d14c1d36cc2a8236b0e61836adfd3e369cf6e636943fcd36817d7636727dff36607174365e186a3648c2b73622fc1e3620a030360793ed35e23bea35db239335d968a535d192ad35c8b376359155a735907712358f846f35895b0435715276356d3bf93564cd0835636ed4355b3601353ffe89353f367835389f9735300fe5350939373500736034e22c1634d1c21a34c7ce2534c730bd34bd92e334b3dda734aeaf243497d1de348ee9a3347b000a346473883457b942343baa9e34033b3d33f8bf9833f8b6f9
  | 7, 16 => 0x3b22fa393b1fa0fa3b13b3de3b0bddbf3b02a7df3aefec363ae95d773aca73853ac40a993a9deb413a99cd023a8e31643a8927f03a8916763a8387663a8042a23a7c24803a78ee1a3a76391a3a6bda603a6372fa3a5731083a46f6ad3a4179283a3b4fbd3a2abd073a250c583a1fbb533a1f30b23a046aa139f12b3139bb472c39ad638a399d2fed398071a739641571395f96ae395514e439253569390a721138f9f1d038f9c94538df448338de45a838c12eb938b7381e38adba9c38ab9cc13899b8e13893beba38879a07387cf532386957cf385fd14f384956683839ba7d382d8f773805db1037f723b837f656f737f131a537d7a33a37cd88a137bb3b28
  | 7, 17 => 0x3e41d5433e3266603e2a98cc3e245d843e2424c43e209aba3e19f81b3e1439d73e098a5f3e066e433de6cc3b3dd5c48c3dccbcab3dc8296e3dc5a3153db7691b3db318ab3da22b0c3d9dd74c3d99f5103d927cff3d6b71c53d6a1e6d3d5db2783d4d45463d4d12c53d43831d3d35d18c3d3209773d2434913d1fbb2e3d1bf2473d06d4c03cfbb5063cfb4b213cf600ea3cf1100f3ceaa2313ce2df743cdd86b93cc98e253cc5d5be3cc117773cb7623b3ca51e343ca342aa3ca233863c7eb0e93c7bdb083c5fea2a3c5cd0913c4844c43c1c44223c0e27453c0964e83bf8dc673bdf9bf93bd23dc43bcc4b8e3bc2caa43bbb8b303bb597783ba453603b901f66
  | 7, 18 => 0x429c0f90429bb670428d32cd4266f78e42588bbb424c735b423f8f0e422d12f34208476141f44f3541eec1fc41d3439141c7521f41ba41a04197cdb1417c5d42417604ab4173da3e4171117d41588a4441562fba4152ba2a413b39d34101164340fdf0b840e7045440e6327b40d19f5740bd4a3540babcb240ba3bb340b04b7940a1669c409d738840811af0405b725140587af6405648194048980f4027bccd400633023ff9db8b3fe11e263fcfecc43fc6f07c3f96f1e83f645ea33f5618033f4ed1d33f383f4e3f1911403f12e7d53f120aec3f0ea2f53f0915563efae0763ef2c9303ee9788e3ee60e733ecfc2983eca17bc3eadf8b13ea1244f3e4e0e94
  | 7, 19 => 0x45a8584945a49808459ded53459a7aba4566e491456621344561370c455b33364559b20f4553c501452cfb5d452bb7f645256a4c4512459e450f15c844ff399a44e3171544e281d044d80f2044d5ebfc44abca6444aae862448b5842448a93e84488eff644828ec6447f5f9c446609b644656a0c44637b7c445383ff4452ac384442bbc5443c3cc74438db0444333198442d00d1442c5ec6441d36e54416535c43d9513043cfd02243cf6b8543c11da543bdd24743bbce6943b24b3943a70ae543a4bde943a00a7f439e382e4376329d436bb9d54357527d43512912434d0023433fa33f433f0da543358d15432ae507431d689a42f9159c42f3c9fc42b870d0
  | 7, 20 => 0x490997204902fcff48f9d24b48d4b9a048be36e948ae4b2648a30f4848a0c9da488bcd03488b4d574879a9734873125e4861424c4860daab4856c310484c1ca3483be7674805c7da4804f0f947f9e3e047ef23c547e5621747dcd9c047da24fe47b5773047a969a647989971479295b9478a6e5d4787c204477ab962477912bf477294e647610a6f475aa13c4759feb7474bafd14730b72147308869472d1a59471ff409471e1d044712418846f3f1d646da15bd46d9577146cfadf846cd9c5046b17d4546b0993046b04c1e4697f60b469151e1468febfb465112ce461e683b45f4fb8345eb319d45e428f445e12de845db788245d9492045d63c9845b5059c
  | 7, 21 => 0x4c9756d04c91aa374c8d80f44c7de44c4c4f89514c495fe64c41a4724c35789e4c24813e4c1c1e684c1021324bf51ad84be15cf54bc0d4de4b9e16244b9c124d4b994c934b9779ef4b6d7f204b6ac4ff4b685d854b5abdb94b5a26174b54b0214b4480574b4292394b2460544b0d46544afcfe734afc9a304ae74f974acf5bef4acd49174ac781234ac694f44abb17904a97a0934a8e4a264a83e25a4a7fb0504a6e249c4a4cd7ba4a4cbebc4a477bf64a31c2ca4a04c69849f3dd0149f1948249ee266749cc1a8349c58c3f49b6faac49b1cb3f49a1a3af49a0cb71499f41ff499b5245498aeb90497fc68c49741a89495faea749486086493d4cfb4926b510
  | 7, 22 => 0x4fe54fc54fd423654fc4320d4fb750c94fa4e9104f85907a4f47ef4c4f3f04dc4f39f6e54f2308104f1c75a54ef648fc4ee3b7834ee29ddf4ee201a54ed591294ecd1a174ec2ef5a4ebdb7684eb3f16f4eabf50f4ea3893b4e8393474e83672f4e8225634e7780f84e732c964e5a8cf94e5542564e3c11704e31041e4e2ff7f04e18fd684e10be834e086fc84defa2b84de363084dcf06ac4dae62e54da74c4f4da171e74d9636cc4d7c1ea04d7b070d4d5504014d5415874d49c51c4d3d42104d377cf14d21e0a34d20604a4d194e6b4d121f5c4d0203e74cfebf194cfa2ad14cecc67d4ce69ba94cd2cb034ccd68b54cba213e4cae6cf64cacc4fc4caa099a
  | 7, 23 => 0x5359b3fb53561912534bec195344c02b53400374533d603a53272c7c530dd69552eb007352b2351452996d6752979a76529557c15280fb655270ec6c526f455b5267f2a6526187ec525ccee852504350524a8fcf522e4789522a1f4c5226ff28522332d0522087b852084b2c51e1ba9751d54e5151cea8ce51ba44bf51b439c4519c3b7e51701364516061af51529dc4514047fd513f899f51044011510295ac51005bb550f4e59f50f30d1c50eb246750d8e5dd50d592b550c3a09350c1bb7d50c1a5e050a37433509f8ca3508bf315508168075073a0255052d77b5047ce895046459e50429db55040d64c503e3f22502d53ea500d7a315008758d4ff6d222
  | 7, 24 => 0x56abf8c156a3343e569c48aa569515865693e45f5679d04356713ef956590b9556422ef65638135156337c845625d2475618d35156165af2560e5a52560989cd5604927d56001d3455f8209255f262bd55eaa36555e7a0d655e3586255e2aca655d9162255ca845455bce1615593c9de55906d53558258035579e83f557784d65573b036556508a55560672e555672e1554eef9755440dc2553eb09b5522f61055073dee54f92bae548e179a548005945478803b546f02b95462d6d654617bf9545424d35442b9e7542a9fec540efd8e53f8e5f453df90fb53ce6a5e53c44b2053c3f8a453b79f14539e25065396465d5391b86c538a83ae537f76e6535d66b7
  | 7, 25 => 0x59e37c0159e1eeea59d8d2e559d2e092599f20be599470e75979ab67596d061b594fa1785943b165592b668a591887bd590e86c458fc5c9c58f9f4ac58ec85ee58eb648158e5b5ac58e3a88858dbfe4c58cb7be458c2ef5958bcfd2358b5a95e58acce97589f243d5883ea505874c9ef586b7d4058612ef15851dd4f5842b2e6583c786758224c15581536f8580cf40058098ce157db40a857d8b51657c4634857b99de157b99b3e57a0789d578e7901578b5759577e2815576b7134574a3c07572f7d5b572879ea5722e12557213a14571999785718f8f75717228e57137ca557106ce856f51c3656f2aec856ed834756d70a4956cabbf056c28bb956b77603
  | 7, 26 => 0x5d017f515cfc81f05cb8336e5cb2c3355cb2738c5ca598645c8704475c7c04cf5c7658015c5761535c46243c5c4617e25c373e095c2fb90f5c2c90b25bef74535be7e2d45bdd80485bdb091e5bcd8fcd5bccee735bc2e7e05bbb23a85b9966485b71fbb15b6624905b60eb4b5b56f5935b4c7f215b3f96d95b3983f85b33f1f35b1760205af1db305aef23a75aedf30a5ad0256c5accf53e5aca5d735abd25a55ab8a9c85ab5fe6b5ab2f9d95aafba365a9cf1fb5a99958f5a910ab55a7232805a711b145a69bac65a656b815a5fdbb45a5f46385a55be6c5a46de9b5a3cffa55a2cc3f45a1ff0525a1effc55a0603555a046b2659f313b859ed6bb159eb4ef7
  | 7, 27 => 0x607909e8605f38b4605c2bfe603fd012602bde88601d50b9601407686013f455600403e260017eb05ffed7895ff7d54a5ff2ebbb5ff18b925fef18d95fe54eea5fdec53c5fced2ec5fcd3a315fae7b465faaa4325f98d44e5f8edbed5f83829a5f6459b65f4dc09b5f4c913f5f42ff6e5f2427395f16df6a5f0fe0325f084a655f0298eb5ed1d7c75ebaaa545eba33625eb355125eb0206a5eabd58a5e997e165e8670c95e7bfcba5e7b8a525e7132cc5e6d15f35e68a6715e3e47cc5e3596265e2b0c335e0dad8d5e0ae56f5e0321875e0044cb5dfc82eb5de69a595db7a25f5db26f455d99ad1b5d97f1e35d959d415d45a2725d42352f5d23ad855d05a026
  | 7, 28 => 0x64b6aefc649ef46b646591ce645d37e6644d152064499c766438425e642041906410c4676401b5b363d45e74639e21dd639d7a8163965c28639357186384a019634cb869633cbe4b63386582632d205c632afeaa6326e6f963087f9663006fa362ddcc1362d8cb5d62bc2e5c62b4f35b62adb27b628c736e628562b1627d29de624ba1d462415fa3623567bb622d0e09621a5fd0621675d862125aeb6205d88361eeb4f561d9161e61cd3b2561bfce0461a590746184e8be617fd3bf616dfee361597ca7613ba4ef60ec268160e6e5d160d6c19560c081b760bc7e1e60b6159e60b23f4e60acc2c760a817b6609ba710608f0109608a602b6088d7de607f8486
  | 7, 29 => 0x6894ae616889fe28686021f6685216786810968968025c1d67fab86667f8c41b67e36ec267d44f0c67c3a34567bd3c87679b211f679a9a75677670876772202d67712c076767de4a675a94b0675849196742a7d3673d759c6722c0136722ad0067178105670425a966f87fdc66cebc7866c18c7966bf6d0966ae513366a12b5f668dd8d9667cc29c6678e449667407a56673126166704cbc6662c3466658320f664bccff664a2e4d6628bd846625159d6608c41365f5209a65f1537665dd7ad365c078d865b8f8bd65b4cf4a656f6b2e655c4e5a655258d6652df3b565295aaf6520552c651e1d7f650c780065033ab064ef0a7e64dc587464bb1a6864b7656c
  | 7, 30 => 0x6b58ac7e6b5844706b5255246b3e29a06b3804a96b3017626b0c1f906afb3f026aefe1a56ae082016ad97ffd6ad963c86ad943a56ac5e7666ac5079d6ac4e77d6abab8cc6aa9d6126a9896326a94442f6a698cb76a5db3226a4ed5a06a3a5f1d6a38ec4f6a3510816a231f4f6a19fa6c6a10009a6a0e132669e273f269d06f0569c6928369be6e3d69b46fdc69a8260969904ec9698f8f776986998d696d0f21696a49e269658b74693e0e7b693b83b46923f2556921b280691e0169690b0d3968fab75868f8c50e68f6355068ea371768e7b9c468e6746468e5b1bd68e057d568d267d368c3f13e68badc8d68b3aa6c68b1740068ae0e9a68adb539689eda76
  | 7, 31 => 0x6e4243826e3412e76e29d0616e22d0096e13b8366e09f0ed6df1abd96df0fec26debd47b6dc7a70a6dbdca856dbd01f26db6f5ff6db1357f6daab9c76da035b16d96b3616d939a626d87aff76d6bc3106d5fa9f26d567dbe6d2616d36d1b550a6d1216af6d041d796cfd717f6cfba4ef6cf69bd96cee2f236ce2bb5c6cd9899d6cd1684b6cb455396c96dad26c95637b6c7dc6ff6c55ce416c502f716c453e1d6c3ef1636c2320c06c2278c76c1448fb6c0ecbaf6bf360726bee9c076be3a51b6bcc8d236bc7b2ce6bc2830b6bb6c94b6bb38dc86bab9a0f6ba8875c6ba70ca76ba0ff156ba0cf1c6b9ca6a46b96a50f6b6f4ef26b6da3eb6b6d09f86b64eb45
  | 7, 32 => 0x71ad405471a90bb6718b2608718b0df9717e297e717b509b71784562716ff8e3715adeae7148cf8b713237627124adf07114f9d671021c5570e8ab9670e5328170e3dc6970d99df770d5ec6770cbec1270be612170aa80fa708c39527084376f70827fab707653cd707160377039788770244ed2700d67677008f9166ff442ca6ff14a9a6fec830e6fe06a1c6fd024f66fc727d96fc2e2136f87372f6f5bcdad6f508a4a6f4f99e46f4a1e5d6f43ea976f36b6b86f2eb18f6f21cbf56f1f7e7a6f1b81706f19fe846f0fa7db6efc04706ef09bc76eeecda86eec8df16edf7c9c6ecf3bf56e9f61156e9604b16e83e6036e7d846d6e7696f56e73d1506e665648
  | 7, 33 => 0x762a3a1b761777c476113b67760b277675bb541d75a337077579e848756a1492753f048475374540751d7b8574f44fdf74c6a80d74c30ad37480d24774730a657440dbf1743c0a8174391d8f742c820e7412504373e4978d73e0128273de7fd073d1733373c057fa73b7125c73b11193739d6ef27397502c736c3eab73637c167350c393734c9f76732cb951732864177321287b72f3819f72f25dc672dc2ace72d87a3472d4c4c272c7a5f272ba3b1172af2e7d72ab5f4f72a7aeda72a6417172a2f37b729b2e07728f2aeb727e079d7278be207239a4b0722f62307216aeb771ece1b871ebea7c71ebaa3c71d3a02871c71b6c71c5b78b71c2dcea71afb552
  | 7, 34 => 0x7960b2b57928d933791a8997790df74a790c63d47900f5167900b86378ec5c8c78ec302a78ebe05e78eb813578ea179278e4f5a278e3fc5478deba1678db4aa878d8d13c78d2b4a078c49a0a78b94480789e7b0c789de8b678968c467891b1e4787c124a7875cd7f7860e639785ddb1278511ff278435f8878405475781035cc7806e96477f91bf477e69a5177dcf0d577dbe41c77d2564377cbd18277c666a7779ec865779a8f9a7791cd22775c214177540ede77496a0977323623772d50a8772ab2d97724a428770282c076fe0e0e76e3013076d0c1e376b7deac76b692d376a6eed276883f0f76732db17669dadc76539f5e764ca3347635874676301e37
  | 7, 35 => 0x7c9f7e7c7c91203a7c85f1297c81ef7e7c7dc63b7c5945397c4b1d577c4a3e2d7c3f68397c3a52057c2e85b57c22c8557c1ebfe47bec30057bd8a2127bd589247bd2d9557bd2d6b27bbe961b7bb002c77baf134d7bac4d1a7b9edc3f7b8f7e127b84e36e7b77e79b7b6f6fc87b69d3657b619bb37b5f89e47b5dc4677b50240a7b28e4477aff326e7ad9eee97acca4a27ac3e1087aba2e2f7a9eb29b7a98c0657a8096417a5ac6337a5716df7a552bc07a50fe9c7a32e6c47a2269da7a12260f79ff8fe979fad49979ef6f1079e0c58079d5350479c81d3079c469a479aaa95a79a9a8c7799ec211799323b3798382f1797ccb74797b37ee7976ef16796641d9
  | 7, 36 => 0x803070bd802e8469802347c38019ed817fefa5537fda735e7fd996ed7fd150b07f9e142e7f9bd1557f8b37257f8349fe7f7cb5047f7316197f5b88137f5931ff7f4d2d677f4a638f7f3fea847f34c9357f348d087f328afa7f2d59fd7f2ae24b7f18940b7f0e00867f0cbaec7ef423fe7eeda02d7eed37017eed067d7ec9c7b37eb814087eb5102b7eb184a27eadfcaf7e9e811e7e82f9567e7085547e6b005c7e5eb0787e4c27237e3c85097e387f3f7e2fc5837e151cff7e0ce9f17df08dbb7de629e77dd7bdf57dcada5e7db284b47db0481d7daf3cfa7d87c3987d6d99267d6c63e77d3c27ba7d27c2387cf70da37ce0aeae7cc1c13f7cb55eb97ca027e2
  | 7, 37 => 0x8394a9d48369a809834c232483490ab0834619258341e6cc83359ba4832ab1238315c7328302b3d682f798d582f711c782ca2daa82b0af5c829fac3d829a5eec82999d8382983f5382880f3f82833fe78263a167826131b38252eaa1824f20f68236f38f821836788209a6128200dc4781eef3de81b03fda81aeace181a29664819b4b0881975c2381957b35818c116e8168cc8a8160df7c81573a698147aab081450cb2814109e781405750812cbdc38121403f8119fa0280fac72880f4855880e36afa80db4ead80c5100980b8c97c80add4b9807da9b38077f71980709cc7806fd193806943d18065b407805153838048f48380458e7c803d0acc8032d812
  | 7, 38 => 0x8751a0f6874a584a87436f18873c288b8738119c87276c6e872633628724adb58700b22f86cd349d86bb989c86ac5f4f86a0b5b986919b54867b473c865fd91e864345b386339b44862eae4f861a5c81861056fc860c2be685efc4a785db428985dae8ac85cf5b4385c3ded685b3ccb185b1d8b385aad43285a3bc0f85940efa858d43668587e50a8580b29a857f37778577d885856a8c2985646c2b85475d7585437c808521cc8f85203f788518f9538515b8cd850561f584fccbd184f3169584f21f1b84edaa7184cdc56e84c8f40284b1beab84ac2d0784a52c1984787428844bb4968444c2a6842aef14841cbaf9841371a884135e9583f73f8a839abc23
  | 7, 39 => 0x8acc513a8ac1d3288abc62618aa94f158aa2abe88a8d43198a8d37428a814ffc8a5d70af8a55b0c88a4f8b7f8a312c308a26d9968a1bbb0c8a0e5c0e8a0a542789fb74e689dea0d689dd480289dcda8889d2343189caee0c89bf680789b3c46e8998ffc98997a1e9898c341e8984b62e8973e6b4896dabdf895dd9a189469bc48944bb8889334b35891c294589148cd388f6710c88df1faa88d4431e88c8f86088c3bb4f88b6d63c88b334a088a1c5048898b6948869389b88650f36884364ea88408f6088358fe58833f5518820d241881af12787f329e787f2185f87eb04ca87db306f87d1339687b4a88f87928963879112a4876b4f4887693cd5875780d2
  | 7, 40 => 0x8ed8ce4f8ed6728c8ec451bd8eb1d1a68e9d72eb8e97211d8e902fad8e68f6f78e46ca478e3d634f8e37e49a8e348ce58e3270a98e2eee348e26e5f78e24afd38e14fd7a8e0d0afe8e0cd3698dd424298d8425078d7aed198d76345a8d3bd3218d3aedf48d13f2cc8ceba3478cd297818cc74a0e8cbb13f68cb5433f8c89107e8c839dfd8c66c4d18c5fd6378c179b898c13567c8c0b847c8bd8281b8bd6858c8bc7411e8bb2b8e58ba622f48b9e40b78b923c728b8bc8538b793b1c8b6d2c9d8b6acf598b6a2f168b6240f88b51c3df8b3cc4688b3b80918b34a47b8b2f2b7f8b2d69678b226ac38b1d15ca8b0551fa8b04dcb88af91e358af200c98ae2f138
  | 7, 41 => 0x92646ea39257d5b8923924e7923619c092352ad9922628d291f26bdb91ecb7d991d7069f91d39d7891d0781791c36b4c91b813ea91b41eab91b3641991afeed5919b267d917d6985917bea1c915e442a9148a6d39136cfc991325913912fa40491248d7d911fadd991004ca190dec3a290bce91b90ac72a090970273909436919093149b9087d0fd9061903f905c6e0d904c7145903dbd0c90211671900e35ef8ff6a4168ff3586c8fe81a918fe30f5b8fbfa2c28fa906988fa4fb548f8cf8c18f8b65ae8f73c7e18f6eb9328f6725d98f5ad1f18f583d648f533e868f4ddcde8f295bc48f215ec08f1d7bc08f1874868f0950aa8f088a868f04a80d8ef1cae2
  | 7, 42 => 0x95feb81b95dd264195d6492b95cdc01a95cc8b0495c7433b95c62ad995c2472a959764f295893457957a4427956af0e4954d6df6954c91e4954a07bc9525917395225003950b8ade95060211950529e794ef27db94ea215094c57a9694b3612b94ab5faf949a11839492ddb294872291947eb6bd947cc7b294726a869466b5f3943d5a679437159c9422348a93f4ccca93da0a2093d1e25693b95ce393a98caf938b73e29386a16f9384cef8937e46939353153f9350940a934ff48a934f2dc49340ec7093384e8a933339f8932e5d44931aebb09316e1b792fb6e8992f9ae4292d8f71192d2023692cbf65192acd3a992a48079929736e09276f99f9274a528
  | 7, 43 => 0x99b8363499b7a33f99b71ea099b655cd99b37ab199b2b20c99b1d5d899b078c299a8456a99a0f400999c1609998e521e998dc66d997f6eb09973b2d9995d02aa995421089944d26b993c623e992f3cde992bc8fb992a2509991a12f19911f7c798fd6fd798f5fe4c98e90a5598c6cc9598b7a538989a6e7d9897bb2598717b07986b519c984429e79833b569981495c89811ba8397fd6b5a97fc608297d1cea797bda31597aa230d97942172978f79579781008d9773f442972d529c9709d55197082ca196fce5c696f762a396f46af096f1393896b1d1c0969ddd749698ca8c967edfc8967c8c2e9677bd2a9667cfd8964c72dd96305e10962b5712961cab35
  | 7, 44 => 0x9cda7b1d9cd5fbe69caa8e909ca6bdbc9c9ac33a9c869c639c4bfecd9c44bee19c366c869c31e4e49c2bddc99c2971409c26fc249c26f80f9c14133a9c0945a09c0635639bddd8bd9bda45ea9bd4a9df9bca85189bc290909bb803d99ba8ca2e9ba70e929b9190b49b70401c9b65def89b5a16b29b53791e9b52b2589b5181319b4c7f429b345e369b2b4d009b205ca99b1d4b609b0132a19af3a5179ae2292a9adc7ba59abae1599ab8455a9aa9e49c9a997c5c9a8cdd559a8bf7aa9a7a7e339a67f3379a5e5fd59a56ee569a4959ab9a43ff869a399e549a31aaa69a1dcd2a9a1ce59d9a1c8ce89a06608999fc5eea99f1800599d4553f99d3fcab99bb987e
  | 7, 45 => 0x9ff09b9b9fea437f9fde78129fd634209fa3366c9f9e1ee29f9d87719f75ed569f6f4fdb9f67cab99f5d9ea49f5bd9559f56ae149f2debc79f2064d99f1dec7a9f0c24059ef32a5d9eb1c3c19ea374be9e8649f89e846bb59e7b41be9e702b1b9e68ddc59e5912e49e56811f9e4ff7719e4e53079e39f6b59e33d4ec9e2dbe589e11f3cf9e0665df9df4f9a79df38d819df165509dee56f79de491ff9ddc19c29dd3f92e9dcf7e389dccd3d09daf64909daa7bcd9da9a9399d8e14769d78660b9d6a685e9d6001c99d4e037f9d3e8f329d3df8079d26726b9d1ecbc39d19f3d79d185a189d14bd429d0c31949cf7f58a9cee05e09cebea369ce83a339ce503cd
  | 7, 46 => 0xa3b74bbea3a74f86a39c9fa5a375a935a361e8daa35de210a353c15da33ce8a0a333f748a32d150fa32c9765a320cff4a317fe4ba312e913a304b735a2f38e3ea2f0f10ca2d0bef4a29b1d33a29686b8a26fa34ca26b8c33a265dba9a241a4fda23d3a6aa23a90c6a22151bea21e3107a2171f1da21667e8a216184ca214873fa2066a62a1e53f60a1d18e73a1c22db6a1bcf586a1b636a0a1b60c82a18ed7a9a158b275a14b3eada1492d27a14856ffa13530fba11fe7aaa11d5534a101dc92a0f982e0a0e3d99da0de5c31a0ca5129a0c9df3ca0ba2447a09c7f18a0855b69a04acc1ea039bc45a0333a25a028cb9ca0279c93a0277048a01eb4169ffe73fb
  | 7, 47 => 0xa7153f15a715035ca6fce6a9a6f8f8b1a6ec857fa6e510fba6b3cf90a6b0199ca69f120fa699bdbfa697208ba67b0d35a672bf8ba6578d2aa64e8b36a640a41ca63eab4ba63d7b49a6375980a6365dcfa61eb8cca61e7dd3a5fc6fe3a5f87e3ba5f33676a5eabc38a5dd0329a5dc1862a5d302cca5cfa42ba5c97b4ea5ab549fa596fabaa593fad9a57dc04fa57a1af0a56864e6a54714f0a54674b0a54213c6a53f8738a51841d6a50dc0cca50155e6a4e92ca5a4e7f955a4d45cc5a4c99a55a4c7102da4b7b929a4a067c7a4835dc0a45de278a451de7ea4490adba4484375a43fb11da427599ba4234630a408a2cda3f6f2dea3f6d802a3ef72f7a3bd8ff3
  | 7, 48 => 0xaa828287aa7d1f2faa6baa8baa6a444daa6547cdaa530286aa4f8b80aa48ef73aa452991aa29db81aa095c33aa09001baa0163e3a9c34916a9b794eca999ee0ea9925c3da98ae791a98a32b7a987160ea9536d8da927f774a919699fa9191e7aa90b5a8fa8fc3611a8f1a5d6a8d53ae9a8cd2faea8ca0453a8c61426a8bd2881a8aceb64a888922ba870b2b1a862bd1da84a90f6a8442ce6a843d86da84315e6a836beb9a82101fba7db6d6fa7d1a58ea7c13258a7bcea0ea7ba6418a7b6abeea7b3f797a79c234da7752a14a76d4edaa76b4f4da765a7c2a76199bca7612338a75ec7e1a75d4f65a75d1072a75092eaa74ed718a73369e3a72b3a68a71f6b9c
  | 7, 49 => 0xae3841bcae27e6b4ae08364cae056246adf5efeaadf473f8adee40ccadec394faddc392fadd89541add2681badccffe2adb0dd5dadaa3296ada685f3ad818e10ad4fc582ad4c86a9ad400959ad2c6d01ad227b27ad21d1fcad1aed5fad09eef0acfef7e7acf5cd26acebc603acd6670daccfe86cacbb0078acb391a9acaac1f4aca5b365ac906d29ac8550d0ac7e3138ac7060cfac6630cbac584a90ac41adb0ac3db7aeac273d5aac203c81abfc1d0eabf9e0bdabea6f0aabea1c8aab9c9261ab8d8389ab81ec76ab49c28aab4606c5ab377bdcab10afb7aaf7e2b6aaf36980aae8eb60aae55a98aaca3430aac987b3aac2157daaaad6c8aaaaab15aa844201
  | 7, 50 => 0xb10ed706b10a5595b10a3f49b106867fb0efac67b0ec7e09b0e9a2f8b0c810ccb0c74a2eb0bd8805b0b06ff8b09f473ab09a7092b0968efab08c3973b088f6d4b086c2b3b0772feeb06180fcb05ce45cb05b9922b0598918b03b1c5fb0231d59b00c731faff5a17baff56afdafedb434afdef203afdb204dafd5efccafcbe12cafbbda67afb77c2bafb5dacfafa392a4af9efe90af957413af894757af7e5c2daf7b7c6caf78aea8af6cfa4baf6a54ceaf5aa227af572221af54177eaf2bc6ccaf1c0d65af0a244eaf0603d3aefd9f21aedf6575aedd696eaed3b685aeb8f7e5aeacd1bbae8c1e47ae4ef5bfae49084eae448bcfae44786dae43e66cae3d2a08
  | 7, 51 => 0xb47aa5bdb4603763b44ffd55b4265a72b41f3c63b410f5ecb40748eeb403b48eb3fa7eaeb3e784d1b3d5dde5b3c24a54b3c03e33b3bc1907b3aebd22b385ab3eb3842a74b36c0fb2b3686ebfb35f22cfb34d471eb34c3be7b345a3a5b32f5becb313de72b3129c5ab3063c7fb2e2d239b2cdb6f1b2ba2b05b2a68915b2a179deb29c8a16b299699db28f99edb28cc84eb28a89fab275c1e6b274a0a9b255aec6b23ccd8fb22e5d43b20248e0b1e54cafb1e34f28b1db2302b1d56b86b1b0eca0b1a60c98b1a2527ab193fd03b19370f7b18b2529b1838f47b158ad0fb157a81eb1514e89b14a7c74b1498684b146c193b13fcd78b125b2e2b1200722b11b3480
  | 7, 52 => 0xb7a8f6efb7a54ad1b79e0a6cb79ae05fb798439ab7978207b791368db7811d1cb7794bf6b76cb387b75e26bbb749d50ab73f38ddb737b8cab72f4b60b72bfc32b6f23285b6e2d1dcb6cf96beb6c4937ab6b24b4fb6b07254b6af85aab6974168b6837379b66db2f5b664c198b6501e65b6465e6ab63e8ff7b63d19e2b63bc650b6376ec3b6358400b62871f1b619a837b60aa1c8b5fc712db5df9bc7b5caca15b5c668b8b5bc4a4eb5b461f1b59b2efdb5902909b58b1f69b574c2ceb56f7cbeb5681dccb5574ab1b5500b3db54a1540b5454589b541d441b533f09fb52bb7ccb51da41cb50d9741b4f6aef2b4ed1118b4e35bdcb4d28f2cb4ae3bd5b484ec52
  | 7, 53 => 0xbbc01f92bb742655bb6bf353bb5f66ffbb35131dbb0732afbb067030bae435a9babaebcfbab4727aba9c640eba92f12fba5b097fba53b43bba506113ba47a138ba3a7919ba39020eba35e6a9ba2fc850ba1aaad3ba11faf3ba0bd188b9fb3ed2b9f8020cb9f78960b9f6f76eb9f1aaf3b9cf98d5b9cec865b9ca7d3ab9b21282b9a82248b9947db6b96455b7b95bf854b95247afb94d0b18b93a9098b9238bb6b91f90c3b9125b9ab911a0c1b8fa157bb8e8478ab8e6b653b8d0f88bb8b97ddfb8a2345fb8997bc3b88ec8b7b883c42fb87a7005b86dbf0ab86683b3b85e0dceb853ae0cb825d52cb80431b8b7fafb32b7eab95db7d97460b7d57de9b7bc432a
  | 7, 54 => 0xbefb649ebef99761bef995f1bef5b719bef473febee9f73abee0d00dbedd76e6becb0aa5bebd2cbbbea58f36be9f0fa5be695d85be68462cbe54e56bbe390894be159bfbbe14a030be0542c1bdfeffd1bdfd3d9fbdfad6fbbde6e750bdcd5b11bdc180debdb59ca2bda123c0bd9624e0bd8f3857bd8d30adbd8cffe8bd5c6ceabd569d44bd559db2bd542918bd517ba9bd388120bd341396bd3004cebd2b333bbd197d31bd16353ebd012136bcf03cf9bcd7568bbccbccecbcc92f26bcc7e982bcab593dbca4c4f0bc9e9b85bc9980eebc885194bc73c475bc4e049dbc4cf0ddbc1ea840bc1d1430bbfbc9c3bbecc5edbbe6e79bbbdea910bbda10b4bbc7133a
  | 7, 55 => 0xc2157f87c20f561cc207926bc2023a04c1fec366c1fd94bec1fcd675c1e7bfecc1ce23bcc1c74be6c1b1df49c19ef80fc18ac36bc16eae9ec169a7a0c1637e35c14d8895c13b630dc127e76fc124aa0ac11499b9c10adb92c10593c9c0e7a473c0e46e0dc0c437dac0c3ca04c0c3705dc0b58cbbc0ad9bb0c0aa5d7fc08bbe84c088584ac0845665c0781644c062bd7dc054c496c045193dc028d712c026c9e4c019e591c005c2cec0033078bffd43a3bff9e191bfe96698bfe375e9bfb26798bfb0bb14bf8fc338bf897b90bf8928b0bf851e63bf75efa6bf6dea7dbf67bd83bf2fb475bf253beebf1f9e0abf1f539ebf174ebcbf1361a9bf12365abefb92b4
  | 7, 56 => 0xc5898106c55b362bc53eb494c53b428bc532c1fdc52d6e65c52c1dadc524134fc51c6308c5182a83c5164066c512954ac4fd7d28c4f45183c4f3c18dc4f17c22c4eec950c4e571b1c4da6697c4cf5180c4cca2acc4bf2f30c4b98e87c4b7b787c4b2f914c48f4f70c484c5f5c4775350c4774909c46ba281c45b31e5c45b15b3c44f979dc44c184fc44213a5c43bc065c42f0338c4107e2bc406c3f6c3f04a81c3e22da4c3d59e60c3c143e6c37b4137c3753fb4c36f2174c36e8bdac36c435bc35a0575c3583e79c33155b1c32c7a18c32893d1c31b7a4ac3101f35c2e7ba3dc2d1607ec2cd95ebc2c7b85cc29fa425c2582b12c23b429cc23ae845c22b236a
  | 7, 57 => 0xc98e47ffc9791836c972257ac96fe6b4c966dd57c94bd0d6c93615f1c928a34fc90dcec6c8f8b2c0c8edb51ec8c9026fc8bb0645c8bad4eec8a0afe7c89d9f7bc89d7b8fc89c9934c87c4895c8766482c86aea85c8346f2ec82a4e78c826a3e8c81e3814c8144c74c8122111c8084020c802f5cdc7e4a5b2c7db80e1c7d9c888c7b9162ac7b58e37c7aaa6c9c78dca68c7804efec77de6b2c77496fac76e594cc76c6475c73cb660c72a8082c722d832c722c4afc71fc81ac708d5a6c7049024c6c77440c6c14ad5c673f56fc66c1ee5c658a012c62abf24c5dbc5b7c5cd6b88c5ca4838c5c629a6c5c197f6c5a94d80c5a7e8ddc5a1bf72c599a974c58a968f
  | 7, 58 => 0xcdb26b80cd899cf7cd813366cd679aa3cd52d7cdcd4f9434cd43454dcd3787ddcd359d45cd2585cccd20b155cd0101bcccffafb3ccf8af74cce6e03ecce64580ccdc4331ccbc92c1ccaf2f41cc724561cc67d89bcc5e9a47cc42fc48cc32a41fcc1d501fcbfdef38cbde152dcbbcb7cecbaa415bcb9f0c58cb94d994cb7a0fdfcb78c448cb78ada8cb69ce5ecb4f5e73cb42188ecb3cc489caf82cfdcadcbb49cac05273cabe2c2bcaa044d6ca7c3cf1ca73d278ca6f9478ca546425ca537f57ca4db1a5ca3e4f6cca37f440ca3444cdca2828fbca1ff028ca17292dca011952c9fc16e0c9fba24bc9fb379ac9f8ee7ac9ee4efec9e8e892c9d34933c9c45ecc
  | 7, 59 => 0xd1d4b423d1c7e360d1bac628d1b1315ad1967357d17fd6a4d1793065d175aa0ed16ca0bed130e37ad11892ced111535ad10d190dd106097cd0eed897d0d31777d0b92cb0d0b2fbe9d0a4ecf5d08ab774d0899c43d08811f6d07fa50ed07c43bad06fa9abd05f4c48d04078ced03a22d3d02ede41d02c02fdd023bb42d00843b7d000bef7cff42cabcfed907acfae2b5dcf9e09dacf7f2372cf46f35bcf2e0516cf06334fcf047b41cf0226d4cef74cf6cef233afceeaf2eecee36fa4cee27a34ceaabe3fce9bbdfbce965aa3ce924676ce8368cace6b659dce5f7625ce43ae61ce403cb8ce317d5ace16f6e3cdef810bcddc2ad2cdd8b542cdd100f8cdc8ba32
  | 7, 60 => 0xd4f0f799d4eb7512d4e65e8fd4dfb9a3d4b5a9d7d4afca6ed4aee5e5d4ada4aed4a7fe70d4a3bcb0d469d280d466f399d4450c4cd43a869fd43358a1d4283aa2d425abe6d41e742ed41890d1d4138bfad3ff0dd7d3fcff7dd3f45bc1d3ebc9edd3eac63ed3e71d49d3d9f511d3cbe778d3c5c492d3c51035d3bd1c70d39eec29d38ce4ecd388e184d37d0310d37217a4d36d52f2d35f5289d35d4250d358ca24d30c0f25d2ff7e6bd2f50777d2e4209ed2e347b4d2d82b2fd2d200f6d2c8eb9cd2a899a4d2a6e32cd28c47b6d28ad003d2824f4dd271ba71d257e8b9d2576f66d2517d30d22718d9d2098388d207a687d204cc86d1ef78c8d1eba38fd1e84d7a
  | 7, 61 => 0xd8d63aa6d8c624d8d8bf10e2d8b7b395d8b63777d897e2d4d88137bcd873d567d871e3f2d8697810d8316a54d825c4b2d80abeddd80abb2ad809fbf4d808765ed7e7c4ccd7e5e446d7d7b214d7d25a00d7bad58ed7b7ad4dd7ad4458d7899138d78489b0d779ba3cd75e8d0fd74112a8d71e836ad719f753d71460e3d712a0bcd6f41fb4d6e7a459d6e2b88bd6d828a2d6d4a6bfd6c0514bd687bc3ad681672fd67efbc7d64732f5d631ba0ed6279ec7d61808a3d616616dd611df38d5fe0fffd5e9551cd5e6dcbdd5d51448d5d07364d5c34813d5c0d315d5a576d8d571cd3ad56e2ed0d555b7f7d54ed31ed5484081d5443201d51f7162d51b0240d5081364
  | 7, 62 => 0xdc054a56dbff3966dbebff0fdbea5838dba270bddb9e4415db9a5890db9623ebdb869b78db7c6105db73afb5db6fd9b3db4ac3addb49d20bdb49438adae88803dae88338dae827fddae3d806dad3c4a1dacbece6dac2d36cdabcacbbdab6ff36dab10399daadc81adaa4db9ada868036da803c01da6a175ada61dd2cda5501c4da4f6143da3971f1da2771a0da14db38da067d68d9fa4268d9f3b8c1d9d6dad7d9d3059ed9c3afa4d9b59298d9a7dbbbd997ff92d98f9349d98eb641d98ea32ed984ba31d982c8fbd9728423d96a2915d95feaead95ef62fd95b6233d93d87e6d933afb6d8f7b9cdd8f29331d8ed43cdd8ec7b58d8df48fdd8df088fd8d69c0b
  | 7, 63 => 0xdf6ad04adf5c7fb8df541587df43e0fbdf273f89df138139def54073def4a904def0ce67deeb28eddee372c9deda826fded6fd33ded551a2deb9fbbcde8ede08de8a8201de83f433de7de989de665dd6de49688cde41b497de3eef08de3eec65de165839de020722ddecd9b0ddebd2b7ddea6151dde9b88cddde2f58ddc8da88ddbde223ddadcb11dd82a33bdd580b4fdd332c75dd2adc35dd22f5f6dd193586dd1246badd06e3d7dced4dafdce3a4a2dccf3521dcc9e4eedcc2d6ebdcba6b17dcb82236dcb76d24dc963620dc8e32f7dc8da6cedc7a461adc79da45dc759617dc46d9ccdc423288dc3cebd0dc36dd35dc2cd794dc286154dc15be7adc06615a
  | 7, 64 => 0xe2dcb27ae2d5d295e2d32023e2d0f16ee2ba2073e2b6328de2b50a36e2b330d7e2a3a791e298060fe28a04cae283c095e27b5cc0e278fb6ee2785dd5e26d9beee264e5f0e262d16fe25821fce245f40de221226ae219894fe20fb105e1f74cd8e1f35799e1e4d452e1c7a21ce1bb230ae1b9431ae195995be19251dee187d3eee1560784e151bc94e150e5e9e14d27b3e1469ddee1410c7ae13f9b87e0f2834fe0e28d23e0e0bbd7e0d36f7fe0b85613e0addcd6e08cffe9e08a5211e0861705e04d6edde04818a4e03bd2b0e02e55bee017b384e010dfbae00de424e00887b2dffb16f0dfec8c63dfe96a30dfddf97bdfd4f29fdfb96348df93d7ebdf7b4d64
  | 7, 65 => 0xe69551c9e689499ee67c845ee671ad2ae6527f1ce64c55b1e645392be6343ff9e6341ff9e6334511e6318b73e620d90fe604fcffe5fd372de5f2c308e5e1b3ece5da922be5b41e25e59d96b3e5897a88e5752c6ce5728106e5705445e56e18dee55e53f4e55176fce54da510e53126b1e529538ce52648e8e517557de50d18f3e50bc1f0e4f0d6f7e4e9fdcbe4de2dade4aea01ae4a9c7bfe47e070fe46f7636e46a920ae44a5e60e440429ce43f9656e4052d0ee3fabf63e3e8d0d8e3e43b90e3ccf8b6e3af3956e3a11f2ee38f2d78e38d9811e3764d97e356b114e35521e4e34c9d2fe348efe9e3412cc1e32f3b3ce3132811e2fe9cfee2fa0b81e2f6cea5
  | 7, 66 => 0xe95e0499e94bd022e9430aa7e93d90ece93b0ce9e935373ae928e2c0e922a171e90fd60ae9060583e901e608e8ea5ac2e8d85e59e8cb3923e8c7fbc5e8c6dfa5e8bab8e2e8b721c7e8adb9a5e8acb41ce8a78d9de8a202a5e89fb0f7e899e251e8963049e890847de887fcf0e881f5cbe8764198e85a7ff3e8538ae5e848e2f8e8336057e7f44a52e7f3217ae7e40de4e7deeac6e7db55e2e7cb3a31e7baf5ffe7a47f3ae787c74ee7857ecfe77177a8e75621b1e74840b9e745b58ce73679f2e734b5bee7311744e72b167be727fe11e7253829e71705cde7079fc2e6f82d98e6ed781be6e489dbe6cd002be6c14971e6b6f618e6a29096e69fcaf1e69dcc7f
  | 7, 67 => 0xec7a71c1ec72facaec6e369fec663512ec65e546ec5ed828ec5b52e5ec4ae460ec489e51ec3e9ef2ec3e49e4ec377388ec20b13cec182ab0ec15bfe8ec0e5227ec01c0ebec01a134ebe30bfdebe229e0ebdaeb21ebd032e7ebc3e23debb6ea70ebaed3bfebaa2251eb9e1ad9eb9e1840eb9304d6eb676dd0eb5f51f7eb58a678eb4f957ceb406b8feb3d8bc3eb2e7917eb222eefeae3802ceadc87a5ead47602eac36ef1eab44034eaa78c21ea90c059ea8d3e5aea8b3a97ea8a96eeea6043fdea5d0618ea57a2c0ea51b237ea50b532ea372b28e9e08265e9c3c2e1e9bf0dace9bdb6a9e991f997e9877a69e985868ae967877be964c3aee963f38ee95e1494
  | 7, 68 => 0xef80087fef7ab892ef78fe69ef6b2279ef6847e7ef6634edef5e2fc4ef57b8faef4b19afef3e65bdef37a9a1ef3602f6ef335fc1ef2e9b0fef2c4c96ef22e6deef0efad1ef02a9ebeee91fe1eede5f57eeb4623aeead141beea09446ee985603ee95d47dee91d2c2ee88cfecee792fa3ee7531beee58be30ee578ae0ee4da33aee459ecdee4102f7ee396f22ee36c9a5ee343295ee2c4487ee2ae944ee18b783ee12c54dee078a72ee04b134edfada7dedf00c4cedecc577eda0771aed8d83bded8cff1ced89498ded7dc820ed7b3b92ed53f630ed2d3eceed19e3bfed089775ecf958ccecf6989eecf44026ece2987aecc333d2ecc1bc3fec9a04c0ec83f7cf
  | 7, 69 => 0xf2a008caf2953870f280ddebf26c23d5f2670b65f25ee065f24e026ef23f930ef23c9c2cf21bf636f21b68b1f1f56646f1f25b1ff1e406f9f1d889ebf1cfaefdf1ce1097f195bf85f183bd6ff1784439f17526c4f165d328f161492af15a13e5f153a027f1411580f1350785f127d176f11de759f1195156f11829cbf1153c05f0e4d49bf0d81ed1f0cebdb7f0c046e0f0be3d76f0ba83bff0b3b5a4f0a5d202f0a4ef4bf09b91cef0923f3af0857a5ff07b02c5f0799319f07522b8f0727313f071128bf06a7954f05e0487f05ab396f053de9af04f03a7f04df3e5f04a9946f041e202f03defeff0241cf5eff26048efae6c75efae69a2efa703a7ef9cd792
  | 7, 70 => 0xf635a2a4f629f526f6267893f625b6f0f61649e1f60e6587f60c089ef608b43cf600a002f5ece40cf5dbf51af5ccef89f5b500def59ef3d0f59992c7f57ec026f5611b7ef542c7dcf5373f08f528b1c9f51c6e0df517e2e5f50ca84ff4fa1d32f4e8dec8f4e61d0ef4e0ba2bf4cb7685f4c296b8f4b2c32cf4a423e9f48ea279f48e01d5f488d54ef46969daf4528fd5f43bfc4af42435d0f41c0488f414bef3f3fd03d9f3ee0630f3e12f91f3e08fc8f3d1c5b8f3c766d1f3bb6f76f3bae781f3a1f4fef396896af390d9c5f37c1dabf37209e4f36d6c95f367d1f7f3031826f2e80e5df2db618ef2d802c3f2d2b8d4f2caac3cf2c10465f2bfd55cf2abe031
  | 7, 71 => 0xf98630cef96ef36bf964d1c6f9611aa0f9552142f9502422f947aac1f92dd199f91b5e93f9091736f900b2f0f8ffd0fff8ec2452f8dbc959f8da9f5cf8ba995df8af3be1f89342e4f88c9bd9f8806e93f87cc516f879b5d9f86ed2d7f85e47c0f85b0967f84c9415f8456696f82e5cddf82ca004f82530ccf821a1bdf81aa65df8050561f8037aa5f7f54a0af7f33085f7f28f48f7ca0dcff78fcbd8f782419cf77c0b91f77181e4f7717167f7712f20f75ba0adf75b3d8ef7239106f721c153f7190c34f713a9b3f6fb34a4f6f4ac3ff6f4507cf6d76149f6c05a35f6a9cb55f6a4b60bf6a2abe6f68f2ba7f68e4a3df6782e31f67021e0f65791b6f642186c
  | 7, 72 => 0xfdaefc54fda7f1b5fda7dea2fda6a532fd9d02e8fd90ee05fd8bbf97fd8a0385fd88ea39fd5f990ffd3ce5b2fd32634cfd1304b1fd03f230fcf84403fcec303afcd4c3e5fcbe9363fcbd4b15fcb869f8fcb56f5efcb0afc1fcaa473ffc527149fc4e4806fc2b5e35fc235e59fc1f4ed7fc02cecffc010040fc00886dfbddfcdcfbce5a74fbc9cfcffbc7748afbbf07a5fbbcb1d0fbb1a268fba57992fb945e59fb88fb78fb6b568bfb3c3eb9fb2e4632fb2be108fb2bdc30fafab6b4fad98cbffad792e2facfb439fac83e9afac25989fac0c83efaa4bae6fa9321d7fa599016fa554296fa2aaaddfa25ad8bf9fa86f7f9da0e89f9c5922bf9a8b337f9963cc4
  | 7, 73 => 0xffff0634fffea3a6fff71a6fffc8d28effc4e429ffa45b0bff9ff7b5ff99db15ff86098aff6f68b9ff640b3dff58e3f3ff4ea4d4ff4da10aff4a5af6ff3e8dafff123350ff0402b5feff5658fee7923dfee73185fedd3cb7febb539efea6267efe9586f3fe8d3777fe82066dfe7e7e7afe777aaafe6faf54fe487447fe40ad14fe24198cfe0d06d4fe073c2afdf36211fdf0164bfdeaed64fdeada98fde180bafddfc652fddd6bbcfdc10f86fdbf717ffdb3f8dffdb13b06
  | 8, 0 => 0x11c9fc59117fcfcb116093e1111d5c611101c9f510eee49c10dfc44d109989db108a8de80f88aeee0f1c517e0ed133ec0ecd7e060eccb7400eb2ba8a0e532e160df4831b0de1f81f0db6ae630d4e01930d359d660d31a8270cf973980cd29d6b0cc838990c9500f20c5bdf350c041eab0bedd9ed0b8bbf6b0b203b970b15b6280a9f6c030a8231890a18d2fd09efeca509703723092808eb0907828d08719fb808692cc30801277907f8bba507f0d0240790ca2a07852a5a0769545207540f0806940e550626d89105a02dba05152b6504b0d4b10499b2c10426a54103e5727603490f6b0346c6ec0327c54502c7e1c6019bcd0d0132a60a011dc737002f4827
  | 8, 1 => 0x1e586d1a1e21c84f1e08fcca1dbf2e791da0f8bb1d43fbd41d42c60e1d3ebfa81d0c61251c91f0b51c8d2d2f1c7f660e1c567a591bb0c3a11b30b0d61ae554351adb28201a52295d1a51558f1a3039c419edd2a919b7803119b15e6819959b0d1983ef5b19728323196939d219570811194eea6e194d07b41917953718ed5c0818bc18ae18b98c20189246be186b8f5c180f157b18097fbf17c2485d17a485a01773f9151742223f1703b38d16c885cc169f5cd9167ebc1d161ad833159b56a6155b070714f312d4147be17a147387c8144456111439cce413c64d7e133606d9131d3b5412d88d1712c7ac7e12b53745128177ed126ac74e122bc8a911f546a6
  | 8, 2 => 0x31e24b143116eaad30b17a1b307f0a6530797d6f3069bd2d300d39e92ff1212a2f21b87a2ee5f83b2ea7d59d2dbb214e2d7c3bfb2d6782ad2c9d909e2b7a0cc62b5379482b384c952ad82ba32a9cb8fe2a5066c52a339e2929b5cb382990644b292e66d9292c0d9728ca10252870b3da280d857f27d93e0027928aca26c74c0625e008592563fe192538d78524c4815c24ba3ed624923197248349f2244d7067242a74e0241a19e7240356ad23d4986c23bebf212358f6eb2331811322ce1c662238b79e2232fccd2205790021d460ea21b4474221a9023c216845b4214b2741214704ca20bd10b42085ba6f204508b51f96edc61f601c511f505e561f28e87e
  | 8, 3 => 0x44333198440fed9243cc4196438a0115436b49e54307780a42ed440f42de074342a809fe41e4c45341cd32dd41ba41a041a234a6414c6349411da5b740b9cff8409e34a4408d4406407b06a43ff1a89f3fd89f2f3fd242ec3f521ef63f1911403ef2c9303eb72f933e22f7d83d9f9c853d7b1e3a3d0bb5b13d084ce73c8ae61d3c79d3023c05e1c63b8c25f93b6b92a33a4a87f9392a12193913ae5c3889bf72387f886f386dc6753860df7e380b1a5e37fc88ca37f14df1376a4f69375c328c368f6cac3661bf2535db239335a833393578c84e352b3a5934bca48e33e83ed833c0c90033833edf3354954532db8bcc32c96d1e327c9e7a3265f7993263f9b8
  | 8, 4 => 0x52e2f8d752d41b9452c6dafb526f455b52652dd552377d0751bfab7251bbbb7551b439c451a2f1b55166de985164663951529dc45123e0195111b38450c1bb7d50ba5f8b509cfade5046c4424fc5f4ae4fb0e21d4f4e6d214f1c75a54f01e97c4ed13bb34e31041e4def43ed4dcf06ac4d2f3c8a4d2e4be94cfebf194cae6cf64c50a0f34be20cd84bba97004b8b4c2a4b43cfa04b0d46544a93910d4a258bc54a0c99e049e5240849c137dd49a1a3af493d4cfb4937a4af490e14d748be36e9482cc71147e5621747aec13b479295b94749554c46e757da46d95771465f78f845d1eda1455fb1d04541e848452bb7f644efaef644aae862449d41de448b5842
  | 8, 5 => 0x63ff7f4763e033f763d8096f63ce0236639e21dd630363cc62df652162a89ff7621b7fc562125aeb620d6f8d61ef36a661b0ce8d611f66576107040460f5b64260bf4dc96091d258606e6073604bbc7e60364b425fecffb25f938c875f6ce3e65eec2d245ed2ab605ebd6c475e6214035e4e7aea5e471a635dfdbd4f5d017f515cfc81f05c6c86d75c0fa18f5c0a89655bf8a09c5bcd8fcd5b7badac5a910ab55a44828159bf3e13595bb8d458871ddb56cdce4e567ab1f4567057c4563d6c9d563a3637562852a05619d07f560409b255fdc57d55e7a0d65516b86d5514da2a54bb1162545c920b53e9ff7853d94335538ed0be532b31af532569085310cae8
  | 8, 6 => 0x76b73a4776abcfae76a6ae137673e45e7663a7c6764d3db5764401fc75b7bbb075a33707759045d87584e273751d0c7d749a204b743822d97414985b73f742fa73ca1d91739f2b3972f58c2c71cfa26f71801e4470e422b070821968700149d46f7a8d556f1f7e7a6f0e63416ee55b736e13b8366d42739e6ce0bd3b6c96dad26c8cdfa26bf88c416bee9c076be3cd786bd02c766bbf6b7e6aeac5db6ad542766a866f276a314b076a0e5a806999900369904ec9690b8184690b0d3968f8c50e6874221a685bd80f67a3692b679e3ab8675a94b067360e8c67108e52664b1a336640f86d6608c413655e0be1655be55d64ede01564bb1a686448c29f6438425e
  | 8, 7 => 0x8899f1fd8861fe1387b4a88f87abe57287a84624877f470c8726336286b04c3f868acfaf861b4d8585db428985cf5b4385a3bc0f859d96c685823cea85203f788513d73f84d2c17584d0ab2d84013fe783b31a7d836cb1a6836a9b7e831991368302b3d6824ebd7681d28703816c4ed881477311813745fe8130b34b8128f3f38124f5e780d29a3980cebde180067e947fbb0c1d7f82a65d7f1e4fa97ed5e67c7e2a903d7dd7bdf57d57e2b57c42909f7c1b05047b84bff87b7c8fb07b4367897af98ef17ac297f57a7938dc7a5ac6337a51c30479ff8fe979fc07f67985c0977937382478d7caf178ba6f2e7875cd7f77cffac577cbd182779b444e76cf8eee
  | 8, 8 => 0x97de4ccf97a2ad8897941ecf977c745d97181da996f519d9966e67f096608734964fc4fc960bbbd995f9626495b97c5095a70165958aec45956af0e49542aab194ffe11f94ea215094ab5faf948431fc9479d4429460030e9452b81d9437159c9406f9df93080b4c9301e1e192e1305c92bd4609928a057692427637923c767591ffdd07917f8e9791505196913e368f911bcb6190970119903af60b902d5b0c8ff96af68faa1b9f8f95124e8f8b65ae8f66a91b8f0252678ed4acb68ea1b5b78e349d828dbf9f568cb80d3c8cac4f718ca877188c53b6888c27a7848b9a7c8c8b3625d88b1d15ca8ac1d3288a3f96dd89941c6688f2ca4188c3fb8588a3b6dc
  | 8, 9 => 0xa61c3eeda6183f77a5dd0329a5c5513da5937c4ea57263d1a558841ea549f6c7a52b97c7a4e7f955a4c9dd97a4c92733a46729c1a451de4ea42a80b8a4234630a3dc3944a3d3d878a3bebdf8a304b735a2729855a26835d3a203df1fa1f4e361a184c90da0e18795a0bdc985a08ce91fa05bcc13a05927dda04f7c21a022680c9f574e1a9ea1cca49e34edaf9df24a1a9de491ff9dd97e959dc6e8679d717a869d3b975e9cf9c3bc9cee05e09c4dfd449c26fc249c0a3ca09bed4a379b4c7f429b0e75849b0132a19a80d3c49a7af97c999e3acc99661cd8992a2509991cda3d98fd6fd798e90a5598e639c898c8770b98a7fe43989ed4679839f57d98210bea
  | 8, 10 => 0xb96ac126b9653685b9534e08b93140c9b8b93da7b8793e82b800f691b7f96484b7eab95db7acf0edb750509fb749d50ab60aa1c8b5f481dbb5e0fc76b535655eb51da5ecb434c19ab41a71fab40748eeb3ef6d88b3c7f7b0b399a266b373e073b35ff266b25ec8e9b19e29acb158ad0fb14a7c74b0bd8805b0b62913b03b1c5fb0316723afe37ca7afabcd08af359018af1d0a4eaf0a244eae6ff2a8adb8d1c0ada97aa9ad70b361ad1f9a1cacd99b96ac584a90aba98afbaba7945fab7128a0ab2b8525aac987b3aabb0592aa7319c3aa70fe3da99d0106a96bd003a9536d8da92e1f67a8f48ae1a8dc75baa87a7848a7de7870a7787976a7420870a6ea9da8
  | 8, 11 => 0xc98e47ffc972257ac92fe007c9123a57c90dcec6c8f91191c8edb51ec87c4895c7fd48dcc77d5d96c708d5a6c6dc9e7ac68acfd0c6579413c634e73dc613a061c5ca4838c5af49adc5825014c5742e9cc55b362bc5547d17c5164b1ec4da6697c4cca2acc43bc065c3e57ed0c3827a75c33bcbb0c3101f35c242cba7c18ac36bc1522335c11b76cfc0edcc81c0a94172c08ae272c088584ac060a091c02871dec02126d4c016ba9bbfeb7902bfb0bb14bf942fc8bebc9721be769f18be2c3e52bdb79b24bd95ab3dbd4e9e51bd15572dbc64b401bc1d1430bbc6218bbb67486ebb5f66ffbb553d6fba7a062eba53eca2ba47a138ba322c81ba2b822db9fc0058
  | 8, 12 => 0xdb7c6105db747efcdb4ac3addb2c04c2dae1e332dabcacbbdab6ff36da70651bda1ba67fd99ad6ebd982c8fbd916e5cfd7cf11d9d7c3a15ed7c1c93cd7a6873cd6d37c15d69e5019d6363344d5be2d13d58f793dd544585fd4c65289d48d31c6d43a869fd428db12d3f99519d3f12e28d35f5289d358ca24d2b37aa2d277431ed271ba71d23eabb7d175aa0ed118e234d11892ced111535ad0ab1f49cff609b7cf7791e2cf54f589cf46f35bcf352890cee4c42bcedaf033ceca0d03ceb7c1d8ce904c00ce63f497ce16f6e3cd79adfbcd52d7cdcca5cfb7cb694c08cb3cc489cacb121cca965058ca94fea2ca93785dca8c625dca5896e9ca317aebca1e5d15
  | 8, 13 => 0xebe13684eb8687baeb6b0ca8eb5881baeb406b8feace13c6eac36ef1eab44034eaac3b0bea5d0618ea36d74ae9e3dfc4e9b88a37e95ac8b5e8f3ed30e8a9e5dbe892c0b4e78c552be7311744e72b167be6c3db03e6a45857e68136c5e62388c3e5f2c308e5856fa9e5563db7e50d18f3e4ee680be45de151e44ff14fe4386609e3cc9162e3a3bb46e3412cc1e337d007e2d5d295e286305de27df1c3e2760958e2182b15e1f09bdde1edd638e0b0bd65e07b3ab3e010dfbadffd34dddfcb65f5dfb8f64bdf8e4de3df5c7d15df1b03fddf0b1436deae0fc1de2570bcddf5fcc6ddc8da88ddb2f137ddae2572dd93ff54dc851221dc06615adbff73e2dbe0235a
  | 8, 14 => 0xfe5a0e72fe09dc14fe073c2afdf7bd66fd95bff4fd2dc956fd1304b1fcd4c3e5fc453af5fbe33d83fbd97b37fbcfa734fbba9448fbadfa39fb6d2ecffb3c38d9fb1f7172fabd7400fabb6945fa359d84f9d0f0ddf98cef47f9554771f92dd199f87f3071f7a272fef71c65bbf6b00b97f6a010b9f5b49804f4ed8e48f4c886ecf4643038f42e45c1f3c7c4c5f36e4cfcf3181916f28c5bebf2894adcf24622c7f2084b3af1af9c79f198da04f0e79e0ef0715766f071128bf05ab396efb5a3deef2e9b0feeca28f2eeb98278ee9a4055ee18b783ed71f1d3ed6973f8ed070007ece124ddecc677f9ec9f0221ec85e6b5ec663512ec01c0ebebf3dd49ebeba476
  | 8, 15 => 0xff89d50dff652815ff257e59ff18459ffee73185feceb7ccfe971ab2fe96364f
  | 9, 0 => 0xfe971ab2f9554771c68acfd0c43bc065c0a94172c02871dea0e187959437159c8ff96af662a89ff744efaef6448b58423d084ce71957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80a100718006941420c032a84080600000000e102a0a80841800000000001000a0a104014151508300caa108018040508008c02820b2106011850508300c0a10621800000002840a02841886000000004102c422a2018063101420c00000010a2050851101300c22828418000000320409b0a0a10600000000c1020000004081520d1100c068242a106000000002102c0a100318040508018c0000000000040000000003
  | 1 => 0x840800000202880400a620240a00420c12010020840900800d021480400a220240a0043002205001900310080114324800000100c40a00000061020000c091028000004840c00a210240000048c8201000040310080115028800004801c40200410c1201001a04090080000000004006888040200204022000022a071028000a0388040084004400003508120000190011008000021440c0080990403814200e300
  | 2 => 0x2100310000000000014000702440a00324c8201000822010080081008804000101c402003440a201000000308180002048814004000c402000590c2050000004081801080388000040900402005310520500228051000000000840c0060a1840a00510c1205001a020900800c10288040084188400003200a2010018264100800c1300804004299040200420c52010000c05100000003004080064100402000180a201
  | 3 => 0x6088080085038804000101c400000000610100202801000000004040c008080c40a00204c82010010a8410000000204404000301c40200000000000010240100000810188040060804403080280e30000218031028010804880000010244000031402201002284290000010028804000001c20200000c91030010284100000c1038804000101c40a000588520584100011800008521080400a0a1840a000180e205
  | 4 => 0x508180041028806100101c60000314c4201001880110000094048800000501c4000000108104002988090000051008804008a88040000000000060001409100000c40488000080a1840a002140a201001820310080016420800002081c40200018122008402c429800010820080000a22024000040500205002180610280114314814000100c400000010810300228209000014840480000010144000000002105
  | 5 => 0x182601028000e048800040b210600000008d1030020a64100800c40088040042908400003140a2010012002900800410188040000004203080180a30000000050808010103880000a021040000214062010012a09100000c50388040040814402002504120000202031000010c038814008098840000425082004aa10011800008101880000840144000045081200002186010280081038804006000c402c405908300
  | 6 => 0x19042100800d4048816128400460000405082000018805100000d501880c006a80c4000032402201842804298000090104804004000440285420023000020207102801010488000082a084000030406205000000108000100038800008a01a40a00018022010018a0310080101048816100100c60109420c43000001a061028000040040c004280440200404022000000002081800c5320804004001c4020052105200
  | 7 => 0x841000318000105420802100101460108310023000019020900e2505420c00000481440200404022050020005100000c1038814008410840000254402008418805180000c1048814006001440200000c81068410007180000500288040020880401080500a30000202051000010d4308140020014402002040e2006c1028418000100018800006800a4020010402201caa100118000114304814002001c4020001802205
  | 8 => 0x9205100c20c4200c0000a2a10400000400e20184a10031800008131080000640804020034002201000a007100801440348150a0b21060000420402000019060900800c10088140c0b210600003240620184a10071800014843480000641024020024002201001888010000084008804aa841006018440508300002108010000081028800004082440000300022010d210071800010032080400280044020003802205
  | 9 => 0x192841000008500881400000242000000100105000008088280000200404000021220000000c510500000600808000003040c00002022000002812205000002608180000414400000001c20a000080a205000000508000000300414000019220200000c1105000008688280000104404000018a2020000041100000000308000000038400000002420a002140e2050010a861028000043041400001902038420508300
  | 10 => 0x182051000000003840c000018820000450022000000002880800001004140086804400003240e20500210209000000031440c0060824400000180a205001928610280085304814000010820200000c910000192091028000021440000001822000000100100002120110000115214814000010020000000401010000082882800c0028814008000c40a0000085101000140710280000104414000021a2000021402200
  | 11 => 0x1a842902800d5214814006281440a001040e2050021a8410000041048814000010820000450c92050020a4290280000204400006aa1040000000c010300290809028010c21481400001882020020402205001000710000000100400008601440a0041402205000aa0110000041028814008480440a00000061050010a0910280114214814008001440a00520c12050022a0110280000034414004a00440000000c0100
  | 12 => 0x21203102800410288000042a0040a003040a2050008209100000c1420800000000a20a004140a2000008201102800d5008800008000440a003240a2000020a09100000c9048800004298040a004240e2000021a0510280114008814006000440a003140e2050018a09102800c10088000042a0240a004308120500192011028010d0188140082a1840a000500e205000280910280109430814004000c4000034402201
  | 13 => 0x21a0110280105038814006a80440a0020412205002120710280095008800008282440a0041402200001920310280109048814004880440200324022000021a0510000000030414006290a40a00434122000020a051028010c1048140040004400002140a2000018a011028001402880000428244000050085205000aa0110280095008814006a00440a0031080200001020310280115008800008480c4000021441205
  | 14 => 0x10220a000000a105000006488280000214414000021220a005048520500212621000008543481400a4a1840a00300062050020001100001010288140062a1840a00050122000010207102800410088000000208200005150c205
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x9044200d078381a0c020180804030181604058281209040180807030140803018080200
  | 5, 1 => 0x100801e1f090043c1e0e870361b0303434060306430170b0042a130a0180a13
  | 6, 0 => 0x19828542e190b04631180045e2e16820582b068285429000a0421c138984a24118880221
  | 6, 1 => 0x1a10c420d108108401209007e3a1f0f47823198701a3b00884141c1d0e47037160d86a34
  | 6, 2 => 0x298f0a451280480e0123904744f270bc9a3a2612c784a108409248238005a2123114882b
  | 6, 3 => 0x290840234021780201051741a511a170083c1c070b65a2c960203f0095cac55209141054
  | 6, 4 => 0x286e2a3419ccc0d04120906500804c82b31988a261068340e4b15804b226300001a5f
  | 6, 5 => 0x22804ca01381186846009bcdc0136968426c00918bc0d041ac8e04090a8206a199a49c07
  | 6, 6 => 0x1c0841a7a180f8083c2201ca279299e0765824938ee76038b054750e064e873391c4b246
  | 6, 7 => 0x10828fe6f301f8142b130100244069c4fa4a1d9b4827c09084025a3d918b05b008bce677
  | 6, 8 => 0x428285884000347839118c0023e1a1441a6d41998e48228118721a050f502611da002466
  | 6, 9 => 0x468405e8c0e041168a1c0ec542102224e8882221c4a86008ec4c222081cbc582d8ec803e
  | 6, 10 => 0x810824a15125282d188b5141249a480091480b8765e30a3c08261d034a28e1c0ad022a
  | 6, 11 => 0x6804248a4b9e0020a4b2545c593b034028946140828f3c239023b0088c943d4409ca451
  | 6, 12 => 0x150349043190e4909d2e270582a4d93c58124d088562b28868200747264541e4a0cc6298
  | 6, 13 => 0x1e80402a33c12c102c2c9704a5c29a8824a1038350c223a04846a017870962a2927c349e
  | 6, 14 => 0x53810208f1e11002a61b8bc4c4b3020038421c178465d1d1a54a2c06978bc0115290f400
  | 6, 15 => 0x27034925108135540a2604936510e08c88595480408005417c54323115d3074118dc4e41
  | 6, 16 => 0x342c0c4af2c08508670e070ea2b570f402304c0f81046568a4beac3b9600e3b5593c9c3c
  | 6, 17 => 0x4109d446d3795c842a4292c56a2598850684428a8880d152c814331b1083834208856237
  | 6, 18 => 0x21d85465110340e1210930765210a505401590f968102313064b115174a261128d0d801
  | 6, 19 => 0x1c288f65638ae40839308d0586800abc80210416494b85b8f16cb51a11058343d9786e3f
  | 6, 20 => 0x35834ba4116034ae1c5f0357a5200af04e861c0a4427f228c90abb02178a224469e1745e
  | 6, 21 => 0x392bc20786109d28321db05802b270ac082d06888206d10a28426800804782f5fa70687b
  | 6, 22 => 0x11904963c3081c54c4261613c2d23ab4540a2b99484200930cbc04168a860941d0687c8a
  | 6, 23 => 0x24084588c4e1c88246348dc5a341631526215f0b0562112a20203802174681910890fa10
  | 6, 24 => 0x6415cb858619781a0730958840a008118e97291e0021c1b8ac424600a84543b44b1946c5
  | 6, 25 => 0x6504808192fa1842212f1213ec92e270422a41288b22c00a68722b3a96054512090c8810
  | 6, 26 => 0x1b9cd9c2f520b042cd342b8862a2e16446384d1190c071594488290691198010081d1ccb
  | 6, 27 => 0x44804de5b6181ca223200e54801510dce24600810a004091112e012ea948c2a109440e42
  | 6, 28 => 0x69138206406908847411978021a092951c2600acda2611e0c042ad5427da0012333c4e0d
  | 6, 29 => 0x4697856d4152e0da3e00aa000726314c32524904062011e8d402d310984020103920820d
  | 6, 30 => 0x1183556296b0dc08bb09040462a30998b64c008dc0277210880ed5090480236241606459
  | 6, 31 => 0x168f0c2042917c74940caadb2013e085a43a4f898cc58138857e7610b615a2230a9dae7f
  | 6, 32 => 0x1f278843a6f00502106e91878d61e0d06e732b8f056c31e371b68a153684446080040865
  | 6, 33 => 0x20848bc512fa247a2b25984541011810e29f068a8582a20924940a2c0e85410151c8602a
  | 6, 34 => 0x33064f653179f020730c974842103885267b5a81c9c2124a48d02300098324a24208742a
  | 6, 35 => 0x261d0004800b0c60456101c42513daf93e041c948705f2c84090de1197d32081637ca25c
  | 6, 36 => 0x6d804f252161c4385c633147c8c06948585955214ea213b871c00d00904060a16960549a
  | 6, 37 => 0x540f8141a2c034422d0412844726ca588877069881ad90397d8447091c432003a040bc01
  | 6, 38 => 0x720705425718ece80711a1402241182842342093ce83713871c45808385322a119498630
  | 6, 39 => 0x1e01476192c16c98c300a397c5e4d944840023071b85b220ac0230630d07c625b085ca40
  | 6, 40 => 0x1e00042e855208ba56080044a08300a8a22116065b83445261cee6150400e2e440ec8248
  | 6, 41 => 0x4a0344a7e23b59d41a3f218680a00accb6420011410e912800b2191a0d40245233180e5c
  | 6, 42 => 0x57028422300810083703835d60a0027cb4941091932276b0a944d0490708e41298d0bc24
  | 6, 43 => 0x1d0a85821118052e0a15bb43801160c1d43e6e0843819423ac420076289ac191d8f0025d
  | 6, 44 => 0x2984078ad618048c00220412a2a03afc023a1a3b8744e2997c009019105201905160bc37
  | 6, 45 => 0x4165be7606a0c4673008045e0725944e26c039e85a0d781b42046108e408214c11dde19
  | 6, 46 => 0x37805045900825e25a009080e3418828e8582c004bcad1a1bc56772b1d46aac6314c92b8
  | 6, 47 => 0x978be4879371044313004c44621005be66300b4022b472fc58011508492212b15cb42a
  | 6, 48 => 0x20b907ca511968421915010e856108707093069c83804271853400160c102420e138cc2e
  | 6, 49 => 0x4c17c46742417d4a2a090287c0136bd0563b2f834ca015623c02f355118bc1015010a212
  | 6, 50 => 0x2517d126f583d81a8f23184b82121250684a7a81076410c91cde52008040244068f4345e
  | 6, 51 => 0x4904580b1b81c0201270495a2306b5842533f2600e1c1d8492e34288b44a5a6e0648c9b
  | 6, 52 => 0x9190a2100e0a85e351c884022a51a15502c13a8cf62416370321251101eee2158a8a82a
  | 6, 53 => 0x448ec585e1e0048e421c11510483b918d66f53094141a06acc8825288f0429a1688c542a
  | 6, 54 => 0x260d002107c9200021090f002f81e0bc563710a68a44e12894ec591e91d282d06805205a
  | 6, 55 => 0x1c17138a42a290321c069fcb8fb1607056016f97c34893b8897edb1d3e8200106958d819
  | 6, 56 => 0x448701a3202040240800a8c020d0516824222e29492272709594fd038ac021c2421062fc
  | 6, 57 => 0x349bd12ff008ddb84820961503a5a9611e1000a5c165118068b8fe00a7c7ca2068b11e98
  | 6, 58 => 0x1e104a4375f8b508be000d0e20d309787834130dc4c344414402e48025db21005034423b
  | 6, 59 => 0x2b01126071e2b4382110c04bc2110964e27811afc0e781b0d0765706b4cb01052828b210
  | 6, 60 => 0x81804301215910322a3200008a90c8484248081ec5c0a021f4022a15820849881028840a
  | 6, 61 => 0x864026006b700e4904250842e548f94a98821710839038edacf22e88432121508446bf
  | 6, 62 => 0x119bc82982a23cca1922138423440868beb50d1d4bc9b260dc00980cc1584212c0206801
  | 6, 63 => 0x50eca4122486554190e010f0253e840760151a10dc2b591e04e5e1d805045411990e2c3
  | 6, 64 => 0x38b0321c0900008948308c3221150c8ea34158857e04038bc2042153d9465d410640219
  | 6, 65 => 0x38a88c89150dc7638001581a10099084e2d020d4a8017d8c8f03823388848420288ac01
  | 6, 66 => 0x152fc782a2101c0e5f2c41c76b71537898464908402e44ba9058014db70542d11804a434
  | 6, 67 => 0x6220844481a40862003e8a9443b5708484210701c809723c2528491990858a4050f0af08
  | 6, 68 => 0x17225765414994441255094b8d913958785e09005be127110802752a2b4525f151989057
  | 6, 69 => 0x68105ec530ba9442b3a8048801092ed3ea31091c425f4b8004c2706810d0253e00000c4
  | 6, 70 => 0x6f0ec548f2701c1a370c804001c56ae0b10c08198b42116294026b3142c1042160861474
  | 6, 71 => 0xb64025a06a44a8041e000826c2f984442a34a30b62c450a84204108f09474128e84d0d
  | 6, 72 => 0x4222126820096032ad3ac381ae20901c802a12071842310a8ce2592b0b4a2d9139fc560d
  | 6, 73 => 0x885ac011b9e0760d262f10a04080d06a5e1b8341a2a550c4c25805088944e241621e55
  | 6, 74 => 0x300100249308bc2022270981a5e220acda481e1444204441662293750ad585e10c40202b
  | 6, 75 => 0x41c4462a30884ea390401c00472320884401601c8e3c1088df62515370b83e3289468af
  | 6, 76 => 0x108b2285c00ad44c5e5f0dc0e3e06904be480944cb00138888e62a55c486e38478c01a61
  | 6, 77 => 0x1e248bc08008a434122484068886f2c5b66f0045846df1bc540e2a008bd3e75620847421
  | 6, 78 => 0x97892292020c02261d9c814d9150b03230169605204128a9388820004609f039e00e22
  | 6, 79 => 0x8b8acbc0d4611dbc04080a91eaa308f4ee42248f14a99080288cdc62a5008e2150851c49
  | 6, 80 => 0x2034428e6d97854290c9247437750a808192735802955d94838ae1d0ecb4232f101182c
  | 6, 81 => 0x171055c5128b94ccde008041450180840e7f13984a40a008b9763b5a88c785d1bc601400
  | 6, 82 => 0x3ac6a32983a84970216f070662a0410c4e3400a201043081d0203b03884005803920f69c
  | 6, 83 => 0x1082860120d1dc4ce2293e000003a040202a15084540859bd4e60736804b2424a965bcbf
  | 6, 84 => 0x21f8461c108c4027e10805545e151100e5e241b4451b0e3884a2a2d161a4b825204e404
  | 6, 85 => 0x10b0c74582d96008253e9148c81050c08aea180f8423e05094e91d10b7880001c942385f
  | 6, 86 => 0x759ecc2107137000213c160f6658f0d07a0428884b82a3e0e88c7812110763b1d9050841
  | 6, 87 => 0x8f97876014533d541c28a405c012f084f0341dabc6eaa00b08a28e409718c2500918328f
  | 6, 88 => 0x999c41c080004201890a9965630c1cba97462f8082e392d640ea3aab4b072331645201
  | 6, 89 => 0x3b
  | 7, 0 => 0x1d4ad0c801548400019500652b594805012893c98e9259202a4686910fd66b300a664285
  | 7, 1 => 0x804bc0197cbc0322154ba5a015983658001549c008891c84240040868380000c9a42dc
  | 7, 2 => 0xcd41a123e4d0ae014009e66920d2ce6422598fe5f25988f254009611a443400806602a
  | 7, 3 => 0x2f48402845acd2720191184ed29194e0f801929d07d379a28c023f2f4c4692900cd8032a
  | 7, 4 => 0x9e200553b069d09269008fc02743fcaa433a008366274001866800069a4552f054c4443f
  | 7, 5 => 0x33e7a689fce41b3a0081242019380526563fcf8c2ca92ca8023f00c9c093c24868653d
  | 7, 6 => 0x5a86844121e006647f3e0a8f8743a20a24610014a828242178ccb334938542a1f8fcd340
  | 7, 7 => 0x2b806880a3a1d001363f9d96b2100cbe865720b6c080030b3d0921a1178d23194a226e3f
  | 7, 8 => 0x4017d66be5f1796a00908065801009d56a2a90c94647fa39f28650020068c00004a66545
  | 7, 9 => 0x52994005e69cc40004a4c8855217f2d50122978a966b300c867b3a23486904e0050e42cf
  | 7, 10 => 0xa6484025e678289472344847e693b000347c59d1002843252e5801908286e76938d2947c
  | 7, 11 => 0xa80069f443a0003532a21424f36288116b3ca42cc553aa75316b2500532883fa6ca29269
  | 7, 12 => 0x34ca1285e90c89322a9ead4807c3f849663f9e9bce93a3a4f24a2342248025793c864329
  | 7, 13 => 0x9680002742c86800bf19000fecf114e25f220e1a46e4e004c47e69151a402803b9bc0299
  | 7, 14 => 0x9da442a28cf64ab51f8a900255989c554e068716b4d36c74001a1f806587f9c86aa2cf
  | 7, 15 => 0xa71bc1b5597812635400cea620122c88ed222706967255984aa6012f33c9d526f49566b3
  | 7, 16 => 0xad4c83531acc8c4a2a00ca6426712cd47f3134cd67a3000d600056abceead221f8aa5201
  | 7, 17 => 0x5980024009c95e444e1107068e2001d87e2d2c9fc38009080003223a17854013fcb65b2f
  | 7, 18 => 0x470c9023f00c864c4e90804600d008f97c1cae2a800741a0bd665e59806555b001d2763f
  | 7, 19 => 0x7549e42b52f1d26f2c09088552517104924e0057438042c27d6b221f804e800a982a533c
  | 7, 20 => 0x329f07e74242d68e6990cdc026993836be00988043401192d456012f51c035e154e8f880
  | 7, 21 => 0x5aa39467c3a0eac6340089ec4001500414805ac840812a89a64361b05265eb597804a800
  | 7, 22 => 0x3a0064a743e0369869000d0020492d24345c1f8c2423eae8049c5d24ce8d6b3618d24204
  | 7, 23 => 0x349a4812d00a08bc5e3a390025d914f402005980402015a95e42581f9d1666915488e874
  | 7, 24 => 0x3a0a8af214a496cab51527e624e004ecd22a271b59e019346003645aa009c6900ace5801
  | 7, 25 => 0x329f0e9673a2cd007c970045b21008a88d48908a8027400804033b9e834d2012c4844566
  | 7, 26 => 0x2f494003f91178356a34da402943a4e276211faf8689fa0c86d02a154e2743f519f25e2a
  | 7, 27 => 0x488032a989f0d344ab97e7a5c3a5204401b4498025e908a89c699e8025276ae804023f
  | 7, 28 => 0x36d00a92c868874679787e6997c8402228e834032a3e9fd6747a40a96a6800dac0926
  | 7, 29 => 0x948b87eb5465b8476d5a8045d315acb4f89fb62ce702a95980bc1c598840274964a05401
  | 7, 30 => 0x4dacc000000004320191004036d34a000124a417a515e92c956b442753a5f3a00cb0bcb5
  | 7, 31 => 0x129a044cf2f2ce5e9411000d2760086abb5d4003643220d5c2decf002ccd33c008053219
  | 7, 32 => 0xb4512437198cd514801a8a80001429a6a32a5a802d0759508e5c01598025e690d4881a00
  | 7, 33 => 0xb4004ee1a2c9796a043a0065e01a2530322a111d003734627c5400005c814350cd42da34
  | 7, 34 => 0x909a4022a00918021ab749263310d484e80034b3c347c129340374260d67a2a218a80201
  | 7, 35 => 0x484ae0159804d434094dc00691f17a4325a880243223a1ecfe9f00a2002cf2f0007e12
  | 7, 36 => 0x59d1d9f222f005257667acc03502f202447600c9400003e15254013a5d6773e9ecf6d0b3
  | 7, 37 => 0x8aaee43009fe6f22008a8025e004867a014000402046dcc45529444e8027c3a2cd6a4e
  | 7, 38 => 0x952d56b2509179672200cbe5412594a16acf1f86a4e74990000046009a5662a3e1a40148
  | 7, 39 => 0xbc388d379464e8242a150aa433d3a0aa78b39e9ce8e7c9fc94e9213a5e1670c154e454b5
  | 7, 40 => 0x3a0fc0121151926e503f8fce92793494012f9784aba01024f01a764face5b3a03ace4e80
  | 7, 41 => 0x2f33e7c0192cd6621a5a8a8549f3b1f402db15486f4803e4be420a00ad5013d00c844e2a
  | 7, 42 => 0xd365cb32f0d2422a009d1440d009a642525a8a8c34d910fe5d3a97868f968a80047e7c
  | 7, 43 => 0xa016a1200001340095004e801a20b691261f9d19e44678064b2e932cce869152ccf801
  | 7, 44 => 0x3a0980201001d2c03f598056a2a0097967215a804e85e9e2d40001a24bc7b2167cc4023f
  | 7, 45 => 0x3b3783543002d4e8013f9d16b2500c9e6e01151d9006993148ec0039986f73d1e2ce781c
  | 7, 46 => 0x1748490b300acd00373b9fd6b3a90acca53152522ec2ab44f2bb27000a856803486af81a
  | 7, 47 => 0xb4006782a9481000cf3e4b0da8a004840800ae83400ad59c84f80116979672646004f874
  | 7, 48 => 0x554868f7d909d0697642cb64e2134d4642997153a545c3a51c474d289a64e691f864bd34
  | 7, 49 => 0x90ae5b2fae80054b59080038cf914841a7f00c85268198000342b004f566934d9d25b26
  | 7, 50 => 0xcba87e003e164021a90828553206806fc013e0f49c00004ba422298510212e0086808b3
  | 7, 51 => 0xc033c8694912d4ecfbaece4ff7f90800340115484bd2100cc0d21a3fca402b596806e201
  | 7, 52 => 0x3b1dcf9371f806548e34c86d1224080100000e001f181402d56a00000d8fe5e0d17a745e
  | 7, 53 => 0x3a0a8540d405ecf8b3024dcfa69450aa6a7438ca67922550b9676e5a8f28601678864e0a
  | 7, 54 => 0x5ae0c55399e49e542a914bdd400151f01ab595e0a6f2a3a2cea074914856a619d0d16a01
  | 7, 55 => 0x3f9fcfa5e0d3a0388095484027d1f884087c1f0a8013d3a1fc1a2f3480400380049c0384
  | 7, 56 => 0x90dd86768054f435371fca0021aa61d068cfa0804d27fb42ce422aa24847f275acd40322
  | 7, 57 => 0x94c84d7485aace4d3b3497b0d2134ad401215ab3a442a15002558515005660059ca66331
  | 7, 58 => 0x3b2d4bc763a9a71127b4525143300c84358700924d27496978553591200542a678010131
  | 7, 59 => 0xb448692b54100642000d1d800ab0d2500201152cc7e69499f068cf90b3cd28e400040322
  | 7, 60 => 0xca56a013a174bc38b44e96ab500ad402b3912d4446f3e00400ae928067b222fd10027c
  | 7, 61 => 0x3a4d403761533e433b945764e2a971f0021c009d0541a190aabc01304b1052f37cfb1344
  | 7, 62 => 0x2f2026201050107e3f59aec54b35f034d21c15004de80002fe9a1a59cee555d0e002422a
  | 7, 63 => 0x91006a6003a004025f678e4e8481fc84473a928064207008047e5e00804018a90b3d012e
  | 7, 64 => 0x151f0001a0095a44b392d4c59279ee2cf94c190a842b35a800d26d2f1cc34bf1f901673d
  | 7, 65 => 0x929a40325988fcae0a02004004e2f54cac2a5c16262d897c847e0159c947ecf170045400
  | 7, 66 => 0x804bc2a909ac687600800020100c9e88042f958d63459c84242a2f496dc342f520d256
  | 7, 67 => 0x2b9ece8003b33e5f25068056a7f0017cf93702510d3214c805342a004840293150fc0080
  | 7, 68 => 0x1515ca83f00cd45465949a454449889b182a00804540040978d0040d0027b2f0d004000a
  | 7, 69 => 0x51ad66f372a5766e2732804e92340068144e9dcbc020092e34027c908a88721291fcbc84
  | 7, 70 => 0xa24856a015a804ca011f8a8f825ae848022700a1a632e3d8065531679925a00009d24f2f
  | 7, 71 => 0xaa510392290cad312767cef1c7c0d0040321908356a009d200d32a050f4a0689733c7e01
  | 7, 72 => 0x3486803224004025685a9d07e3a009f6422295cf698019e800353190cfa435e00cf0fecf
  | 7, 73 => 0x9ec88032e34cdd9e7759da16a00679fc02440686aced50e0fd9e1a932d4472e964c44f2a
  | 7, 74 => 0x402d5a47ca1484032b9d004ed671501049229b9871f494217a83371fad6ce00152164acf
  | 7, 75 => 0x1a00403354a17908589a4b854013b0ca4201a10005521068005d2c9359cec00001a40376
  | 7, 76 => 0x309d892045ac88ff37988a8e821681a5008059a6b20749ec86087f0048802a6092d50b25
  | 7, 77 => 0x90c9648e60e4d4541ab69f16601ba509fcb51a034020498810552fb6978652f271f0bc2a
  | 7, 78 => 0xa4a7b355a83402043a4beda8400c9242b398ad65e80c8ace57290d4a402a8009d8e83c
  | 7, 79 => 0x249c0392429d94a38a424644042f492422a00802782a1f884aeb375a4a99215aa92ec80
  | 7, 80 => 0x9e97a6b211533c8ebe0097a4f31a3864ec011e86a421a1f9d2d13200d35660067a025a3f
  | 7, 81 => 0x908a8242a3b1fc389f1a0ca6c7ca10016a015ad10ee769281002a85ac84d257a22d65ebf
  | 7, 82 => 0x90a6cf88029064088c151a4a4129d0040001150dc24b5914843531bb06a454467804d201
  | 7, 83 => 0x3aced263228cc40057679d24a1934e4edc696d8aa4a3fa236e541a00cbc0280349ac1a00
  | 7, 84 => 0x90db854004c9fc02323e48414b5b70d0d33d442d455514f804f8b3420046d9490828d376
  | 7, 85 => 0x2f2d72d530d2d69a695983454cf5ae549c1a679781a0159a004521910727b2f528a89c88
  | 7, 86 => 0xe5eb53721ace924e3a006422a2f005501a59c98003f0048a42763a4a866002cad43531
  | 7, 87 => 0x39e60023f15000001a055e04604194c4c92c3d95c1531909d0392140496427500cbc0201
  | 7, 88 => 0x5a9fc023f00c964492050a8ae74321a4b4b3204f7320d5a870e86d129cc03219086a62b3
  | 7, 89 => 0xb88bc554c3b8a8c87e3bcdc1422929fe7b4400cae6e5e270aa523491111082a00ace5f5d
  | 7, 90 => 0x9a60b213a212443f911b402383fcf4ec7f3e0e8659b27004033798c94020d92e6864be
  | 7, 91 => 0x906987f988346c58009a64a191c0aad07c1a2d56721009a0c030a75d8f83e0059cdb25
  | 7, 92 => 0xce06810763a0069869000fcec3459800025d98800004003accae12a39fe4a341f9fcf823
  | 7, 93 => 0xb40aa605e3586a44de0906a580193c8a633a5aad403223a1d0bd253b00503426f0a8f885
  | 7, 94 => 0x15484032100cb4039e134c6434c001d0039d112d4022aae8687e902f4a4bc382bad4d27c
  | 7, 95 => 0xcfd056a2e00ca44e9f91001c45e0d238ec600d4910327a4002b706471a6626840c84d276
  | 7, 96 => 0x92d3a453d1ac84545e988127a8ad038802aa348049c8a59d399f31908b83492110126a7c
  | 7, 97 => 0x4d9fd9e01750059f21988eaba2a7527e623f59a90a434934c6bb2159ad64522d0ad4341c
  | 7, 98 => 0x1b8fd6a699c4ac7e2a3a0296b44004a5bd223f804d2b5090056ba234cae422a154a87e2a
  | 7, 99 => 0x92da00252151d1673a4006a74b39e804f80100cf6ed239080435440048455290d088387c
  | 7, 100 => 0x992cd66b515068546d908107fa334801b64e2c4ea5a2a911a646b30d00643269d8126a86
  | 7, 101 => 0x8847e01bace25a040080662014a1a4743f002d47e019bc84bc3f270aa44cf97e911834
  | 7, 102 => 0xa49a42401271d06acf4f806d02a00a2670009d9d8552e0c9a66237a3804003ea6508d322
  | 7, 103 => 0x5a8056b263a50a57493a97e6e3400804032300ce26880598074c27156967097910068474
  | 7, 104 => 0x4027e51490080402443a0865f21931d0bc01908aa5f41400064a0130c8abd22910134e80
  | 7, 105 => 0x4f8001a2a5aad6b5379908566740d2d4093c110680040178356b212717a4b21d44983331
  | 7, 106 => 0x2b8a801280000402b33600500cf90c84023f0084ad12a0e190033500c8402000010ce600
  | 7, 107 => 0x154a6872f934d401a90d2d6a05f5a9dc68749600566b5a100001672f10a7a25309948c7c
  | 7, 108 => 0x930340326549f0552109000ed3d34804027c908040201001a4fb48109787e6d403c8013a
  | 7, 109 => 0x9e8687e0d78006743f3a0059f38004c75412599d24201bc17a44b506b3e446990a7c0276
  | 7, 110 => 0x2089201ae834c2013fc86747c3a5c4027c92a0044342cb3f5722404a2f0013f868fe5e
  | 7, 111 => 0x804447492496427c208fcf74434ad400003dc84033d3a068549f464b454044000038b5
  | 7, 112 => 0x599d905609ba38f8817b1fe8e7f9e806424902006872290cba7bac009f002761fdda4280
  | 7, 113 => 0xb40fc5530270fcec2a021d85c3f34a625e760d002440159d756721cd00455ad59800bc69
  | 7, 114 => 0x1a5a0140193c9dc5213f804d201a3cbe452a00804f94d2f1a40321150f0ec8000001668a
  | 7, 115 => 0x59ca67a00a6c92d0b59eebe45313b0005a3f2f0a800019beb8035d248be5e5e2f49d32b5
  | 7, 116 => 0x979627a2a00c8400a4a82d54a78929fcd2b51d9269121910065d31b40aa9ccf9e1f05469
  | 7, 117 => 0x2817ced48938fe5e369300456b3348059f3a00848020100ace98740d0056a0100d7a525e
  | 7, 118 => 0x67800340a3fcfa44b300004d2b5aeec643540033cfe5e0086839b0245059ecf6dcc4545e
  | 7, 119 => 0x622cea81a02000552f3e098bd2f34c84b875af04a7c50a22680280678041b355a8a93554
  | 7, 120 => 0xb68d4354497d78f2b590ca5007f9a9d36425004a8f9382f001673e34c85505e2fad67401
  | 7, 121 => 0x679d0028f1f9a4348690a90f894950a8d22a081d2bc0159d04e80a4a48500809086aa059
  | 7, 122 => 0x9a43526004ea927f90ecce8a56e000327c929a4035d52a6cfe861a4f258762e9a402a4
  | 7, 123 => 0x542d45401349dc7f3a54488bc7c11978022515524bc2b06868e8802f0056ab300b3e4cb5
  | 7, 124 => 0x2f006425e0d178fe9ba480054018d49c1480af0053674598a99e8d00cf0552690804d240
  | 7, 125 => 0x964b4e9491f0066e0100524f82a0048501b432484bc1a9a8027b5e5a80402699280100b3
  | 7, 126 => 0x1f8f6a12f1fad56726001a76a01008019e25aec2cec7c004b42521022cc02b333accfa3f
  | 7, 127 => 0x3d80454b500158020096acee22596ede427c0d178543600002421c990da627f598ff6c00
  | 7, 128 => 0x939d24e7615278012f59dd8343f9d9a5003d42804340100cc66e761517a623f935a2423f
  | 7, 129 => 0x9b8ab75b9a0ad4547f17cad6731024b9020137ca4003f0d1f100b5dc0a8f8800e0067042
  | 7, 130 => 0x914941521b4048026900812420a908fee2849086a72b59b8007e6934ad6783f9c0067474
  | 7, 131 => 0x59ca4bd250000002010e6f245473a48455bbb40aa4e920d00402b505004692a96afe5531
  | 7, 132 => 0xd0a8012240004d22aa9c84e8699480643219d4de7b212f19676015a9fcf85e1a8de4322
  | 7, 133 => 0xcf0bc5600a029000610be443fa1494695319c84343f9d5803801422cc088cde9a4022e
  | 7, 134 => 0x2f200d3c094c8b7fbe349d0660000804014c679fc35210c8ce20aa910065e5ea71d0a329
  | 7, 135 => 0x90acd6a80009d2d15040004a43f9e8027a7400ce8012121f041b415a8064c341986a76b3
  | 7, 136 => 0x5aa6803c314484088092cdc02010051002266d837845940158005e3b4f4ec010097854c5
  | 7, 137 => 0x9148442001f8ff8b253a258e876a24bf893712c843329939ac34011f800ff3e988007f27
  | 7, 138 => 0x3a06a623f3049403228e1a4004334cc27a803497967215a9a78d519ed109038a20d16a80
  | 7, 139 => 0x2f4dd0144138480378a4c9a452f9098242015af20556815498a921e39964e2a150047144
  | 7, 140 => 0x8040349224be4a0034cdca6a53e034022a00180d201405327a1c9d28c025c1c2907f44
  | 7, 141 => 0xa12d47e76009ce42b5050aaec2e9d8c2443e910a99e01e4806432f3d0047e2a2f1d2d121
  | 7, 142 => 0x6cc438b51548536b51551101449bcc40001208a802b5929fc025e2c0fd502a002d41b4e
  | 7, 143 => 0x24de727c67804ec7400afe749440010336705574ee4e000065d2a3b1a65e692ab3d7ccf
  | 7, 144 => 0x90cb1663f00d7402b35acbd673d0d2d4333a939a4032b3e5c6d1ca3a4a4da043a0040000
  | 7, 145 => 0x5a8356a0150d099e3f3e160d24e3a4f4d2769080408010e4eecf2534a107e36678a9672c
  | 7, 146 => 0xa125e34004865c599d5d8649800c95007ce5c8653331fc9d9f6896cec7e00114899e74
  | 7, 147 => 0x24b2de6000342a28ad66f230e5387e01
  | 8, 0 => 0x968a87f4796524ff2f151d07eb3a70045526009d0bd5dae9d00201909d0025e00d305474
  | 8, 1 => 0x5a800e93896cd6542a9a804ec01151d256b3151f25e5e151d0bc2aa38079b311549e7347
  | 8, 2 => 0x3a1a4bc5e154e8545e0d4aaec5ebb178bc74a250a4a5e3e50803412f002925e678a85568
  | 8, 3 => 0x150fe445e90cca9a01151d035319117a442a2f1d0d2003a7399e00151d0025e0033c5401
  | 8, 4 => 0xe7cf40201e78a802b32f006422a001d0555d9e8a8e93d914dc5401152cc5401e717a502a
  | 8, 5 => 0x2f4b8bc7494804032e4a7426a0100cbc540093800bc1a152d4bd4c3a530e800910079e2a
  | 8, 6 => 0xe8800e874000a85401151d0e8743a0a99e5e001d002802f006ed50154f4541a970045474
  | 8, 7 => 0x2d67269000a85494150a8e921005125f50e6804553d15203a2003a4a0e9d12f4c8542a
  | 8, 8 => 0x3e5045400151a4bc2a3a1d0e83f1f8025b25008068800a61d000b3154e0553d3a1a69c74
  | 8, 9 => 0x5369c001517a8e013a4ecbc2a008a8bd31678a8e82a154a96a0115000022a978a800b3
  | 8, 10 => 0x15006422a9d8029a800d000bc5e1fce800003a0a8e82a2f0000201150a8bdce00d38feb3
  | 8, 11 => 0x93804552b908a87e7495806585e2f4c6bb2b1fcacbc013f8a85531150a8bd492f4c69274
  | 8, 12 => 0x8a8005e9c1d2505e9417a842a3a17966b53a50834741fd0ad07615006d05e15200bd68
  | 8, 13 => 0x2f1d0e8015a8a8e932678a929229e73901221549aec0134d399eb51500054743a4966a01
  | 8, 14 => 0x15002ba01a2542a05e9ecf4025ea4868bd4d15178e82a3a004bc5e00cdc542a2f0a85522
  | 8, 15 => 0x9c8a803d194cb4542a3a0065e5e2f17a9874008a967d0150068e6900f40020100000e9d0
  | 8, 16 => 0x2f17800012f0aa76742f1d0542a9cce45401154aa5e749acbcff26932ccf800991d00328
  | 8, 17 => 0x3b4e00141a0978e801961d003cd3a1799e74002d64537150a8e82ae680001cdbb1fce876
  | 8, 18 => 0xe797b9f3d00c945469a80024b41928a854b500c9643382f000e801404868938001d8e85e
  | 8, 19 => 0xe70aa62001fca8554c9e1d0033715002625e2f1a4bd31150fc7e01929d0002a150026201
  | 8, 20 => 0x2f0a80327a70056a749d252725e0000054749b8a8e82a978aa5d2667f3a79ce3a0079c5e
  | 8, 21 => 0x150a8542a008a8022a0051c547400f464f410d0a8e801a68aa522a3a0a8540100804545e
  | 8, 22 => 0x990aa64742f000e85e1f9d00000008a85544000065c749097aba01008a801493a0a8e929
  | 8, 23 => 0x59cf501359ecbe440000a000128152005474151d054cf1fcd79d210097a745e000000269
  | 8, 24 => 0x97a5e5e2f4bcec2a00806445ea774054743a0a99e01938aaed21009fcbc002f0a8542a
  | 8, 25 => 0xd400074154f4032ba4ce80200948aa622a004f455cd008045474151d0545e00ad401cf
  | 8, 26 => 0x3a4ec01371517a762a151f05542008067401150a8022a994b4e94c005a25c74150056669
  | 8, 27 => 0x2f5da593940178d2742f33fa27496000e92f96498013d154a25a2a150067731950a8bc74
  | 8, 28 => 0x678aa4b412f0a8347494c84e85e00800007497804bc0140488bc5e5a9d0e82a40004bc01
  | 8, 29 => 0x1f8687f3ce70a8e8019e73800012f1d0bd509e738bc2a00178e874008a8545e92c964acf
  | 8, 30 => 0xa68069a5e009785401
  | 9, 0 => 0x151d0545e3a0a8e82a2f1d0e87415178bc5e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 5 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 6 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 50 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 50 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1229 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 1216 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1229 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592)))))) (range_split (range_split (range_split (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 (range_split z6_720 z6_736)))) (range_split (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816))) (range_split (range_split z6_832 z6_848) (range_split z6_864 (range_split z6_880 z6_896))))) (range_split (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 (range_split z6_960 z6_976))) (range_split (range_split z6_992 z6_1008) (range_split z6_1024 (range_split z6_1040 z6_1056)))) (range_split (range_split (range_split z6_1072 z6_1088) (range_split z6_1104 (range_split z6_1120 z6_1136))) (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 (range_split z6_1200 z6_1216)))))))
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
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1659 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 1648 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1659 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)))))) (range_split (range_split (range_split (range_split (range_split z7_832 (range_split z7_848 z7_864)) (range_split z7_880 (range_split z7_896 z7_912))) (range_split (range_split z7_928 (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 z7_1024)))) (range_split (range_split (range_split z7_1040 (range_split z7_1056 z7_1072)) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232))))) (range_split (range_split (range_split (range_split z7_1248 (range_split z7_1264 z7_1280)) (range_split z7_1296 (range_split z7_1312 z7_1328))) (range_split (range_split z7_1344 (range_split z7_1360 z7_1376)) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440)))) (range_split (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split z7_1504 (range_split z7_1520 z7_1536))) (range_split (range_split z7_1552 (range_split z7_1568 z7_1584)) (range_split (range_split z7_1600 z7_1616) (range_split z7_1632 z7_1648)))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 431 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 431 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 30 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 30 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (865531851291404962 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [8, 11]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 12]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128927__k11_aux

theorem PEqualNP.Outside.V_meta_128927__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (865531851291404962 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (865531851291404962 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128927__k11_aux.upper, PEqualNP.Outside.V_meta_128927__k11_aux.lower⟩

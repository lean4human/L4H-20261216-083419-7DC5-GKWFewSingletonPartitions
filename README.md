# Large families with few singletons

## Original statement

For all large $d$ there is a nonempty family $A$ of partitions into singletons, edges and squares, each with at most $C n\rho$ singletons of each parity, and $\log|A|\ge a-Kn\rho\log d$ for absolute positive $C,K$.

## Source or original work

Guo, Kuang and Wang give the proof in the cited edition.

## Definitions and assumptions

A subcube of the binary cube fixes some coordinates. Its dimension counts the free coordinates. Put $n=2^{d-1}$. Write $f_D(d)$ for the number of partitions with dimensions in $D$, a single index for one allowed dimension and no index for unrestricted dimensions. $p=\sqrt3-1$, $\alpha=(1-p)/2$, $\gamma=-\log p-\alpha$, $a=n(\log d-1+\gamma)$. Parity means parity of the coordinate sum. $\rho=(\log d/d)^{1/3}$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On some problems of subcube partitions

https://arxiv.org/pdf/2612.06977v1

File SHA-256: 7910b2d62731cc1805027b4c153c29045c5f75af0f08e5a6210fd5f400b5b1cb

p. 14, Proposition 4.5

Proposition 4.5 . There exist absolute constants C_{1},C_{2}>0 such that, for all sufficiently large d , there is a family \mathcal{A}_{d}\subseteq\mathcal{P}_{\{0,1,2\}}(d) in which every partition has at most C_{1}n\rho_{d} singleton vertices of each parity and \log|\mathcal{A}_{d}|\geq n(\log d-1+\gamma)-C_{2}n\rho_{d}\log d. (4.7)
